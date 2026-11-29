import Langlands.Algebra.CentralSimple.MaximalSubfieldConjugacyStatement
import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.Algebra.Central.End
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! # Conjugacy and self-centralization of maximal subfields -/

open scoped BigOperators TensorProduct

noncomputable section

universe u

namespace Langlands.CentralSimple

section Summands

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {I : Type*} [DecidableEq I] {L : I → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- The summand of the left regular module cut out by a coordinate idempotent on the right. -/
private def summand (f : (∀ i, L i) →ₐ[K] A) (i : I) : Submodule K A :=
  (LinearMap.mulRight K (f (Pi.single i 1)) - LinearMap.id).ker

private theorem mem_summand (f : (∀ i, L i) →ₐ[K] A) (i : I) (x : A) :
    x ∈ summand f i ↔ x * f (Pi.single i 1) = x := by
  rw [summand, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.mulRight_apply, sub_eq_zero]

private def summandProj (f : (∀ i, L i) →ₐ[K] A) (i : I) : A →ₗ[K] summand f i :=
  (LinearMap.mulRight K (f (Pi.single i 1))).codRestrict _ fun x =>
    (mem_summand f i _).mpr (by
      change (x * f (Pi.single i 1)) * f (Pi.single i 1) = x * f (Pi.single i 1)
      rw [mul_assoc, ← map_mul, ← Pi.single_mul, mul_one])

/-- The regular module is the direct sum of the coordinate summands. -/
private def summandEquiv [Fintype I] (f : (∀ i, L i) →ₐ[K] A) :
    A ≃ₗ[K] (∀ i, summand f i) where
  __ := LinearMap.pi (summandProj f)
  invFun x := ∑ i, (x i : A)
  left_inv x := by
    change (∑ i, x * f (Pi.single i 1)) = x
    rw [← Finset.mul_sum, ← map_sum, (CompleteOrthogonalIdempotents.single L).complete,
      map_one, mul_one]
  right_inv x := by
    funext i
    apply Subtype.ext
    change (∑ j, (x j : A)) * f (Pi.single i 1) = x i
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact (mem_summand f i _).mp (x i).2
    · intro j _ hji
      have hz := (CompleteOrthogonalIdempotents.single L).ortho hji
      rw [← (mem_summand f j _).mp (x j).2, mul_assoc, ← map_mul, hz, map_zero, mul_zero]
    · simp

private def summandScalars (f : (∀ i, L i) →ₐ[K] A) (i : I) :
    L i →+* Module.End K (summand f i) where
  toFun c := ((LinearMap.mulRight K (f (Pi.single i c))).comp (summand f i).subtype).codRestrict _
    fun x => (mem_summand f i _).mpr (by
      change ((x : A) * f (Pi.single i c)) * f (Pi.single i 1) = (x : A) * f (Pi.single i c)
      rw [mul_assoc, ← map_mul, ← Pi.single_mul, mul_one])
  map_one' := LinearMap.ext fun x => Subtype.ext ((mem_summand f i _).mp x.2)
  map_mul' c d := LinearMap.ext fun x => Subtype.ext (show
    (x : A) * f (Pi.single i (c * d)) = ((x : A) * f (Pi.single i d)) * f (Pi.single i c) by
      rw [mul_assoc, ← map_mul, ← Pi.single_mul, mul_comm c d])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by change (x : A) * f (Pi.single i 0) = 0; simp)
  map_add' c d := LinearMap.ext fun x => Subtype.ext (show
    (x : A) * f (Pi.single i (c + d)) = (x : A) * f (Pi.single i c) + (x : A) * f (Pi.single i d) by
      rw [Pi.single_add, map_add, mul_add])

private instance summandModule (f : (∀ i, L i) →ₐ[K] A) (i : I) : Module (L i) (summand f i) :=
  Module.compHom _ (summandScalars f i)

private theorem summand_smul (f : (∀ i, L i) →ₐ[K] A) (i : I) (c : L i) (x : summand f i) :
    ((c • x : summand f i) : A) = (x : A) * f (Pi.single i c) := rfl

private instance summandTower (f : (∀ i, L i) →ₐ[K] A) (i : I) : IsScalarTower K (L i) (summand f i) :=
  IsScalarTower.of_algebraMap_smul fun k x => Subtype.ext (by
    rw [summand_smul, show Pi.single i (algebraMap K (L i) k) =
      Pi.single (M := L) i 1 * algebraMap K (∀ j, L j) k by
        rw [← Pi.single_mul_left]; simp, map_mul, f.commutes, ← mul_assoc,
      (mem_summand f i _).mp x.2, ← Algebra.commutes, ← Algebra.smul_def]
    rfl)

private instance summandFinite [FiniteDimensional K A] (f : (∀ i, L i) →ₐ[K] A) (i : I) :
    FiniteDimensional (L i) (summand f i) :=
  Module.Finite.of_restrictScalars_finite K (L i) _

private theorem summand_nontrivial (f : (∀ i, L i) →ₐ[K] A) (hf : Function.Injective f) (i : I) :
    Nontrivial (summand f i) := by
  refine ⟨⟨summandProj f i 1, 0, fun h => ?_⟩⟩
  have h' : (1 : A) * f (Pi.single i 1) = 0 :=
    congrArg (fun x : summand f i => (x : A)) h
  rw [one_mul] at h'
  have hz := congrFun (hf (h'.trans f.map_zero.symm)) i
  simp at hz

private def mulLeftOnSummand (f : (∀ i, L i) →ₐ[K] A) (i : I) (a : A) (x : summand f i) :
    summand f i :=
  ⟨a * (x : A), (mem_summand f i _).mpr (by rw [mul_assoc, (mem_summand f i _).mp x.2])⟩

/-- The whole algebra acts on each summand by left multiplication. -/
private def summandLeft (f : (∀ i, L i) →ₐ[K] A) (i : I) : A →+* Module.End (L i) (summand f i) where
  toFun a :=
    { toFun := mulLeftOnSummand f i a
      map_add' := fun x y => Subtype.ext (mul_add a (x : A) (y : A))
      map_smul' := fun c x => Subtype.ext (by
        change a * ((c • x : summand f i) : A) =
          ((c • mulLeftOnSummand f i a x : summand f i) : A)
        rw [summand_smul, summand_smul, ← mul_assoc]
        rfl) }
  map_one' := LinearMap.ext fun x => Subtype.ext (one_mul (x : A))
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (mul_assoc a b (x : A))
  map_zero' := LinearMap.ext fun x => Subtype.ext (zero_mul (x : A))
  map_add' a b := LinearMap.ext fun x => Subtype.ext (add_mul a b (x : A))

private theorem summandLeft_apply (f : (∀ i, L i) →ₐ[K] A) (i : I) (a : A) (x : summand f i) :
    ((summandLeft f i a x : summand f i) : A) = a * (x : A) := rfl

end Summands

section TensorAction

variable {K A E B : Type*} [Field K] [Ring A] [Algebra K A] [Field E] [Ring B] [Algebra E B]
  {I : Type*} [DecidableEq I] {L : I → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Algebra E (L i)]
  (f : (∀ i, L i) →ₐ[K] A) (b : B →+* A)
  (hE : ∀ c : E, b (algebraMap E B c) = f (fun i => algebraMap E (L i) c))
  (hc : ∀ (c : E) (x : A), Commute (b (algebraMap E B c)) x)

/-- Scalar multiplication on the right and multiplication by `B` on the left
agree on `E`, giving a representation of the tensor product. -/
private def summandRepresentation (i : I) : L i ⊗[E] B →ₐ[L i] Module.End (L i) (summand f i) := by
  letI : Algebra E (Module.End (L i) (summand f i)) := Algebra.restrictScalars E (L i) _
  letI : IsScalarTower E (L i) (Module.End (L i) (summand f i)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let left : B →ₐ[E] Module.End (L i) (summand f i) :=
    { (summandLeft f i).comp b with
      commutes' := fun c => LinearMap.ext fun x => Subtype.ext (by
        change b (algebraMap E B c) * (x : A) =
          ((algebraMap E (L i) c • x : summand f i) : A)
        rw [summand_smul, (hc c (x : A)).eq, hE c]
        conv_lhs => rw [← (mem_summand f i _).mp x.2]
        rw [mul_assoc, ← map_mul, ← Pi.single_mul_left, one_mul]) }
  exact AlgHom.liftEquiv E (L i) B _ left

private theorem summandRepresentation_tmul (i : I) (c : L i) (d : B) (x : summand f i) :
    ((summandRepresentation f b hE hc i (c ⊗ₜ[E] d) x : summand f i) : A) =
      b d * (x : A) * f (Pi.single i c) := rfl

variable [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

private theorem summandRepresentation_injective (hf : Function.Injective f) (i : I) :
    Function.Injective (summandRepresentation f b hE hc i) := by
  let := isSimpleRing_baseChange E B (L i)
  let := summand_nontrivial f hf i
  exact (summandRepresentation f b hE hc i).toRingHom.injective

variable [Fintype I] [FiniteDimensional K A] [∀ i, FiniteDimensional K (L i)]

include b hE hc in
/-- Each nonzero summand has rank at least `n` over its coordinate field. The sum
of the dimensions over `K` forces equality on every summand. -/
private theorem finrank_summand_eq (hf : Function.Injective f) {n : ℕ}
    (hB : Module.finrank E B = n ^ 2)
    (hA : Module.finrank K A = Module.finrank K (∀ i, L i) * n) (i : I) :
    Module.finrank (L i) (summand f i) = n := by
  have hle (j : I) : n ≤ Module.finrank (L j) (summand f j) := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (summandRepresentation f b hE hc j).toLinearMap)
      (summandRepresentation_injective f b hE hc hf j)
    rw [Module.finrank_baseChange, hB, Module.finrank_linearMap, ← pow_two] at h
    exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp h
  have hsum :
      (∑ j, Module.finrank K (L j) * Module.finrank (L j) (summand f j)) =
        ∑ j, Module.finrank K (L j) * n := by
    simp_rw [Module.finrank_mul_finrank K (L _) (summand f _)]
    rw [← Module.finrank_pi_fintype, ← Finset.sum_mul, ← Module.finrank_pi_fintype,
      ← (summandEquiv f).finrank_eq, hA]
  refine le_antisymm (le_of_not_gt fun hi => ?_) (hle i)
  have hh := Finset.sum_lt_sum
    (fun j (_ : j ∈ Finset.univ) => Nat.mul_le_mul_left (Module.finrank K (L j)) (hle j))
    ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left hi Module.finrank_pos⟩
  exact (ne_of_lt hh) hsum.symm

private theorem summandRepresentation_surjective (hf : Function.Injective f) {n : ℕ}
    (hB : Module.finrank E B = n ^ 2)
    (hA : Module.finrank K A = Module.finrank K (∀ i, L i) * n) (i : I) :
    Function.Surjective (summandRepresentation f b hE hc i) := by
  have hdim : Module.finrank (L i) (L i ⊗[E] B) =
      Module.finrank (L i) (Module.End (L i) (summand f i)) := by
    rw [Module.finrank_baseChange, hB, Module.finrank_linearMap,
      finrank_summand_eq f b hE hc hf hB hA, pow_two]
  let ρ := (summandRepresentation f b hE hc i).toLinearMap
  change Function.Surjective ρ
  have hinj : Function.Injective ρ := summandRepresentation_injective f b hE hc hf i
  have hs : Function.Injective ρ ↔ Function.Surjective ρ :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := L i)
      (V := L i ⊗[E] B) (V₂ := Module.End (L i) (summand f i)) hdim (f := ρ)
  exact hs.mp hinj

end TensorAction

section IsotypicModules

variable {k S M N : Type*} [Field k] [Ring S] [Algebra k S] [FiniteDimensional k S]
  [IsSimpleRing S] [AddCommGroup M] [Module k M] [FiniteDimensional k M] [Nontrivial M]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N]

/-- Representations of a simple artinian algebra with the same finite dimension
have the same multiplicity of the unique simple module. -/
private theorem exists_intertwiningEquiv (ρ : S →ₐ[k] Module.End k M)
    (σ : S →ₐ[k] Module.End k N) (hdim : Module.finrank k M = Module.finrank k N) :
    ∃ e : M ≃ₗ[k] N, ∀ (s : S) (x : M), e (ρ s x) = σ s (e x) := by
  let : Module S M := Module.compHom M ρ.toRingHom
  let : Module S N := Module.compHom N σ.toRingHom
  let : IsScalarTower k S M := IsScalarTower.of_algebraMap_smul fun c x => by
    change ρ (algebraMap k S c) x = c • x
    rw [ρ.commutes, Module.algebraMap_end_apply]
  let : IsScalarTower k S N := IsScalarTower.of_algebraMap_smul fun c x => by
    change σ (algebraMap k S c) x = c • x
    rw [σ.commutes, Module.algebraMap_end_apply]
  let : IsArtinianRing S := IsArtinianRing.of_finite k S
  let : Module.Finite S M := Module.Finite.of_restrictScalars_finite k S _
  let : Module.Finite S N := Module.Finite.of_restrictScalars_finite k S _
  obtain ⟨V, hV⟩ := IsAtomic.exists_atom (Submodule S (M × N))
  let : IsSimpleModule S V := isSimpleModule_iff_isAtom.mpr hV
  let : Nontrivial V := IsSimpleModule.nontrivial S V
  let : FiniteDimensional k V :=
    Module.Finite.of_injective (V.restrictScalars k).subtype Subtype.val_injective
  have ht := IsSimpleRing.isIsotypic S (M × N) V
  obtain ⟨m, ⟨em⟩⟩ := (ht.of_injective (LinearMap.inl S M N) LinearMap.inl_injective).linearEquiv_fun
  obtain ⟨n, ⟨en⟩⟩ := (ht.of_injective (LinearMap.inr S M N) LinearMap.inr_injective).linearEquiv_fun
  rw [(em.restrictScalars k).finrank_eq, (en.restrictScalars k).finrank_eq] at hdim
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hdim
  have hmn : m = n := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := k) (M := V)) hdim
  subst n
  let e := em.trans en.symm
  exact ⟨e.restrictScalars k, fun s x => e.map_smul s x⟩

end IsotypicModules

section Centralizer

variable {K A E B : Type*} [Field K] [Ring A] [Algebra K A] [Field E] [Ring B] [Algebra E B]
  {I : Type*} [DecidableEq I] {L : I → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Algebra E (L i)]
  (f : (∀ i, L i) →ₐ[K] A)

private def mulRightOnSummand (x : A) (hx : ∀ y, x * f y = f y * x) (i : I)
    (v : summand f i) : summand f i :=
  ⟨(v : A) * x, (mem_summand f i _).mpr <| by
    rw [mul_assoc, hx, ← mul_assoc, (mem_summand f i _).mp v.2]⟩

private def summandRight (x : A) (hx : ∀ y, x * f y = f y * x) (i : I) :
    Module.End (L i) (summand f i) where
  toFun := mulRightOnSummand f x hx i
  map_add' v w := Subtype.ext (add_mul (v : A) (w : A) x)
  map_smul' c v := Subtype.ext (by
    change (((c • v : summand f i) : A) * x) =
      ((c • mulRightOnSummand f x hx i v : summand f i) : A)
    rw [summand_smul, summand_smul]
    change ((v : A) * f (Pi.single i c)) * x = ((v : A) * x) * f (Pi.single i c)
    rw [mul_assoc, mul_assoc, hx])

private theorem summandRight_apply (x : A) (hx : ∀ y, x * f y = f y * x) (i : I)
    (v : summand f i) :
    ((summandRight f x hx i v : summand f i) : A) = (v : A) * x := rfl

variable [Fintype I] [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  [FiniteDimensional K A] [∀ i, FiniteDimensional K (L i)]

/-- A commuting element acts on each summand by a scalar from its coordinate field. -/
private theorem centralizer_mem_range_of_product (b : B →+* A)
    (hE : ∀ c : E, b (algebraMap E B c) = f (fun i => algebraMap E (L i) c))
    (hc : ∀ (c : E) (x : A), Commute (b (algebraMap E B c)) x)
    (hf : Function.Injective f) {n : ℕ} (hB : Module.finrank E B = n ^ 2)
    (hA : Module.finrank K A = Module.finrank K (∀ i, L i) * n)
    (x : A) (hx : ∀ y, x * f y = f y * x) : x ∈ f.range := by
  classical
  have hscalar (i : I) : ∃ c : L i, summandRight f x hx i =
      algebraMap (L i) (Module.End (L i) (summand f i)) c := by
    apply (Algebra.IsCentral.mem_center_iff (L i)).mp
    rw [Subalgebra.mem_center_iff]
    intro T
    obtain ⟨s, rfl⟩ := summandRepresentation_surjective f b hE hc hf hB hA i T
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((summandRepresentation f b hE hc i s (summandRight f x hx i v) : summand f i) : A) =
      ((summandRight f x hx i (summandRepresentation f b hE hc i s v) : summand f i) : A)
    induction s using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [summandRight_apply, summandRepresentation_tmul, mul_assoc, hx]
    | add s t hs ht =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hs, ht]
  choose c hc' using hscalar
  have hcomponent (i : I) : f (Pi.single i 1) * x = f (Pi.single i (c i)) := by
    have h := congrArg (fun T : Module.End (L i) (summand f i) =>
      (T (summandProj f i 1) : A)) (hc' i)
    change (1 * f (Pi.single i 1)) * x =
      ((algebraMap (L i) (Module.End (L i) (summand f i)) (c i)) (summandProj f i 1) : A) at h
    rw [Module.algebraMap_end_apply, summand_smul] at h
    change (1 * f (Pi.single i 1)) * x = (1 * f (Pi.single i 1)) * f (Pi.single i (c i)) at h
    simpa only [one_mul, ← map_mul, ← Pi.single_mul] using h
  refine ⟨c, ?_⟩
  calc
    f c = ∑ i, f (Pi.single i (c i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = ∑ i, f (Pi.single i 1) * x := Finset.sum_congr rfl fun i _ => (hcomponent i).symm
    _ = x := by
      rw [← Finset.sum_mul, ← map_sum, (CompleteOrthogonalIdempotents.single L).complete,
        map_one, one_mul]

end Centralizer

section ProductConjugacy

variable {F K E B : Type*} [Field F] [Field K] [Algebra F K] [Field E] [Ring B]
  [Algebra F B] [Algebra E B] [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  [FiniteDimensional F B] {I : Type*} [Fintype I] [DecidableEq I] {L : I → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, Algebra E (L i)]
  [∀ i, FiniteDimensional K (L i)]

local notation "ιB" =>
  (AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := B)))
local notation "A" => (K ⊗[F] B)

/-- Isomorphisms of corresponding summands assemble into a map of the left
regular module. Its value at one is a conjugating unit. -/
private theorem exists_unit_conj_of_product (f g : (∀ i, L i) →ₐ[K] A)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfE : ∀ c : E, ιB (algebraMap E B c) = f (fun i => algebraMap E (L i) c))
    (hgE : ∀ c : E, ιB (algebraMap E B c) = g (fun i => algebraMap E (L i) c))
    (hc : ∀ (c : E) (x : A), Commute (ιB (algebraMap E B c)) x)
    {n : ℕ} (hB : Module.finrank E B = n ^ 2)
    (hA : Module.finrank K A = Module.finrank K (∀ i, L i) * n) :
    ∃ u : Aˣ, ∀ y, g y = u * f y * ↑u⁻¹ := by
  classical
  have hex (i : I) : ∃ e : summand g i ≃ₗ[L i] summand f i, ∀ (d : B) (v : summand g i),
      e (summandLeft g i (ιB d) v) = summandLeft f i (ιB d) (e v) := by
    let := isSimpleRing_baseChange E B (L i)
    let := summand_nontrivial g hg i
    have hdim := (finrank_summand_eq g ιB hgE hc hg hB hA i).trans
      (finrank_summand_eq f ιB hfE hc hf hB hA i).symm
    obtain ⟨e, he⟩ := exists_intertwiningEquiv (summandRepresentation g ιB hgE hc i)
      (summandRepresentation f ιB hfE hc i) hdim
    have hone (j : (∀ i, L i) →ₐ[K] A)
        (hj : ∀ c : E, ιB (algebraMap E B c) = j (fun i => algebraMap E (L i) c))
        (d : B) (v : summand j i) :
        summandRepresentation j ιB hj hc i ((1 : L i) ⊗ₜ[E] d) v = summandLeft j i (ιB d) v := by
      apply Subtype.ext
      rw [summandRepresentation_tmul, summandLeft_apply, mul_assoc, (mem_summand j i _).mp v.2]
    exact ⟨e, fun d v => by simpa only [hone] using he ((1 : L i) ⊗ₜ[E] d) v⟩
  choose e he using hex
  let Φ : A ≃ₗ[K] A := (summandEquiv g).trans
    ((LinearEquiv.piCongrRight fun i => (e i).restrictScalars K).trans (summandEquiv f).symm)
  have hΦ (x : A) : Φ x = ∑ i, ((e i (summandProj g i x) : summand f i) : A) := rfl
  have hΦB (d : B) (x : A) : Φ (ιB d * x) = ιB d * Φ x := by
    simp only [hΦ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : summandProj g i (ιB d * x) = summandLeft g i (ιB d) (summandProj g i x) :=
      Subtype.ext (mul_assoc _ _ _)
    rw [h, he, summandLeft_apply]
  have hleft (a x : A) : Φ (a * x) = a * Φ x := by
    induction a using TensorProduct.inductionOn with
    | tmul k d =>
      have h : (k ⊗ₜ[F] d : A) = k • ιB d := by
        change k ⊗ₜ[F] d = k • ((1 : K) ⊗ₜ[F] d)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [h, smul_mul_assoc, map_smul, hΦB]
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  have hright (x : A) (y : ∀ i, L i) : Φ (x * g y) = Φ x * f y := by
    simp only [hΦ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have h : summandProj g i (x * g y) = y i • summandProj g i x := by
      apply Subtype.ext
      rw [summand_smul]
      change x * g y * g (Pi.single i 1) = x * g (Pi.single i 1) * g (Pi.single i (y i))
      rw [mul_assoc, ← map_mul, ← Pi.single_mul_right, mul_one,
        mul_assoc, ← map_mul, ← Pi.single_mul, one_mul]
    rw [h, map_smul, summand_smul]
    let v := e i (summandProj g i x)
    change (v : A) * f (Pi.single i (y i)) = (v : A) * f y
    conv_rhs => rw [← (mem_summand f i _).mp v.2]
    rw [mul_assoc, ← map_mul, ← Pi.single_mul_left, one_mul]
  have hval (a : A) : Φ a = a * Φ 1 := by simpa only [mul_one] using hleft a 1
  have hu : IsUnit (Φ 1) :=
    IsUnit.isUnit_iff_mulRight_bijective.mpr ((funext hval : (Φ : A → A) = _) ▸ Φ.bijective)
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, fun y => ?_⟩
  have h := hright 1 y
  rw [one_mul, hval (g y), ← hu] at h
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

end ProductConjugacy

/-- Skolem–Noether conjugacy and self-centralization after an arbitrary field scalar extension. -/
theorem maximalSubfieldConjugacy : MaximalSubfieldConjugacyStatement.{u} := by
  classical
  intro F E B P K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB f g hf hg hfE hgE
  let : FiniteDimensional F B := Module.Finite.trans E B
  let : FiniteDimensional F P := Module.Finite.trans E P
  let : Algebra.IsSeparable F P := Algebra.IsSeparable.trans F E P
  let : Algebra.FormallyEtale F P := Algebra.FormallyEtale.of_isSeparable F P
  let : Algebra.Etale F P := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  obtain ⟨I, _, L, _, _, chart, hL⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[F] P)).mp inferInstance
  let : Fintype I := Fintype.ofFinite I
  let : ∀ i, FiniteDimensional K (L i) := fun i => (hL i).1
  let b := (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := B)).toRingHom
  let p := (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := P)).toRingHom
  let : ∀ i, Algebra E (L i) := fun i =>
    ((Pi.evalRingHom L i).comp (chart.toRingHom.comp (p.comp (algebraMap E P)))).toAlgebra
  let f' := f.comp chart.symm.toAlgHom
  let g' := g.comp chart.symm.toAlgHom
  have hf' : Function.Injective f' := hf.comp chart.symm.injective
  have hg' : Function.Injective g' := hg.comp chart.symm.injective
  have hE (c : E) : (fun i => algebraMap E (L i) c) = chart ((1 : K) ⊗ₜ[F] algebraMap E P c) := rfl
  have hfE' (c : E) : b (algebraMap E B c) = f' (fun i => algebraMap E (L i) c) := by
    rw [hE]
    simpa [f', b] using (hfE c).symm
  have hgE' (c : E) : b (algebraMap E B c) = g' (fun i => algebraMap E (L i) c) := by
    rw [hE]
    simpa [g', b] using (hgE c).symm
  have hc (c : E) (x : K ⊗[F] B) : Commute (b (algebraMap E B c)) x := by
    change ((1 : K) ⊗ₜ[F] algebraMap E B c) * x = x * ((1 : K) ⊗ₜ[F] algebraMap E B c)
    induction x using TensorProduct.inductionOn with
    | tmul k d => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        Algebra.commutes]
    | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
  have hA : Module.finrank K (K ⊗[F] B) = Module.finrank K (∀ i, L i) * Module.finrank E P := by
    rw [← chart.toLinearEquiv.finrank_eq, Module.finrank_baseChange, Module.finrank_baseChange,
      ← Module.finrank_mul_finrank F E B, ← Module.finrank_mul_finrank F E P, hB, pow_two, mul_assoc]
  obtain ⟨u, hu⟩ := exists_unit_conj_of_product f' g' hf' hg' hfE' hgE' hc hB hA
  refine ⟨⟨u, fun y => by simpa [f', g'] using hu (chart y)⟩, fun x hx => ?_⟩
  obtain ⟨c, hcx⟩ := centralizer_mem_range_of_product f' b hfE' hc hf' hB hA x
    (fun y => hx (chart.symm y))
  exact ⟨chart.symm c, hcx⟩

end Langlands.CentralSimple
