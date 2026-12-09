import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.FiniteLength
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Trace

/-! # Two-sided ideals and traces on finite-dimensional simple and semisimple modules -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.SimpleModuleIsolation

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

section Image

variable (k R) (σ : Type*) [AddCommGroup σ] [Module k σ] [Module R σ] [IsScalarTower k R σ]

/-- The image `A_σ` of `R` in `End_k(σ)`. -/
abbrev image : Subalgebra k (Module.End k σ) := (Algebra.lsmul k k σ (A := R)).range

variable {k R σ}

/-- `σ` is simple over the image of `R` when it is simple over `R`. -/
theorem isSimpleModule_image [IsSimpleModule R σ] : IsSimpleModule (image k R σ) σ := by
  have hnt : Nontrivial σ := IsSimpleModule.nontrivial R σ
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hnt, fun v hv w => ?_⟩
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hv w
  exact ⟨⟨Algebra.lsmul k k σ r, r, rfl⟩, hr⟩

/-- The image of `R` in `End_k(σ)` acts on `σ` through `R`. -/
theorem image_smul (r : R) (v : σ) :
    (⟨Algebra.lsmul k k σ r, r, rfl⟩ : image k R σ) • v = r • v := rfl

/-- Evaluation on a basis embeds `A_σ` in a finite power of `σ`. -/
private def evaluation {ι : Type*} (b : Module.Basis ι k σ) :
    image k R σ →ₗ[image k R σ] (ι → σ) where
  toFun a i := a • b i
  map_add' a a' := by ext i; exact add_smul a a' (b i)
  map_smul' a a' := by ext i; exact mul_smul a a' (b i)

private theorem evaluation_injective {ι : Type*} (b : Module.Basis ι k σ) :
    Function.Injective (evaluation (R := R) b) := by
  intro a a' h
  apply Subtype.ext
  exact b.ext fun i => congrFun h i

variable [Module.Finite k σ]

/-- A finite power of a simple module is isotypic of the type of the module. -/
private theorem isIsotypicOfType_pi {A : Type*} [Ring A] (S : Type*) [AddCommGroup S]
    [Module A S] [IsSimpleModule A S] (ι : Type*) :
    IsIsotypicOfType A (ι → S) S := by
  intro m _
  have hm : m ≠ ⊥ := (isSimpleModule_iff_isAtom.mp inferInstance).1
  obtain ⟨i, hi⟩ : ∃ i, (LinearMap.proj i : (ι → S) →ₗ[A] S) ∘ₗ m.subtype ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hm
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    funext i
    exact LinearMap.congr_fun (hcon i) ⟨x, hx⟩
  exact ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)⟩

/-- **The image of `R` in `End_k(σ)` is a simple ring** when `σ` is a finite-dimensional
simple `R`-module: it acts faithfully on `σ`, so it embeds in a finite power of the simple
module `σ`; hence it is semisimple and isotypic (Wedderburn–Artin). -/
theorem isSimpleRing_image [IsSimpleModule R σ] : IsSimpleRing (image k R σ) := by
  have : IsSimpleModule (image k R σ) σ := isSimpleModule_image
  have hnt : Nontrivial σ := IsSimpleModule.nontrivial R σ
  let b := Module.finBasis k σ
  have hss : IsSemisimpleRing (image k R σ) :=
    IsSemisimpleModule.of_injective (evaluation (R := R) b) (evaluation_injective b)
  have hiso : IsIsotypic (image k R σ) (image k R σ) :=
    ((isIsotypicOfType_pi σ _).isIsotypic).of_injective (evaluation (R := R) b)
      (evaluation_injective b)
  have hnt' : Nontrivial (image k R σ) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : σ)
    have h1 : ((1 : image k R σ) : Module.End k σ) v = v := rfl
    rw [← h] at h1
    exact hv h1.symm
  exact (isSimpleRing_isArtinianRing_iff.mpr ⟨hss, hiso, hnt'⟩).1

include k in
/-- **Ideals between the annihilator and the unit.** Let `σ` be a finite-dimensional simple
`R`-module and `I` a two-sided ideal of `R` containing the annihilator of `σ` but not `1`.
Then `I` kills `σ`. -/
theorem smul_eq_zero_of_mem [IsSimpleModule R σ] (I : TwoSidedIdeal R)
    (hann : ∀ a : R, (∀ v : σ, a • v = 0) → a ∈ I) (hone : (1 : R) ∉ I) :
    ∀ a ∈ I, ∀ v : σ, a • v = 0 := by
  have hsimple := isSimpleRing_image (k := k) (R := R) (σ := σ)
  let φ := Algebra.lsmul k k σ (A := R)
  let J : TwoSidedIdeal (image k R σ) := TwoSidedIdeal.mk'
    {α | ∃ a ∈ I, φ a = (α : Module.End k σ)}
    ⟨0, I.zero_mem, map_zero φ⟩
    (fun ⟨a, ha, hα⟩ ⟨a', ha', hα'⟩ => ⟨a + a', I.add_mem ha ha', by
      rw [map_add, hα, hα']; rfl⟩)
    (fun ⟨a, ha, hα⟩ => ⟨-a, I.neg_mem ha, by rw [map_neg, hα]; rfl⟩)
    (fun {x y} ⟨a, ha, hα⟩ => by
      obtain ⟨r, hr⟩ := x.2
      exact ⟨r * a, I.mul_mem_left r a ha, by
        rw [map_mul, hα, show φ r = (x : Module.End k σ) from hr]; rfl⟩)
    (fun {x y} ⟨a, ha, hα⟩ => by
      obtain ⟨r, hr⟩ := y.2
      exact ⟨a * r, I.mul_mem_right a r ha, by
        rw [map_mul, hα, show φ r = (y : Module.End k σ) from hr]; rfl⟩)
  rcases hsimple.simple.eq_bot_or_eq_top J with hJ | hJ
  · intro a ha v
    have hmem : (⟨φ a, a, rfl⟩ : image k R σ) ∈ J :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨a, ha, rfl⟩
    rw [hJ, TwoSidedIdeal.mem_bot] at hmem
    have h := LinearMap.congr_fun (congrArg Subtype.val hmem) v
    exact h
  · exfalso
    have hmem : (1 : image k R σ) ∈ J := by rw [hJ]; trivial
    obtain ⟨a, ha, hα⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hmem
    apply hone
    have h1a : (1 : R) - a ∈ I := hann _ fun v => by
      rw [sub_smul, one_smul]
      have h := LinearMap.congr_fun hα v
      change a • v = v at h
      rw [h, sub_self]
    simpa using I.add_mem h1a ha

end Image

section Trace

variable {B : Type*} [AddCommGroup B] [Module k B] [Module R B] [IsScalarTower k R B]
  [Module.Finite k B] {P : Type*} [AddCommGroup P] [Module k P] [Module R P]
  [IsScalarTower k R P] [Module.Finite k P]

omit [Module.Finite k B] [Module.Finite k P] in
/-- On a simple submodule isomorphic to `P`, the trace of `x` is its trace on `P`. -/
private theorem trace_restrict_eq_of_equiv (σ : Submodule R B) (e : P ≃ₗ[R] σ) (x : R)
    (hx : Set.MapsTo (DistribSMul.toLinearMap k B x) (σ.restrictScalars k)
      (σ.restrictScalars k)) :
    LinearMap.trace k (σ.restrictScalars k) ((DistribSMul.toLinearMap k B x).restrict hx) =
      LinearMap.trace k P (DistribSMul.toLinearMap k P x) := by
  let e' : P ≃ₗ[k] σ.restrictScalars k := e.restrictScalars k
  rw [← LinearMap.trace_conj' (DistribSMul.toLinearMap k P x) e']
  congr 1
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change x • (v : B) = ((e (x • e.symm ⟨v, v.2⟩) : σ) : B)
  rw [e.map_smul, e.apply_symm_apply]
  rfl

omit [Module.Finite k P] in
/-- **Traces on a semisimple module through an isolating pair.** Let `B` be a
finite-dimensional semisimple `R`-module and `P` an `R`-module (no finiteness of `P` is
assumed; traces are `LinearMap.trace`). Let
`x, y ∈ R` kill every simple submodule of `B` not isomorphic to `P`, and suppose
`tr(x | P) = c · tr(y | P)`. Then `tr(x | B) = c · tr(y | B)`: decompose `B` as a finite
direct sum of simple submodules and compare the traces summand by summand. -/
theorem trace_eq_mul_trace_of_isolated [IsSemisimpleModule R B] (x y : R) (c : k)
    (hP : LinearMap.trace k P (DistribSMul.toLinearMap k P x) =
      c * LinearMap.trace k P (DistribSMul.toLinearMap k P y))
    (hiso : ∀ σ : Submodule R B, IsSimpleModule R σ → IsEmpty (P ≃ₗ[R] σ) →
      ∀ v ∈ σ, x • v = 0 ∧ y • v = 0) :
    LinearMap.trace k B (DistribSMul.toLinearMap k B x) =
      c * LinearMap.trace k B (DistribSMul.toLinearMap k B y) := by
  classical
  have hfinR : Module.Finite R B := Module.Finite.of_restrictScalars_finite k R B
  obtain ⟨s, hfin, hind, htop, hsimple⟩ :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := B)).out 1 5).mp hfinR
  have : Fintype s := hfin.fintype
  let N : s → Submodule k B := fun i => (i : Submodule R B).restrictScalars k
  have hint : DirectSum.IsInternal (fun i : s => (i : Submodule R B)) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · exact (sSupIndep_iff _).mp hind
    · rw [← htop, sSup_eq_iSup']
  have hintk : DirectSum.IsInternal N := hint
  have hmaps : ∀ (z : R) (i : s), Set.MapsTo (DistribSMul.toLinearMap k B z) (N i) (N i) :=
    fun z i v hv => (i : Submodule R B).smul_mem z hv
  rw [LinearMap.trace_eq_sum_trace_restrict hintk (hmaps x),
    LinearMap.trace_eq_sum_trace_restrict hintk (hmaps y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : IsSimpleModule R (i : Submodule R B) := hsimple i i.2
  by_cases he : Nonempty (P ≃ₗ[R] (i : Submodule R B))
  · obtain ⟨e⟩ := he
    rw [trace_restrict_eq_of_equiv _ e x (hmaps x i), trace_restrict_eq_of_equiv _ e y (hmaps y i),
      hP]
  · have hzero := hiso i this (not_nonempty_iff.mp he)
    have hx : (DistribSMul.toLinearMap k B x).restrict (hmaps x i) = 0 :=
      LinearMap.ext fun v => Subtype.ext (hzero v v.2).1
    have hy : (DistribSMul.toLinearMap k B y).restrict (hmaps y i) = 0 :=
      LinearMap.ext fun v => Subtype.ext (hzero v v.2).2
    rw [hx, hy, map_zero, mul_zero]

end Trace

end Langlands.Algebra.SimpleModuleIsolation
