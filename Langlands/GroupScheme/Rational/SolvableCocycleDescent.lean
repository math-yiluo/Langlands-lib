import Langlands.GroupScheme.GaloisCocycleInflationRestriction
import Langlands.FieldTheory.SolvableGaloisTowerProof
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Descent of cocycles along solvable and cyclotomic extensions

Let `G` be an affine group scheme over a field `K` and `P` a property of prime numbers.
Suppose that for every finite intermediate field `F` of the separable closure of `K`, every
cocycle of the base change `G_F` on a Galois field cover of `F` of prime degree `q` with
`P q` is trivial. This module proves that a cocycle of `G` on a finite Galois field cover of
`K` is trivial as soon as it becomes trivial over a finite Galois extension `E/K` inside the
separable closure with solvable Galois group whose degree has only prime factors `q` with
`P q`, and in particular over `K⟮ζ⟯` for a primitive `N`-th root of unity `ζ` when every
prime factor `q` of `φ(N)` satisfies `P q`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisCocycle

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- The Galois values of a cocycle `ν` on `Spec M → Spec K` form the coboundary of one point
on the automorphisms of `M/K` that fix the intermediate field `F` of the separable closure
pointwise. -/
private def FixedCoboundary (M : IntermediateField K (SeparableClosure K))
    (ν : Cocycle G (GaloisCocycle.cover K M)) (F : IntermediateField K (SeparableClosure K)) :
    Prop :=
  ∃ f : G.affinePoints (CommAlgCat.of K M), ∀ σ : M ≃ₐ[K] M,
    (∀ x : M, (x : SeparableClosure K) ∈ F → σ x = x) →
      GaloisCocycle.value ν σ = f * (GaloisPoint.conjugate K M G σ f)⁻¹

private theorem fixedCoboundary_of_relative (M : IntermediateField K (SeparableClosure K))
    (ν : Cocycle G (GaloisCocycle.cover K M)) (F : IntermediateField K (SeparableClosure K))
    [Algebra F M] [IsScalarTower K F M]
    (hFM : ∀ x : F, ((algebraMap F M x : M) : SeparableClosure K) = x)
    (f : G.affinePoints (CommAlgCat.of K M))
    (hf : ∀ τ : M ≃ₐ[F] M, GaloisCocycle.value ν (τ.restrictScalars K) =
      f * (GaloisPoint.conjugate K M G (τ.restrictScalars K) f)⁻¹) :
    FixedCoboundary M ν F := by
  refine ⟨f, fun σ hσ => ?_⟩
  let τ : M ≃ₐ[F] M := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c =>
    hσ (algebraMap F M c) (by rw [hFM]; exact c.2))
  have hτ : τ.restrictScalars K = σ := AlgEquiv.ext fun _ => rfl
  rw [← hτ]
  exact hf τ

private theorem relative_of_fixedCoboundary (M : IntermediateField K (SeparableClosure K))
    (ν : Cocycle G (GaloisCocycle.cover K M)) (F : IntermediateField K (SeparableClosure K))
    [Algebra F M] [IsScalarTower K F M]
    (hFM : ∀ x : F, ((algebraMap F M x : M) : SeparableClosure K) = x)
    (h : FixedCoboundary M ν F) :
    ∃ f : G.affinePoints (CommAlgCat.of K M), ∀ τ : M ≃ₐ[F] M,
      GaloisCocycle.value ν (τ.restrictScalars K) =
        f * (GaloisPoint.conjugate K M G (τ.restrictScalars K) f)⁻¹ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun τ => hf _ fun x hx => ?_⟩
  have hx' : x = algebraMap F M ⟨x, hx⟩ := Subtype.ext (hFM ⟨x, hx⟩).symm
  rw [hx']
  exact τ.commutes _

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- One descent step: for intermediate fields `F ≤ F₁ ≤ M` of the separable closure with
`F₁/F` Galois of prime degree `q` with `P q`, a coboundary on the automorphisms fixing `F₁`
gives one on the automorphisms fixing `F`. -/
private theorem fixedCoboundary_step [IsAffineHom G.X.hom] (P : ℕ → Prop)
    (hcyc : ∀ (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
      (F₁ : Type u) [Field F₁] [Algebra F F₁] [FiniteDimensional F F₁] [IsGalois F F₁],
      (Module.finrank F F₁).Prime → P (Module.finrank F F₁) →
      ∀ ζ : Cocycle ((GroupScheme.baseChange (Spec.algebraMap K F)).obj G)
        (GaloisCocycle.cover F F₁), ζ.IsTrivial)
    (M : IntermediateField K (SeparableClosure K)) [FiniteDimensional K M] [IsGalois K M]
    (M₀ : Type u) [Field M₀] [Algebra K M₀] [Algebra M₀ M] [IsScalarTower K M₀ M] [Normal K M₀]
    (ξ : Cocycle G (GaloisCocycle.cover K M₀))
    {F F₁ : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    [FiniteDimensional K F₁] (hle : F ≤ F₁) (hF₁M : F₁ ≤ M)
    (hstep : letI : Algebra F F₁ := (IntermediateField.inclusion hle).toAlgebra
      IsGalois F F₁ ∧ (Module.finrank F F₁).Prime ∧ P (Module.finrank F F₁))
    (h : FixedCoboundary M (ξ.refine (GaloisCocycle.coverMap K M₀ M)) F₁) :
    FixedCoboundary M (ξ.refine (GaloisCocycle.coverMap K M₀ M)) F := by
  let : Algebra F F₁ := (IntermediateField.inclusion hle).toAlgebra
  let : Algebra F₁ M := (IntermediateField.inclusion hF₁M).toAlgebra
  let : Algebra F M := (IntermediateField.inclusion (hle.trans hF₁M)).toAlgebra
  have : IsScalarTower K F F₁ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K F₁ M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K F M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F₁ M := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F F₁ := Module.Finite.of_restrictScalars_finite K _ _
  obtain ⟨hgal, hprime, hP⟩ := hstep
  obtain ⟨f, hf⟩ := relative_of_fixedCoboundary M _ F₁ (fun _ => rfl) h
  obtain ⟨f', hf'⟩ :=
    GaloisCocycle.exists_value_refine_of_restrict ξ (hcyc F F₁ hprime hP) f hf
  exact fixedCoboundary_of_relative M _ F (fun _ => rfl) f' hf'

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Descent along a solvable extension.** Let `G` be an affine group scheme over `K` and
`P` a property of primes such that, for every finite intermediate field `F` of the separable
closure of `K`, every cocycle of `G_F` on a Galois field cover of `F` of prime degree `q`
with `P q` is trivial. Let `E/K` be a finite Galois extension inside the separable closure
with solvable Galois group, all of whose degree's prime factors satisfy `P`. Then a cocycle
of `G` on a finite Galois field cover of `K` that becomes trivial over `E` is trivial. -/
theorem isTrivial_of_solvable_of_baseChangePullback_isTrivial [IsAffineHom G.X.hom]
    (P : ℕ → Prop)
    (hcyc : ∀ (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
      (F₁ : Type u) [Field F₁] [Algebra F F₁] [FiniteDimensional F F₁] [IsGalois F F₁],
      (Module.finrank F F₁).Prime → P (Module.finrank F F₁) →
      ∀ ζ : Cocycle ((GroupScheme.baseChange (Spec.algebraMap K F)).obj G)
        (GaloisCocycle.cover F F₁), ζ.IsTrivial)
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    [Group.IsSolvable (E ≃ₐ[K] E)]
    (hE : ∀ q : ℕ, q.Prime → q ∣ Module.finrank K E → P q)
    (M₀ : Type u) [Field M₀] [Algebra K M₀] [FiniteDimensional K M₀] [IsGalois K M₀]
    (ξ : Cocycle G (GaloisCocycle.cover K M₀))
    (h : (ξ.baseChangePullback (Spec.algebraMap K E)).IsTrivial) : ξ.IsTrivial := by
  -- A finite Galois extension `M` of `K` inside the separable closure containing `E` and a
  -- copy of `M₀`.
  let emb : M₀ →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let φ : M₀ ≃ₐ[K] emb.fieldRange := AlgEquiv.ofInjectiveField emb
  have : IsGalois K emb.fieldRange := (AlgEquiv.transfer_galois φ).mp inferInstance
  have : FiniteDimensional K emb.fieldRange := LinearEquiv.finiteDimensional φ.toLinearEquiv
  let M : IntermediateField K (SeparableClosure K) := emb.fieldRange ⊔ E
  have : IsGalois K M := inferInstance
  have : FiniteDimensional K M := inferInstance
  let j : M₀ →ₐ[K] M := (IntermediateField.inclusion le_sup_left).comp φ.toAlgHom
  let : Algebra M₀ M := j.toAlgebra
  have : IsScalarTower K M₀ M := .of_algebraMap_eq fun x => (j.commutes x).symm
  -- The top of the tower.
  have hEM : E ≤ M := le_sup_right
  let : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite K _ _
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  obtain ⟨f, hf⟩ :=
    GaloisCocycle.exists_value_refine_of_baseChangePullback_isTrivial (F := E) (M := M) ξ h
  have htop := fixedCoboundary_of_relative M _ E (fun _ => rfl) f hf
  -- A tower of cyclic steps of prime degree from `K` to `E`, lifted to the separable closure.
  obtain ⟨n, T, h0, hlast, hsteps⟩ := Langlands.FieldTheory.solvableGaloisPrimeTower K E
  have key : ∀ i : Fin (n + 1),
      FixedCoboundary M (ξ.refine (GaloisCocycle.coverMap K M₀ M)) (lift (T i)) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => rw [hlast, lift_top]; exact htop
    | cast i ih =>
      obtain ⟨hle, hstep⟩ := hsteps i
      let A := T i.castSucc
      let B := T i.succ
      let : Algebra A B := (IntermediateField.inclusion hle).toAlgebra
      obtain ⟨_, hgal, -, hprime⟩ := hstep
      have hle' : lift A ≤ lift B := map_mono _ hle
      have : FiniteDimensional K (lift A) :=
        LinearEquiv.finiteDimensional (liftAlgEquiv A).toLinearEquiv
      have : FiniteDimensional K (lift B) :=
        LinearEquiv.finiteDimensional (liftAlgEquiv B).toLinearEquiv
      let : Algebra (lift A) (lift B) := (IntermediateField.inclusion hle').toAlgebra
      have hcomp : (algebraMap (lift A) (lift B)).comp (liftAlgEquiv A).toRingEquiv.toRingHom =
          (liftAlgEquiv B).toRingEquiv.toRingHom.comp (algebraMap A B) := by
        ext x
        rfl
      have hrank : Module.finrank A B = Module.finrank (lift A) (lift B) :=
        Algebra.finrank_eq_of_equiv_equiv _ _ hcomp
      have : IsScalarTower K A B := .of_algebraMap_eq fun _ => rfl
      have hdvd : Module.finrank A B ∣ Module.finrank K E := by
        have h1 := Module.finrank_mul_finrank K A B
        have h2 := Module.finrank_mul_finrank K B E
        exact Dvd.intro_left _ h1 |>.trans (Dvd.intro _ h2)
      refine fixedCoboundary_step P hcyc M M₀ ξ hle' ((lift_le _).trans hEM) ⟨?_, ?_, ?_⟩ ih
      · exact IsGalois.of_equiv_equiv (F := A) (E := B) (f := (liftAlgEquiv A).toRingEquiv)
          (g := (liftAlgEquiv B).toRingEquiv) (by ext x; rfl)
      · rw [← hrank]
        exact hprime
      · rw [← hrank]
        exact hE _ hprime hdvd
  -- The bottom of the tower.
  have hbot := key 0
  rw [h0, lift_bot] at hbot
  obtain ⟨f, hf⟩ := hbot
  refine GaloisCocycle.isTrivial_of_forall_value_refine ξ f fun σ => hf σ fun x hx => ?_
  obtain ⟨c, hc⟩ := mem_bot.mp hx
  rw [show x = algebraMap K M c from Subtype.ext hc.symm, σ.commutes]

/-- A prime factor of `φ(N)` divides `N` or divides `p - 1` for a prime factor `p` of `N`. -/
theorem prime_dvd_totient {N q : ℕ} (hq : q.Prime) (h : q ∣ N.totient) :
    q ∣ N ∨ ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ q ∣ p - 1 := by
  have h' : q ∣ N * ∏ p ∈ N.primeFactors, (p - 1) := by
    rw [← Nat.totient_mul_prod_primeFactors]
    exact h.mul_right _
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · exact Or.inl h1
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h1
    exact Or.inr ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hqp⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Descent along a cyclotomic extension.** Let `G` and `P` be as in
`isTrivial_of_solvable_of_baseChangePullback_isTrivial`, and let `ζ` be a primitive `N`-th
root of unity in the separable closure of `K`, where `N` is invertible in `K` and every prime
factor `q` of `φ(N)` satisfies `P q`. A cocycle of `G` on a finite Galois field cover of `K`
that becomes trivial over `K⟮ζ⟯` is trivial. -/
theorem isTrivial_of_cyclotomic_of_baseChangePullback_isTrivial [IsAffineHom G.X.hom]
    (P : ℕ → Prop)
    (hcyc : ∀ (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
      (F₁ : Type u) [Field F₁] [Algebra F F₁] [FiniteDimensional F F₁] [IsGalois F F₁],
      (Module.finrank F F₁).Prime → P (Module.finrank F F₁) →
      ∀ ζ : Cocycle ((GroupScheme.baseChange (Spec.algebraMap K F)).obj G)
        (GaloisCocycle.cover F F₁), ζ.IsTrivial)
    {N : ℕ} [NeZero (N : K)] (hN : ∀ q : ℕ, q.Prime → q ∣ N.totient → P q)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ N)
    (M₀ : Type u) [Field M₀] [Algebra K M₀] [FiniteDimensional K M₀] [IsGalois K M₀]
    (ξ : Cocycle G (GaloisCocycle.cover K M₀))
    (h : (ξ.baseChangePullback (Spec.algebraMap K K⟮ζ⟯)).IsTrivial) : ξ.IsTrivial := by
  have : NeZero N := NeZero.of_neZero_natCast K
  have : IsCyclotomicExtension {N} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {N} K _
  have : FiniteDimensional K K⟮ζ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hζ' : IsPrimitiveRoot (AdjoinSimple.gen K ζ) N :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hinj := hζ'.autToPow_injective K
  have : Group.IsSolvable (K⟮ζ⟯ ≃ₐ[K] K⟮ζ⟯) := Group.isSolvable_of_comm fun a b =>
    hinj (by rw [map_mul, map_mul, mul_comm])
  refine isTrivial_of_solvable_of_baseChangePullback_isTrivial P hcyc K⟮ζ⟯ (fun q hq hqd => ?_)
    M₀ ξ h
  refine hN q hq (hqd.trans ?_)
  rw [← IsGalois.card_aut_eq_finrank, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_injective _ hinj

end Langlands.GroupScheme.GaloisCocycle
