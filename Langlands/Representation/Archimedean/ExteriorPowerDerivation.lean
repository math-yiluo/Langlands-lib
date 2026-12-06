import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # The derivation action of endomorphisms on exterior powers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem update_id_apply (q : ℕ) (A : Module.End R M) (i : Fin q) (x : Fin q → M) :
    (fun j => Function.update (fun _ : Fin q => (LinearMap.id : M →ₗ[R] M)) i A j (x j)) =
      Function.update x i (A (x i)) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The multilinear map `x ↦ ∑ i, ιMulti (update x i (A (x i)))`. -/
private def derivationMultilinear (q : ℕ) (A : Module.End R M) :
    MultilinearMap R (fun _ : Fin q => M) (⋀[R]^q M) :=
  ∑ i, (exteriorPower.ιMulti R q).toMultilinearMap.compLinearMap
    (Function.update (fun _ => LinearMap.id) i A)

private theorem derivationMultilinear_apply (q : ℕ) (A : Module.End R M) (x : Fin q → M) :
    derivationMultilinear q A x =
      ∑ i, exteriorPower.ιMulti R q (Function.update x i (A (x i))) := by
  simp only [derivationMultilinear, FunLike.coe_sum, Finset.sum_apply,
    MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap]
  exact Finset.sum_congr rfl fun i _ => congrArg (exteriorPower.ιMulti R q) (update_id_apply q A i x)

private theorem derivation_terms_cancel (q : ℕ) (A : Module.End R M) (x : Fin q → M)
    {a b : Fin q} (hab : x a = x b) (hne : a ≠ b) :
    ∑ i, exteriorPower.ιMulti R q (Function.update x i (A (x i))) = 0 := by
  rw [Fintype.sum_eq_add a b hne]
  · have hswap : Function.update x b (A (x b)) =
        Function.update x a (A (x a)) ∘ Equiv.swap a b := by
      funext j
      by_cases hja : j = a
      · subst hja
        simp [Function.update_of_ne hne, Function.update_of_ne hne.symm, hab]
      · by_cases hjb : j = b
        · subst hjb
          simp [hab]
        · simp [Function.update_of_ne hja, Function.update_of_ne hjb,
            Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [hswap, AlternatingMap.map_swap _ _ hne, add_neg_cancel]
  · intro c hc
    apply AlternatingMap.map_eq_zero_of_eq _ _ _ hne
    simp [Function.update_of_ne hc.1.symm, Function.update_of_ne hc.2.symm, hab]

/-- The alternating map `x ↦ ∑ i, ιMulti (update x i (A (x i)))`. -/
private def derivationAlternating (q : ℕ) (A : Module.End R M) :
    M [⋀^Fin q]→ₗ[R] ⋀[R]^q M :=
  { derivationMultilinear q A with
    map_eq_zero_of_eq' := fun x a b hab hne => by
      change derivationMultilinear q A x = 0
      rw [derivationMultilinear_apply]
      exact derivation_terms_cancel q A x hab hne }

private theorem derivationAlternating_apply (q : ℕ) (A : Module.End R M) (x : Fin q → M) :
    derivationAlternating q A x =
      ∑ i, exteriorPower.ιMulti R q (Function.update x i (A (x i))) :=
  derivationMultilinear_apply q A x

/-- The derivation extension of an endomorphism `A` of `M` to the exterior power `⋀^q M`,
acting on decomposable vectors by `A` in one factor at a time and summing. -/
def exteriorPowerDerivation (q : ℕ) : Module.End R M →ₗ[R] Module.End R (⋀[R]^q M) where
  toFun A := exteriorPower.alternatingMapLinearEquiv (derivationAlternating q A)
  map_add' A B := by
    rw [← map_add]
    congr 1
    ext x
    simp [derivationAlternating_apply, AlternatingMap.map_update_add, Finset.sum_add_distrib]
  map_smul' c A := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp [derivationAlternating_apply, AlternatingMap.map_update_smul, Finset.smul_sum]

theorem exteriorPowerDerivation_apply_ιMulti (q : ℕ) (A : Module.End R M) (x : Fin q → M) :
    exteriorPowerDerivation q A (exteriorPower.ιMulti R q x) =
      ∑ i, exteriorPower.ιMulti R q (Function.update x i (A (x i))) := by
  change exteriorPower.alternatingMapLinearEquiv (derivationAlternating q A)
    (exteriorPower.ιMulti R q x) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, derivationAlternating_apply]

private theorem derivation_comp_diag_off (q : ℕ) (A B : Module.End R M) (x : Fin q → M) :
    exteriorPowerDerivation q A (exteriorPowerDerivation q B (exteriorPower.ιMulti R q x)) =
      ∑ i, exteriorPower.ιMulti R q (Function.update x i (A (B (x i)))) +
        ∑ i, ∑ j, if i = j then 0 else
          exteriorPower.ιMulti R q
            (Function.update (Function.update x i (B (x i))) j (A (x j))) := by
  rw [exteriorPowerDerivation_apply_ιMulti, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exteriorPowerDerivation_apply_ιMulti,
    show exteriorPower.ιMulti R q (Function.update x i (A (B (x i)))) =
        ∑ j, if i = j then exteriorPower.ιMulti R q (Function.update x i (A (B (x i)))) else 0 by
      simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    simp
  · simp only [h, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm h)]

private theorem derivation_off_symm (q : ℕ) (A B : Module.End R M) (x : Fin q → M) :
    (∑ i, ∑ j, if i = j then (0 : ⋀[R]^q M) else
        exteriorPower.ιMulti R q
          (Function.update (Function.update x i (B (x i))) j (A (x j)))) =
      ∑ i, ∑ j, if i = j then 0 else
        exteriorPower.ιMulti R q
          (Function.update (Function.update x i (A (x i))) j (B (x j))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, Ne.symm h, ↓reduceIte, Function.update_comm h]

/-- The derivation extension preserves commutators. -/
theorem exteriorPowerDerivation_commutator (q : ℕ) (A B : Module.End R M) :
    exteriorPowerDerivation q (A * B - B * A) =
      exteriorPowerDerivation q A * exteriorPowerDerivation q B -
        exteriorPowerDerivation q B * exteriorPowerDerivation q A := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, Module.End.mul_apply]
  rw [derivation_comp_diag_off, derivation_comp_diag_off, derivation_off_symm q A B x,
    exteriorPowerDerivation_apply_ιMulti]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, AlternatingMap.map_update_sub,
    Finset.sum_sub_distrib]
  abel

/-- The derivation extension to `⋀^q M` as a Lie algebra homomorphism. -/
def exteriorPowerLieHom (q : ℕ) : Module.End R M →ₗ⁅R⁆ Module.End R (⋀[R]^q M) :=
  { exteriorPowerDerivation q with
    map_lie' := fun {A B} => by
      simp only [LieRing.of_associative_ring_bracket]
      exact exteriorPowerDerivation_commutator q A B }

@[simp]
theorem exteriorPowerLieHom_apply (q : ℕ) (A : Module.End R M) :
    exteriorPowerLieHom q A = exteriorPowerDerivation q A :=
  rfl

/-- A linear map intertwining two endomorphisms intertwines their derivation extensions. -/
theorem exteriorPower_map_comp_derivation {N : Type*} [AddCommGroup N] [Module R N] (q : ℕ)
    (f : M →ₗ[R] N) (A : Module.End R M) (B : Module.End R N) (h : f ∘ₗ A = B ∘ₗ f) :
    exteriorPower.map q f ∘ₗ exteriorPowerDerivation q A =
      exteriorPowerDerivation q B ∘ₗ exteriorPower.map q f := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPowerDerivation_apply_ιMulti, exteriorPower.map_apply_ιMulti, map_sum,
    Function.comp_update, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show f (A (x i)) = B (f (x i)) from LinearMap.congr_fun h (x i)]

/-- A complex multilinear form on a finite-dimensional space, evaluated along a weakly
differentiable family of arguments, has the product-rule derivative. -/
theorem hasDerivAt_multilinear_of_weak {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {q : ℕ} (Φ : MultilinearMap ℂ (fun _ : Fin q => V) ℂ)
    (y : ℝ → Fin q → V) (y' : Fin q → V)
    (hy : ∀ (i : Fin q) (μ : Module.Dual ℂ V), HasDerivAt (fun t => μ (y t i)) (μ (y' i)) 0) :
    HasDerivAt (fun t => Φ (y t)) (∑ i, Φ (Function.update (y 0) i (y' i))) 0 := by
  let b := Module.finBasis ℂ V
  let e := b.equivFun
  let p : ℝ → Fin q → Fin (Module.finrank ℂ V) → ℂ := fun t i => e (y t i)
  have hp : HasDerivAt p (fun i => e (y' i)) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
      change HasDerivAt (fun t => (b.coord j) (y t i)) ((b.coord j) (y' i)) 0
      exact hy i (b.coord j)
  let F : ContinuousMultilinearMap ℂ (fun _ : Fin q => Fin (Module.finrank ℂ V) → ℂ) ℂ :=
    ∑ j : Fin q → Fin (Module.finrank ℂ V),
      Φ (fun i => b (j i)) • ContinuousMultilinearMap.compContinuousLinearMap
        (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin q) ℂ)
        (fun i => ContinuousLinearMap.proj (j i))
  have hF (a : Fin q → V) : F (fun i => e (a i)) = Φ a := by
    calc
      _ = ∑ j : Fin q → Fin (Module.finrank ℂ V),
            (∏ i, b.coord (j i) (a i)) * Φ (fun i => b (j i)) := by
        classical
        simp [F, e, Module.Basis.equivFun_apply, mul_comm]
      _ = Φ (fun i => ∑ j, b.coord j (a i) • b j) := by
        rw [Φ.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
      _ = _ := congrArg Φ (funext fun i => b.sum_repr (a i))
  have hFd := ((F.hasFDerivAt (p 0)).restrictScalars ℝ).comp_hasDerivAt 0 hp
  have hright : F.linearDeriv (p 0) (fun i => e (y' i)) =
      ∑ i, Φ (Function.update (y 0) i (y' i)) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hF]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [p]
    · simp [p, Function.update_of_ne h]
  change HasDerivAt (fun t => F (p t)) (F.linearDeriv (p 0) (fun i => e (y' i))) 0 at hFd
  rwa [hright, funext fun t => hF (y t)] at hFd

/-- If a family of endomorphisms `g t` of a finite-dimensional complex space starts at the
identity and has weak derivative `A` at `0`, then its exterior powers have weak derivative
the derivation extension of `A`. -/
theorem hasDerivAt_exteriorPower_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (q : ℕ) (g : ℝ → Module.End ℂ V) (A : Module.End ℂ V)
    (hg0 : g 0 = 1)
    (hg : ∀ (v : V) (μ : Module.Dual ℂ V), HasDerivAt (fun t => μ (g t v)) (μ (A v)) 0)
    (w : ⋀[ℂ]^q V) (ℓ : Module.Dual ℂ (⋀[ℂ]^q V)) :
    HasDerivAt (fun t => ℓ (exteriorPower.map q (g t) w))
      (ℓ (exteriorPowerDerivation q A w)) 0 := by
  have hw : w ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    have h := hasDerivAt_multilinear_of_weak
      (ℓ.compAlternatingMap (exteriorPower.ιMulti ℂ q)).toMultilinearMap
      (fun t i => g t (x i)) (fun i => A (x i)) (fun i μ => hg (x i) μ)
    have h0 : (fun i => g 0 (x i)) = x := by
      funext i
      simp [hg0]
    simp only [h0, AlternatingMap.coe_multilinearMap, LinearMap.compAlternatingMap_apply] at h
    simp only [exteriorPower.map_apply_ιMulti, exteriorPowerDerivation_apply_ιMulti, map_sum]
    exact h
  | zero =>
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add z z' _ _ hz hz' =>
    simp only [map_add]
    exact HasDerivAt.add hz hz'
  | smul c z _ hz =>
    simp only [map_smul, smul_eq_mul]
    exact HasDerivAt.const_mul c hz

end Langlands.Archimedean
