import Langlands.Endoscopy.Weighted.TameQuotientJet
import Langlands.Ngo.ToralPolynomialityProof

/-! # Polynomial coordinates of the tame Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo Langlands.CommutativeAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U]
  {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

namespace LeviQuotientChart
variable [Finite ι] {D : BasedDatum} {S : Set D.I} (C : LeviQuotientChart D S P)

omit [Module.Free ℤ U] [Module.Finite ℤ U] [Finite ι] in
include C in
theorem root_ne_zero (k : Type*) [Field k] [Algebra k K] {X : ToralPoint D K}
    (hr : ToralRegular X) (i : ι) : toralLinear k (P.root i) ≠ 0 := by
  intro h
  have he := congrArg (C.lift k X) h
  rw [← C.root, lift_linear, map_zero] at he
  exact hr _ he

include C in
theorem generators_of_regular (k : Type*) [Field k] [Algebra k K] {X : ToralPoint D K}
    (hr : ToralRegular X) (hw : IsUnit (Nat.card D.datum.weylGroup : K)) :
    Nonempty (ToralGenerators k P) := by
  have : Finite P.weylGroup := Ngo.finite_weylGroup P
  let B := Module.finBasis ℤ U
  let e := toralCoordinates k B
  obtain ⟨n, basis, _⟩ := gradedFiniteFlatFree k _ _ e (toralInvariants k P)
    (toralInvariants_component B P) (ToralWeyl.finite k P)
    (ToralWeyl.flat k P (C.weyl_unit k hw) (C.root_ne_zero k hr))
  let := Module.Free.of_basis basis
  let := Module.Finite.of_basis basis
  let A := (toralInvariants k P).map e.toAlgHom
  let f : toralInvariants k P ≃ₐ[k] A := e.subalgebraMap _
  have ht : IsRegularRing (toralAlgebra k U) := IsRegularRing.of_ringEquiv e.symm.toRingEquiv
  have hr' : IsRegularRing (toralInvariants k P) :=
    IsRegularRing.stacks_of_faithfullyFlat (toralAlgebra k U)
  have hf : Module.Finite A (MvPolynomial (Fin (Module.finrank ℤ U)) k) :=
    Module.Finite.of_equiv_equiv f.toRingEquiv e.toRingEquiv (by ext; rfl)
  have hc : ∀ d p, p ∈ A → MvPolynomial.homogeneousComponent d p ∈ A := by
    rintro d _ ⟨p, hp, rfl⟩
    exact ⟨_, toralInvariants_component B P ⟨p, hp⟩ d, e.apply_symm_apply _⟩
  obtain ⟨g, d, hd⟩ := gradedRegularSubalgebraPolynomial k _ A hc
    (IsRegularRing.of_ringEquiv f.toRingEquiv) hf
  refine ⟨⟨g.trans f.symm, d, fun i => (hd i).1, fun B' i => ?_⟩⟩
  apply toralCoordinates_change_homogeneous B B'
  change MvPolynomial.IsHomogeneous ((f (f.symm (g (MvPolynomial.X i)))).val) (d i)
  rw [f.apply_symm_apply]
  exact (hd i).2

end LeviQuotientChart

namespace InvariantCoordinates
open MvPolynomial
variable (T : ToralGenerators k P)

/-- The invariant point determined by values of the basic invariants. -/
def point (x : Fin (Module.finrank ℤ U) → K) : toralInvariants k P →ₐ[k] K :=
  (aeval x).comp T.equiv.symm.toAlgHom

@[simp] theorem point_generator (x : Fin (Module.finrank ℤ U) → K) (i) :
    point T x (T.equiv (X i)) = x i := by simp [point]

theorem point_ext {a b : toralInvariants k P →ₐ[k] K}
    (h : ∀ i, a (T.equiv (X i)) = b (T.equiv (X i))) : a = b := by
  have he : a.comp T.equiv.toAlgHom = b.comp T.equiv.toAlgHom := by
    ext i
    exact h i
  apply AlgHom.ext
  intro f
  obtain ⟨p, rfl⟩ := T.equiv.surjective f
  exact DFunLike.congr_fun he p

theorem point_values (a : toralInvariants k P →ₐ[k] K) :
    point T (fun i => a (T.equiv (X i))) = a := point_ext T (point_generator T _)

theorem sameJet_iff (x : Fin (Module.finrank ℤ U) → K) (v : AddValuation K (WithTop ℝ))
    (m : ℕ) (a : toralInvariants k P →ₐ[k] K) :
    SameGeneratorJet T v m a (point T x) ↔
      ∀ i, ((m : ℝ) : WithTop ℝ) ≤ v (a (T.equiv (X i)) - x i) := by
  simp only [SameGeneratorJet, point_generator]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
  [Algebra k F] [Algebra k (SeparableClosure F)] [IsScalarTower k F (SeparableClosure F)]

/-- Rationality reduces to a polynomial equation per generator for each Galois element. -/
theorem rational_iff (π : UnramifiedQuotient F Γ) (δ : Γ →* P.Aut)
    (x : Fin (Module.finrank ℤ U) → SeparableClosure F) :
    RationalQuotient π δ (point T x) ↔ ∀ (τ : Gal(SeparableClosure F/F)) i,
      aeval x (T.equiv.symm (invariantTransport k P (δ (π.proj τ)) (T.equiv (X i)))) =
        τ (x i) := by
  constructor
  · intro h τ i
    have he := h τ (T.equiv (X i))
    rw [point_generator] at he
    exact he
  · intro h τ f
    have he : (point T x).comp (invariantTransport k P (δ (π.proj τ))) =
        (τ.restrictScalars k).toAlgHom.comp (point T x) := by
      apply point_ext T
      intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, point_generator]
      exact h τ i
    exact DFunLike.congr_fun he f

/-- For a cyclic quotient only one lift of a generator needs a transport computation. -/
theorem rational_iff_generator (π : UnramifiedQuotient F Γ) (δ : Γ →* P.Aut)
    (σ : Gal(SeparableClosure F/F)) (hs : ∀ γ, ∃ m : ℕ, π.proj σ ^ m = γ)
    (x : Fin (Module.finrank ℤ U) → SeparableClosure F) :
    RationalQuotient π δ (point T x) ↔
      (∀ τ, π.proj τ = 1 → ∀ i, τ (x i) = x i) ∧
      ∀ i, aeval x (T.equiv.symm (invariantTransport k P (δ (π.proj σ)) (T.equiv (X i)))) =
        σ (x i) := by
  constructor
  · intro h
    refine ⟨?_, (rational_iff T π δ x).mp h σ⟩
    intro τ hτ i
    have he := h τ (T.equiv (X i))
    rw [hτ, map_one, map_one] at he
    change point T x (T.equiv (X i)) = τ (point T x (T.equiv (X i))) at he
    simpa only [point_generator] using he.symm
  · rintro ⟨hker, h⟩
    let a := point T x
    let d := invariantTransport k P (δ (π.proj σ))
    have he : a.comp d = (σ.restrictScalars k).toAlgHom.comp a := by
      apply point_ext T
      intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      unfold a
      rw [point_generator]
      exact h i
    have hp (m : ℕ) (f : toralInvariants k P) :
        a (invariantTransport k P (δ (π.proj σ ^ m)) f) = (σ ^ m) (a f) := by
      induction m with
      | zero => rw [pow_zero, map_one, map_one, pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ', map_mul, map_mul, pow_succ']
        change a (d (invariantTransport k P (δ (π.proj σ ^ n)) f)) = σ ((σ ^ n) (a f))
        rw [← ih]
        exact DFunLike.congr_fun he _
    apply (rational_iff T π δ x).mpr
    intro τ i
    obtain ⟨m, hm⟩ := hs (π.proj τ)
    rw [← hm]
    have hτ := hker ((σ ^ m)⁻¹ * τ) (by rw [map_mul, map_inv, map_pow, hm, inv_mul_cancel]) i
    have hτ' : τ (x i) = (σ ^ m) (x i) := by
      apply (σ ^ m).symm.injective
      rw [AlgEquiv.symm_apply_apply]
      exact hτ
    rw [hτ', ← point_generator T x i]
    exact hp m (T.equiv (X i))

end InvariantCoordinates
end Langlands.Endoscopy.Weighted
