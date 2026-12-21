import Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhood
import Langlands.Endoscopy.Weighted.RegularToralSemisimple
import Langlands.Endoscopy.Weighted.RegularToralCommuting
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix

/-! # Closed regular toral orbits from a slice, semisimplicity and finiteness -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped GroupScheme.Lie.FieldLie

universe u

attribute [local instance] actualDescentPointTop actualDescentLieTop actualDescentLieContinuousAdd

section Linear

variable {K : Type*} [Field K]

/-- A linear map intertwining two endomorphisms intertwines every polynomial in them. -/
theorem comp_aeval_of_comp {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] (f : M₁ →ₗ[K] M₂) {a : Module.End K M₁} {b : Module.End K M₂}
    (h : f ∘ₗ a = b ∘ₗ f) (q : Polynomial K) :
    f ∘ₗ Polynomial.aeval a q = Polynomial.aeval b q ∘ₗ f := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n c =>
    have hpow := Module.End.commute_pow_left_of_commute h.symm n
    ext v
    have hv := congrArg (fun φ => φ v) hpow
    simp only [LinearMap.comp_apply] at hv
    simp only [Polynomial.aeval_monomial, LinearMap.comp_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul, hv]

/-- If `a` is nilpotent and `N(0) ≠ 0`, then `N(a)` is a unit. -/
theorem isUnit_aeval_of_isNilpotent {A : Type*} [Ring A] [Algebra K A] {a : A}
    (ha : IsNilpotent a) {N : Polynomial K} (hN : N.eval 0 ≠ 0) :
    IsUnit (Polynomial.aeval a N) := by
  have h := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add N)
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
  rw [← h]
  have hc : N.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  refine IsNilpotent.isUnit_add_right_of_commute ?_ ((IsUnit.mk0 _ hc).map (algebraMap K A))
    (Algebra.commute_algebraMap_right _ _)
  have hcomm : Commute a (Polynomial.aeval a N.divX) := by
    simpa using (Commute.all Polynomial.X N.divX).map (Polynomial.aeval a)
  exact hcomm.isNilpotent_mul_right ha

variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The Fitting decomposition of `ad y`: the generalized kernel of `ad y` and the range of
`ad y` together span the Lie algebra. -/
theorem maxGenEigenspace_sup_range_ad (y : L) :
    (LieAlgebra.ad K L y).maxGenEigenspace 0 ⊔ LinearMap.range (LieAlgebra.ad K L y) = ⊤ := by
  obtain ⟨n, hn⟩ :=
    (LinearMap.eventually_isCompl_ker_pow_range_pow (LieAlgebra.ad K L y)).exists_forall_of_atTop
  have h := hn (n + 1) (by omega)
  rw [eq_top_iff, ← h.sup_eq_top]
  refine sup_le_sup ?_ ?_
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨n + 1, by simpa using hz⟩
  · rw [pow_succ', Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _

end Linear

/-- Closedness of geometrically regular toral orbits follows from the slice statement, the
semisimplicity statement and the finiteness statement. -/
theorem regularToralOrbitClosed_of_inputs (h1 : AdjointSliceStatement.{u})
    (h2 : RegularToralSemisimpleStatement.{u}) (h3 : RegularToralCommutingFiniteStatement.{u}) :
    RegularToralOrbitClosedStatement.{u} := by
  intro F _ _ _ _ G _ _ _ hG x hx
  classical
  have : Smooth G.X.hom := hG.smooth
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  -- the module topology is Hausdorff
  have : T2Space (Space G) := by
    let e := (Module.finBasis F (Space G)).equivFun
    exact T2Space.of_injective_continuous e.injective
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  have hT1 : T1Space (Space G) := T2Space.t1Space
  set O : Set (Space G) := orbit (rationalPoints G) x with hO
  obtain ⟨N, hN0, hN⟩ := h2 G x hx
  -- every point of the orbit satisfies the same polynomial identity
  have hconj : ∀ s ∈ O, LieAlgebra.ad F (Space G) s *
      Polynomial.aeval (LieAlgebra.ad F (Space G) s) N = 0 := by
    rintro s ⟨g, rfl⟩
    let e := RationalLie.conjugation G g
    have hint : e.toLinearEquiv.toLinearMap ∘ₗ LieAlgebra.ad F (Space G) x =
        LieAlgebra.ad F (Space G) (g • x) ∘ₗ e.toLinearEquiv.toLinearMap := by
      ext z
      simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
        LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie]
      rfl
    have hc := comp_aeval_of_comp _ hint N
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective z
    have hc' := congrArg (fun φ => φ w) hc
    have hi' := congrArg (fun φ => φ (Polynomial.aeval (LieAlgebra.ad F (Space G) x) N w)) hint
    have hN' := congrArg (fun φ => φ w) hN
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc' hi'
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at hN' ⊢
    rw [← hc', ← hi', hN', map_zero]
  refine closure_subset_iff_isClosed.mp ?_
  intro y hy
  -- the generalized kernel of `ad y`
  set V : Submodule F (Space G) := (LieAlgebra.ad F (Space G) y).maxGenEigenspace 0 with hV
  have hyV : y ∈ V := LieSubalgebra.self_mem_engel F y
  have hVlie : ∀ a ∈ V, ∀ b ∈ V, ⁅a, b⁆ ∈ V := fun a ha b hb =>
    (LieSubalgebra.engel F y).lie_mem ha hb
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let P := Submodule.projectionOnto V W hVW
  have hP : ∀ v (hv : v ∈ V), P v = ⟨v, hv⟩ := fun v hv =>
    Submodule.projectionOnto_apply_left hVW ⟨v, hv⟩
  -- the restriction of `ad z` to `V`, extended linearly in `z` through the projection `P`
  let A : Space G →ₗ[F] Module.End F V :=
    { toFun := fun z => P ∘ₗ LieAlgebra.ad F (Space G) z ∘ₗ V.subtype
      map_add' := fun a b => by
        simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun c a => by
        simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply] }
  have hA : ∀ z ∈ V, V.subtype ∘ₗ A z = LieAlgebra.ad F (Space G) z ∘ₗ V.subtype := by
    intro z hz
    ext ⟨v, hv⟩
    simp [A, hP _ (hVlie z hz v hv)]
  have hnil : IsNilpotent (A y) := by
    have h0 := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap
      (LieAlgebra.ad F (Space G) y) 0
    convert h0 using 1
    ext ⟨v, hv⟩
    have hv' : ⁅y, v⁆ ∈ V := hVlie y hyV v hv
    simp [A, hP _ hv']
  -- a continuous determinant detecting invertibility of `N` at the restriction
  let b := Module.finBasis F V
  let Φ : Space G →ₗ[F] Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F :=
    (LinearMap.toMatrixAlgEquiv b).toLinearMap ∘ₗ A
  have hΦ : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ
  let ψ : Space G → F := fun z => (Polynomial.aeval (Φ z) N).det
  have hψ : Continuous ψ := (N.continuous_aeval.comp hΦ).matrix_det
  have hΦN : ∀ z, Polynomial.aeval (Φ z) N =
      LinearMap.toMatrixAlgEquiv b (Polynomial.aeval (A z) N) := fun z => by
    simp only [Φ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    exact Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) (A z) N
  have hψy : ψ y ≠ 0 := by
    have hu := (isUnit_aeval_of_isNilpotent hnil hN0).map (LinearMap.toMatrixAlgEquiv b)
    rw [← hΦN] at hu
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  set U : Set (Space G) := ψ ⁻¹' {0}ᶜ with hU
  have hUo : U ∈ 𝓝 y := (isOpen_compl_singleton.preimage hψ).mem_nhds hψy
  -- on `O ∩ V ∩ U` the restricted adjoint endomorphism vanishes
  have hvanish : ∀ s ∈ O, s ∈ V → s ∈ U → ∀ v ∈ V, ⁅s, v⁆ = 0 := by
    intro s hsO hsV hsU v hv
    have hunit : IsUnit (Polynomial.aeval (A s) N) := by
      have h := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hsU)
      rw [hΦN] at h
      simpa using h.map (LinearMap.toMatrixAlgEquiv b).symm
    have hzero : A s * Polynomial.aeval (A s) N = 0 := by
      apply LinearMap.ext
      intro w
      apply Subtype.val_injective
      have h₁ := congrArg (fun φ => φ w)
        (comp_aeval_of_comp V.subtype (hA s hsV) N)
      have h₂ := congrArg (fun φ => φ (w : Space G)) (hconj s hsO)
      have h₃ := congrArg (fun φ => φ (Polynomial.aeval (A s) N w)) (hA s hsV)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h₁ h₃
      simp only [Module.End.mul_apply, LinearMap.zero_apply, Submodule.coe_zero] at h₂ ⊢
      rw [h₃, h₁, h₂]
    have hAs : A s = 0 := (hunit.mul_left_eq_zero).mp hzero
    have := congrArg (fun φ => (φ ⟨v, hv⟩ : Space G)) (hA s hsV)
    simpa [hAs] using this.symm
  -- `y` lies in the closure of `O ∩ V ∩ U`
  set T : Set (Space G) := {s | s ∈ O ∧ s ∈ V ∧ s ∈ U} with hT
  have hyT : y ∈ closure T := by
    rw [mem_closure_iff_nhds]
    intro M hM
    have hS := h1 G y V hyV (maxGenEigenspace_sup_range_ad y) (U ∩ M) (inter_mem hUo hM)
    obtain ⟨o, ⟨g, v, hv, hvM, rfl⟩, hoO⟩ := (mem_closure_iff_nhds.mp hy) _ hS
    refine ⟨v, hvM.2, ?_, hv, hvM.1⟩
    obtain ⟨h, hh⟩ := hoO
    refine ⟨g⁻¹ * h, ?_⟩
    change (g⁻¹ * h) • x = v
    change h • x = g • v at hh
    rw [mul_smul, hh, inv_smul_smul]
  -- `T` is finite
  have hTfin : T.Finite := by
    rcases T.eq_empty_or_nonempty with hTe | ⟨s₀, hs₀O, hs₀V, hs₀U⟩
    · rw [hTe]; exact Set.finite_empty
    obtain ⟨h, rfl⟩ := hs₀O
    refine ((h3 G x hx).image (fun t => h • t)).subset ?_
    rintro s ⟨hsO, hsV, hsU⟩
    refine ⟨h⁻¹ • s, ⟨?_, ?_⟩, smul_inv_smul h s⟩
    · obtain ⟨k, rfl⟩ := hsO
      exact ⟨h⁻¹ * k, mul_smul _ _ _⟩
    · have h0 : ⁅s, h • x⁆ = 0 := hvanish s hsO hsV hsU _ hs₀V
      have := congrArg (fun z => h⁻¹ • z) h0
      simpa only [LeviDescentActual.smul_lie_rational, LeviDescentActual.smul_zero_rational,
        inv_smul_smul] using this
  rw [hTfin.isClosed.closure_eq] at hyT
  exact hyT.1

end Langlands.Endoscopy.Weighted.RationalLie
