import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalDecomposition
import Langlands.Global.AdelicL2OneParameterCommutation
import Langlands.Global.AdelicL2BoundedInfinitesimalIntertwiningProof
import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Representation.Archimedean.SmoothFunctionalOrbit
import Langlands.Representation.Archimedean.AdmissibleCompactFiniteClosure
import Langlands.Geometry.Manifold.OneParameterSubgroupGenerationProof
import Langlands.Global.InfiniteAdelicCompactComponentCoverageProof
import Langlands.Representation.Archimedean.GKHilbertIrreducibility

/-! # Closures in `L²([GG])` of admissible `(𝔤, K_∞)`-modules of forms

See `SimilitudeAutomorphicCuspidalClosure.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology Manifold ContDiff
  InnerProductSpace Matrix
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors InfiniteAdelicGroupPoints
open Langlands.Geometry.Manifold

section Generic

variable {K V V' : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']

/-- An injective intertwiner carries a stable `K`-admissible subspace onto an admissible
subrepresentation. -/
theorem isAdmissibleGKModule_of_injective_map {κ : Representation ℂ K V}
    {ρ : Representation ℂ K V'} (Φ : V →ₗ[ℂ] V') (hΦ : Function.Injective Φ)
    (hΦκ : ∀ k v, Φ (κ k v) = ρ k (Φ v)) (W : Submodule ℂ V) (S : Subrepresentation ρ)
    (hS : S.toSubmodule = W.map Φ) (hW : Automorphic.PlaceComponent.IsAdmissible κ W) :
    Langlands.Archimedean.IsAdmissibleGKModule S.toRepresentation := by
  intro m τ hτ
  have : FiniteDimensional ℂ (Automorphic.PlaceComponent.intertwiners κ W m τ) := hW m τ hτ
  let e : S.toSubmodule ≃ₗ[ℂ] W :=
    (LinearEquiv.ofEq _ _ hS).trans (Submodule.equivMapOfInjective Φ hΦ W).symm
  have he (y : S.toSubmodule) : Φ (e y : V) = (y : V') := by
    change ((Submodule.equivMapOfInjective Φ hΦ W)
      ((Submodule.equivMapOfInjective Φ hΦ W).symm (LinearEquiv.ofEq _ _ hS y)) : V') = y
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let f : Langlands.Archimedean.gkIntertwiners S.toRepresentation m τ →ₗ[ℂ]
      Automorphic.PlaceComponent.intertwiners κ W m τ :=
    { toFun := fun T => ⟨W.subtype ∘ₗ e.toLinearMap ∘ₗ T.val,
        fun x => (e (T.val x)).2, fun k x => by
          apply hΦ
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
          rw [hΦκ, he, he, T.property k x]
          rfl⟩
      map_add' := fun S T => Subtype.ext (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, Submodule.coe_add, LinearMap.add_apply, map_add,
          Submodule.coe_subtype, LinearEquiv.coe_coe])
      map_smul' := fun c T => Subtype.ext (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, Submodule.coe_smul, LinearMap.smul_apply, map_smul,
          Submodule.coe_subtype, LinearEquiv.coe_coe, RingHom.id_apply]) }
  refine Module.Finite.of_injective f fun S T h => Subtype.ext (LinearMap.ext fun x => ?_)
  have h1 := congrArg (fun A : Automorphic.PlaceComponent.intertwiners κ W m τ =>
    (A : (Fin m → ℂ) →ₗ[ℂ] V) x) h
  exact e.injective (Subtype.ext h1)

/-- An operator commuting with a representation preserves its finite vectors. -/
theorem isFiniteVector_apply_of_commute {G : Type*} [Monoid G] {ρ : Representation ℂ G V}
    (T : V →ₗ[ℂ] V) (hT : ∀ g v, T (ρ g v) = ρ g (T v)) {v : V}
    (hv : FiniteVectors.IsFiniteVector ρ v) : FiniteVectors.IsFiniteVector ρ (T v) := by
  have hle : FiniteVectors.orbitSpan ρ (T v) ≤ (FiniteVectors.orbitSpan ρ v).map T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨ρ g v, Submodule.subset_span ⟨g, rfl⟩, hT g v⟩
  have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hv
  exact Submodule.finiteDimensional_of_le hle

/-- The weak Lie relation for an orthogonal projection. Let `P` be the orthogonal projection
onto `Wc ⊇ M`, let `L` be skew on a set `S ⊇ M` and preserve `M`. If `P x, P y ∈ M` for
`x, y ∈ S`, then `⟪P (L x), y⟫ + ⟪P x, L y⟫ = 0`. -/
theorem inner_starProjection_lie_add_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (Wc : Submodule ℂ E) [Wc.HasOrthogonalProjection]
    (M : Submodule ℂ E) (hM : M ≤ Wc) (L : E → E) (S : Set E) (hMS : ∀ m ∈ M, m ∈ S)
    (hML : ∀ m ∈ M, L m ∈ M) (hskew : ∀ x ∈ S, ∀ y ∈ S, ⟪x, L y⟫_ℂ = -⟪L x, y⟫_ℂ)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (ha : Wc.starProjection x ∈ M)
    (hb : Wc.starProjection y ∈ M) :
    ⟪Wc.starProjection (L x), y⟫_ℂ + ⟪Wc.starProjection x, L y⟫_ℂ = 0 := by
  set P := Wc.starProjection
  have hPfix {u : E} (hu : u ∈ Wc) : P u = u := (Wc.starProjection_eq_self_iff).mpr hu
  have hPsymm (u v : E) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ :=
    Submodule.inner_starProjection_left_eq_right Wc u v
  have hDa : P (L (P x)) = L (P x) := hPfix (hM (hML _ ha))
  have hDb : P (L (P y)) = L (P y) := hPfix (hM (hML _ hb))
  have e1 : ⟪P (L x), y⟫_ℂ = ⟪L x, P y⟫_ℂ := hPsymm _ _
  have e2 : ⟪x, L (P y)⟫_ℂ = -⟪L x, P y⟫_ℂ := hskew x hx (P y) (hMS _ hb)
  have e3 : ⟪P x, L (P y)⟫_ℂ = ⟪x, L (P y)⟫_ℂ := by rw [hPsymm, hDb]
  have e4 : ⟪P x, L (P y)⟫_ℂ = -⟪L (P x), P y⟫_ℂ := hskew _ (hMS _ ha) _ (hMS _ hb)
  have e5 : ⟪L (P x), P y⟫_ℂ = ⟪L (P x), y⟫_ℂ := by rw [← hPsymm, hDa]
  have e6 : ⟪P x, L y⟫_ℂ = -⟪L (P x), y⟫_ℂ := hskew _ (hMS _ ha) y hy
  linear_combination e1 + e2 + e3 - e4 + e5 + e6

/-- An operator commuting on an invariant set `V` with a subgroup `K` meeting every connected
component of a real Lie group `H`, and with every smooth one-parameter subgroup of `H`,
commutes on `V` with all of `H`; this uses the generation of the identity component by
one-parameter subgroups. -/
theorem commute_of_oneParameter_of_components {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] {H : Type} [TopologicalSpace H] [ChartedSpace A H]
    [Group H] [LieGroup 𝓘(ℝ, A) ∞ H] [ContinuousMul H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : H →* (E →L[ℂ] E)) (V : Set E) (hV : ∀ a, ∀ x ∈ V, π a x ∈ V)
    (P : E →L[ℂ] E) (K : Subgroup H) (hcov : ∀ g : H, ∃ k ∈ K, g ∈ connectedComponent k)
    (hPK : ∀ k ∈ K, ∀ x ∈ V, P (π k x) = π k (P x))
    (hPc : ∀ c : ℝ → H, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, A) ∞ c → (∀ s t, c (s + t) = c s * c t) →
      ∀ x ∈ V, P (π (c 1) x) = π (c 1) (P x))
    (g : H) (x : E) (hx : x ∈ V) : P (π g x) = π g (P x) := by
  have hπcancel (a : H) (y : E) : π a⁻¹ (π a y) = y := by
    rw [← mul_apply_eq_comp, ← _root_.map_mul, inv_mul_cancel, _root_.map_one,
      one_apply_eq_self]
  have hπcancel' (a : H) (y : E) : π a (π a⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← _root_.map_mul, mul_inv_cancel, _root_.map_one,
      one_apply_eq_self]
  let S : Subgroup H :=
    { carrier := {a | ∀ x ∈ V, P (π a x) = π a (P x)}
      one_mem' := by
        intro x _
        simp only [_root_.map_one, one_apply_eq_self]
      mul_mem' := by
        intro a b ha hb x hx
        have ha' : ∀ y ∈ V, P (π a y) = π a (P y) := ha
        have hb' : ∀ y ∈ V, P (π b y) = π b (P y) := hb
        show P (π (a * b) x) = π (a * b) (P x)
        rw [_root_.map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha' (π b x) (hV b x hx),
          hb' x hx]
      inv_mem' := by
        intro a ha x hx
        have ha' : ∀ y ∈ V, P (π a y) = π a (P y) := ha
        show P (π a⁻¹ x) = π a⁻¹ (P x)
        have h := ha' (π a⁻¹ x) (hV a⁻¹ x hx)
        rw [hπcancel' a x] at h
        rw [h, hπcancel a] }
  have hSmem (a : H) : a ∈ S ↔ ∀ y ∈ V, P (π a y) = π a (P y) := Iff.rfl
  have hSgen : connectedComponent (1 : H) ⊆ (S : Set H) := by
    rw [← Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0} A H]
    refine SetLike.coe_subset_coe.mpr ((Subgroup.closure_le S).mpr ?_)
    rintro a ⟨c, hc, hmul, rfl⟩
    exact (hSmem (c 1)).mpr fun x hx => hPc c hc hmul x hx
  obtain ⟨k, hk, hg⟩ := hcov g
  have hcont : Continuous fun h : H => k⁻¹ * h := continuous_const.mul continuous_id
  have h1 : k⁻¹ * g ∈ connectedComponent (1 : H) := by
    have := hcont.image_connectedComponent_subset k ⟨g, hg, rfl⟩
    simpa only [inv_mul_cancel] using this
  have h2 : k * (k⁻¹ * g) ∈ S := S.mul_mem ((hSmem k).mpr fun y hy => hPK k hk y hy) (hSgen h1)
  rw [mul_inv_cancel_left] at h2
  exact (hSmem g).mp h2 x hx

/-- The orbit of a smooth vector along a smooth path through the identity is differentiable at
`0`, with derivative the Lie derivative in the direction of the velocity of the path. -/
theorem hasDerivAt_orbit_path {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace A H] [LieGroup 𝓘(ℝ, A) ∞ H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : H →* (E →L[ℂ] E)) {v : E} (hv : Langlands.Archimedean.IsSmoothVector 𝓘(ℝ, A) π v)
    (c : ℝ → H) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, A) ∞ c) (hc0 : c 0 = 1) :
    HasDerivAt (fun t => π (c t) v)
      (Langlands.Archimedean.lieDerivative 𝓘(ℝ, A) π (leftPathVelocity c 0) v) 0 := by
  let f := Langlands.Archimedean.orbitMap π v
  have hf : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, E) f (c 0) := by
    rw [hc0]
    exact hv.mdifferentiable (by simp) 1
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, A) c 0 := hc.mdifferentiable (by simp) 0
  have hd : DifferentiableAt ℝ (f ∘ c) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp 0 hcd)
  have hpath : (fun s : ℝ => (c 0)⁻¹ * c s) = c := by
    funext s
    rw [hc0, inv_one, one_mul]
  have hv0 : leftPathVelocity c 0 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, A) c 0 (1 : ℝ) := by
    unfold leftPathVelocity
    rw [hpath]
    exact rfl
  convert hd.hasDerivAt using 1
  · rfl
  rw [← fderiv_apply_one_eq_deriv,
    show fderiv ℝ (f ∘ c) 0 1 = mvfderiv 𝓘(ℝ, ℝ) (f ∘ c) 0 1 from
      (DFunLike.congr_fun (mvfderiv_eq_fderiv (f := f ∘ c) (x := 0)) 1).symm,
    mvfderiv_comp 0 hf hcd]
  change mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) f 1 (leftPathVelocity c 0) =
    (mvfderiv 𝓘(ℝ, A) f (c 0) : A →L[ℝ] E) ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, A) c 0 : ℝ →L[ℝ] A) 1)
  rw [hv0]
  have hmv : mvfderiv 𝓘(ℝ, A) f (c 0) = mvfderiv 𝓘(ℝ, A) f 1 := by rw [hc0]
  rw [hmv]
  rfl

end Generic

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

section Closure

variable (hD : D.IsDivision) (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
  (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
    D.infiniteRealMaximalCompact C)

set_option quotPrecheck false

local notation "GG" => D.rationalGroupScheme
local notation "μ₀" => canonicalMeasure ℚ D.rationalGroupScheme
local notation "Forms₁" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1
local notation "Kinf" =>
  K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "hcalc₀" => adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth
local notation "Φ₁" => D.cuspidalL2Map C hD hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
  hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le
local notation "C₁" => (canonicalCuspidalFormL2Image ℚ D.rationalGroupScheme
  centralSplitTorusCharacter
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom) rho hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) hPD hG hrho
  hK₀.isMaximalCompact_comap_ofInfinite hN).toSubmodule
local notation "R₀" => canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme) hG


local notation "Fn₀" => canonicalL2FiniteSubmodule (F := ℚ) (G := D.rationalGroupScheme) hG K₀
local notation "S₀" => canonicalFullAEL2CuspidalSubmodule ℚ D.rationalGroupScheme
  centralSplitTorusCharacter hPD hG
local notation "κ₁" => D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
local notation "πA" => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_ad C)
local notation "σA" => D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) 1
local notation "ρL" => ((canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter
  hG).comp (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom).comp
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom).subtype
local notation "π∞" => (canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme)
  hG).comp (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "ρK" => Langlands.Archimedean.normCompactRepresentation
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)
  ((canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme) hG).comp
    (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)


/-! ### Recovery of the `K_∞`-finite vectors of the closure -/

/-- The image `Φ(W)` of a `K_∞`-stable subspace `W` of forms, as a subrepresentation of the
restriction of right translation to `K_∞`. -/
def cuspidalMapSubrepresentation (W : Submodule ℂ Forms₁)
    (hWK : ∀ (k : Kinf), ∀ φ ∈ W, κ₁ k φ ∈ W) : Subrepresentation ρK where
  toSubmodule := W.map Φ₁
  apply_mem_toSubmodule k v hv := by
    obtain ⟨φ, hφ, rfl⟩ := hv
    exact ⟨κ₁ k φ, hWK k φ hφ,
      D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k φ⟩

omit [IsScalarTower E K A] in
/-- Right translation by the infinite adelic points is a continuous representation. -/
theorem isContinuousRepresentation_infinite :
    Langlands.Archimedean.IsContinuousRepresentation π∞ :=
  continuous_action_of_isometric_orbits π∞
    (fun a x => norm_canonicalL2RightAction hG (AdelicGroupPoints.ofInfinite ℚ GG a) x)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).comp
      (AdelicGroupPoints.ofInfinite ℚ GG).continuous)

/-- `Φ(W)` is `K_∞`-admissible when `W` is. -/
theorem isAdmissibleGKModule_cuspidalMapSubrepresentation (W : Submodule ℂ Forms₁)
    (hWK : ∀ (k : Kinf), ∀ φ ∈ W, κ₁ k φ ∈ W)
    (hWadm : Automorphic.PlaceComponent.IsAdmissible (V := Forms₁) κ₁ W) :
    Langlands.Archimedean.IsAdmissibleGKModule
      (D.cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W
        hWK).toRepresentation := by
  have key := isAdmissibleGKModule_of_injective_map (K := Kinf) (V := Forms₁)
    (V' := Lp ℂ 2 μ₀) (κ := κ₁) (ρ := ρK) Φ₁
    (D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf)
    (D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf) W
    (D.cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W hWK) (by rfl)
  exact key hWadm

/-- **Closure recovery.** Let `W` be a `K_∞`-stable, `K_∞`-admissible subspace of forms. Every
`K_∞`-finite vector of the closure of `Φ(W)` in `L²([GG])` lies in `Φ(W)`. -/
theorem mem_map_of_mem_closure_of_isFiniteVector (W : Submodule ℂ Forms₁)
    (hWK : ∀ (k : Kinf), ∀ φ ∈ W, κ₁ k φ ∈ W)
    (hWadm : Automorphic.PlaceComponent.IsAdmissible (V := Forms₁) κ₁ W)
    {v : Lp ℂ 2 μ₀} (hv : v ∈ (W.map Φ₁).topologicalClosure)
    (hfin : FiniteVectors.IsFiniteVector ρK v) : v ∈ W.map Φ₁ := by
  have : CompactSpace Kinf := isCompact_iff_compactSpace.mp hK₀.isMaximalCompact_comap_ofInfinite.1
  let : MeasurableSpace Kinf := borel Kinf
  have : BorelSpace Kinf := ⟨rfl⟩
  let ν : Measure Kinf := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have hfinW : ∀ w ∈ (D.cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W
      hWK).toSubmodule, FiniteVectors.IsFiniteVector ρK w := by
    rintro _ ⟨φ, -, rfl⟩
    exact (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ).2.1
  exact Langlands.Archimedean.admissibleCompactFiniteClosure Kinf ν π∞
    (D.cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W hWK)
    (D.isContinuousRepresentation_infinite hG)
    (D.isAdmissibleGKModule_cuspidalMapSubrepresentation C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf W hWK hWadm) hfinW hv hfin

/-! ### Invariance of the closure under the real points -/

/-- `Φ(W)` is stable under the Lie derivatives of right translation by the real points when
`W` is stable under the Lie algebra action. -/
theorem lieDerivative_mem_map_cuspidalL2Map (W : Submodule ℂ Forms₁)
    (hWX : ∀ (x : D.complexLieAlgebra), ∀ φ ∈ W, πA x φ ∈ W) :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := smoothChartedSpace ℚ GG hsmooth
    ∀ (X : smoothModel ℚ d), ∀ m ∈ W.map Φ₁,
      Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d) π∞ X m ∈ W.map Φ₁ := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
    LieGroup.of_le (n := ∞) (by simp)
  rintro X _ ⟨φ, hφ, rfl⟩
  rw [D.lieDerivative_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf X
    ((D.complexAdelicLieEquiv C hsmooth).symm ((1 : ℂ) ⊗ₜ[ℝ] X))
    (LieEquiv.apply_symm_apply _ _) φ]
  exact ⟨_, hWX _ φ hφ, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Invariance of the closure.** Let `V` be an irreducible closed invariant subspace of
`L²([GG])` and let `W ⊆ Φ⁻¹(V)` be a `K_∞`-stable, Lie-stable, `K_∞`-admissible subspace of
forms. Then the closure of `Φ(W)` is invariant under right translation by `GG(ℝ)`. -/
theorem cuspidalL2Map_closure_invariant (V : Submodule ℂ (Lp ℂ 2 μ₀))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) V)
    (W : Submodule ℂ Forms₁) (hWV : W ≤ V.comap Φ₁)
    (hWK : ∀ (k : Kinf), ∀ φ ∈ W, κ₁ k φ ∈ W)
    (hWX : ∀ (x : D.complexLieAlgebra), ∀ φ ∈ W, πA x φ ∈ W)
    (hWadm : Automorphic.PlaceComponent.IsAdmissible (V := Forms₁) κ₁ W)
    (g : InfiniteAdelicGroupPoints ℚ GG) {w : Lp ℂ 2 μ₀}
    (hw : w ∈ (W.map Φ₁).topologicalClosure) :
    π∞ g w ∈ (W.map Φ₁).topologicalClosure := by
  classical
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  let E := Lp ℂ 2 μ₀
  let R := R₀
  let I := 𝓘(ℝ, smoothModel ℚ d)
  let M : Submodule ℂ E := W.map Φ₁
  let Wc : Submodule ℂ E := M.topologicalClosure
  have _ : CompleteSpace Wc := M.isClosed_topologicalClosure.completeSpace_coe
  let P : E →L[ℂ] E := Wc.starProjection
  have hMV : M ≤ V := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact hWV hφ
  have hWcV : Wc ≤ V := M.topologicalClosure_minimal hMV hV.1
  have hPW (x : E) : P x ∈ Wc := Wc.starProjection_apply_mem x
  have hPfix {u : E} (hu : u ∈ Wc) : P u = u := (Wc.starProjection_eq_self_iff).mpr hu
  have hRinv (a : AdelicGroupPoints ℚ GG) (y : E) : R a (R a⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, one_apply_eq_self]
  have hRunit (a : AdelicGroupPoints ℚ GG) (x y : E) : ⟪R a x, R a y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_canonicalL2RightAction hG a x y
  have hRadj (a : AdelicGroupPoints ℚ GG) (x y : E) : ⟪R a x, y⟫_ℂ = ⟪x, R a⁻¹ y⟫_ℂ := by
    conv_lhs => rw [← hRinv a y]
    exact hRunit a x (R a⁻¹ y)
  have hWstable (a : AdelicGroupPoints ℚ GG) (ha : ∀ x ∈ M, R a x ∈ M) :
      ∀ u ∈ Wc, R a u ∈ Wc := by
    intro u hu
    have hu' : u ∈ closure (M : Set E) := by
      rwa [← Submodule.topologicalClosure_coe]
    have := map_mem_closure (R a).continuous hu' (fun x hx => ha x hx)
    rwa [← Submodule.topologicalClosure_coe] at this
  have hMK (k : Kinf) : ∀ x ∈ M, R (AdelicGroupPoints.ofInfinite ℚ GG k.val) x ∈ M := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨κ₁ k φ, hWK k φ hφ,
      D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k φ⟩
  have hPK (k : Kinf) (x : E) : P (R (AdelicGroupPoints.ofInfinite ℚ GG k.val) x) =
      R (AdelicGroupPoints.ofInfinite ℚ GG k.val) (P x) := by
    refine starProjection_apply_comm_of_adjoint_invariant Wc _ _ (hRadj _)
      (hWstable _ (hMK k)) (hWstable _ ?_) x
    have := hMK k⁻¹
    simpa only [Subgroup.coe_inv, map_inv] using this
  -- `K_∞`-finite vectors of `V` are projected into `M`.
  have hPfin (y : E) (hy : FiniteVectors.IsFiniteVector ρK y) : P y ∈ M :=
    D.mem_map_of_mem_closure_of_isFiniteVector C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W hWK
      hWadm (hPW y) (isFiniteVector_apply_of_commute (P : E →ₗ[ℂ] E)
        (fun k v => hPK k v) hy)
  have hsm (x : E) (hxV : x ∈ V) (hxF : IsCanonicalL2FiniteVector hG K₀ x) :
      x ∈ Langlands.Archimedean.smoothVectors I π∞ :=
    adelicL2FiniteVectorSmoothness ℚ GG hG d hsmooth K₀ hK₀ V hV x hxV hxF
  have hMfin (m : E) (hm : m ∈ M) : m ∈ V ∧ IsCanonicalL2FiniteVector hG K₀ m := by
    obtain ⟨φ, hφ, rfl⟩ := hm
    exact ⟨hWV hφ, (mem_canonicalL2FiniteSubmodule hG K₀ _).mp
      (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ).2⟩
  have hMX (X : smoothModel ℚ d) (m : E) (hm : m ∈ M) :
      Langlands.Archimedean.lieDerivative I π∞ X m ∈ M :=
    D.lieDerivative_mem_map_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf W hWX X m hm
  have hπunit (a : InfiniteAdelicGroupPoints ℚ GG) (u v : E) :
      ⟪π∞ a u, π∞ a v⟫_ℂ = ⟪u, v⟫_ℂ := hRunit (AdelicGroupPoints.ofInfinite ℚ GG a) u v
  have hLie : ∀ (X : smoothModel ℚ d) (x : E), x ∈ V → IsCanonicalL2FiniteVector hG K₀ x →
      ∀ (y : E), y ∈ V → IsCanonicalL2FiniteVector hG K₀ y →
        ⟪P (Langlands.Archimedean.lieDerivative I π∞ X x), y⟫_ℂ +
          ⟪P x, Langlands.Archimedean.lieDerivative I π∞ X y⟫_ℂ = 0 := by
    intro X x hxV hxF y hyV hyF
    exact inner_starProjection_lie_add_eq_zero Wc M M.le_topologicalClosure
      (Langlands.Archimedean.lieDerivative I π∞ X) (Langlands.Archimedean.smoothVectors I π∞)
      (fun m hm => hsm m (hMfin m hm).1 (hMfin m hm).2) (hMX X)
      (fun u hu v hv => Langlands.Archimedean.SmoothFunctionalOrbit.inner_lieDerivative_eq_neg
        π∞ hπunit ⟨u, hu⟩ ⟨v, hv⟩ X)
      (hsm x hxV hxF) (hsm y hyV hyF) (hPfin x hxF.1) (hPfin y hyF.1)
  have hcomm := commute_of_oneParameter_of_components π∞ (V : Set E)
    (fun a x hx => hV.2.2.1 (AdelicGroupPoints.ofInfinite ℚ GG a) x hx) P Kinf
    (infiniteAdelicCompactComponentCoverage.{0} ℚ GG hG _ hK₀.isMaximalCompact_comap_ofInfinite)
    (fun k hk x _ => hPK ⟨k, hk⟩ x)
    (fun c hc hmul x hx => adelicL2BoundedInfinitesimalIntertwining ℚ GG hG d hsmooth K₀ hK₀ V V
      hV hV P (fun x _ => hWcV (hPW x)) hLie c hc hmul 1 x hx) g w (hWcV hw)
  change π∞ g w ∈ Wc
  rw [← hPfix hw, ← hcomm]
  exact hPW _

/-! ### Topological irreducibility of the closure -/

/-- If `Φ φ` lies in a closed subspace `Z` invariant under the real points, so does
`Φ (X φ)` for every `X` in the complexified Lie algebra. -/
theorem cuspidalL2Map_lie_mem_of_invariant (Z : Submodule ℂ (Lp ℂ 2 μ₀))
    (hZc : IsClosed (Z : Set (Lp ℂ 2 μ₀))) (hZinv : ∀ g x, x ∈ Z → π∞ g x ∈ Z)
    (x : D.complexLieAlgebra) (φ : Forms₁) (hφ : Φ₁ φ ∈ Z) : Φ₁ (πA x φ) ∈ Z := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨y, rfl⟩ := (D.complexAdelicLieEquiv C hsmooth).symm.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul z X =>
    have h1 : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, LinearMap.smul_apply, map_smul]
    apply Z.smul_mem
    have h2 := D.lieDerivative_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf X _
      (LieEquiv.apply_symm_apply _ _) φ
    have h3 := Langlands.Archimedean.lieDerivative_mem_of_invariant (A := smoothModel ℚ d) π∞ Z hZc
      hZinv X hφ
      (D.cuspidalL2Map_mem_smoothVectors C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ)
    rw [h2] at h3
    exact h3
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add]
    exact Z.add_mem h₁ h₂

set_option maxHeartbeats 1000000 in
/-- **Topological irreducibility of the closure.** Let `W` be an irreducible `K_∞`-admissible
`(𝔤_ℂ, K_∞)`-module of forms. Every closed subspace of the closure of `Φ(W)` invariant under
the real points is `0` or the whole closure. -/
theorem cuspidalL2Map_closure_irreducible (W : Submodule ℂ Forms₁)
    (hW : Automorphic.PlaceComponent.IsIrreducible (V := Forms₁) κ₁ πA W)
    (hWadm : Automorphic.PlaceComponent.IsAdmissible (V := Forms₁) κ₁ W)
    (Z : Submodule ℂ (Lp ℂ 2 μ₀)) (hZc : IsClosed (Z : Set (Lp ℂ 2 μ₀)))
    (hZle : Z ≤ (W.map Φ₁).topologicalClosure) (hZinv : ∀ g x, x ∈ Z → π∞ g x ∈ Z) :
    Z = ⊥ ∨ Z = (W.map Φ₁).topologicalClosure := by
  let N : Submodule ℂ Forms₁ := W ⊓ Z.comap Φ₁
  have hNs : Automorphic.PlaceComponent.IsStable (V := Forms₁) κ₁ πA N := by
    refine ⟨fun k φ hφ => ⟨hW.2.1.1 k φ hφ.1, ?_⟩, fun x φ hφ => ⟨hW.2.1.2 x φ hφ.1, ?_⟩⟩
    · change Φ₁ (κ₁ k φ) ∈ Z
      rw [D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
      exact hZinv _ _ hφ.2
    · exact D.cuspidalL2Map_lie_mem_of_invariant C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf Z
        hZc hZinv x φ hφ.2
  rcases hW.2.2 N inf_le_left hNs with hN0 | hNW
  · left
    let : CompleteSpace Z := hZc.completeSpace_coe
    have hinner (g : InfiniteAdelicGroupPoints ℚ GG) (u v : Lp ℂ 2 μ₀) :
        ⟪π∞ g u, π∞ g v⟫_ℂ = ⟪u, v⟫_ℂ :=
      inner_canonicalL2RightAction hG (AdelicGroupPoints.ofInfinite ℚ GG g) u v
    have hz (φ : Forms₁) (hφ : φ ∈ W) : Z.starProjection (Φ₁ φ) = 0 := by
      have hfin : FiniteVectors.IsFiniteVector ρK (Z.starProjection (Φ₁ φ)) :=
        isFiniteVector_apply_of_commute (Z.starProjection : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₀)
          (fun k v => Langlands.Archimedean.starProjection_commutes_of_invariant π∞ Z hZc
            hZinv hinner k.val v)
          (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ).2.1
      obtain ⟨ψ, hψ, hψeq⟩ := D.mem_map_of_mem_closure_of_isFiniteVector C hD hsmooth rho hPD
        hG hrho hN hK₀ hK₀inf W hW.2.1.1 hWadm (hZle (Z.starProjection_apply_mem _)) hfin
      have hψN : ψ ∈ N := ⟨hψ, by
        change Φ₁ ψ ∈ Z
        rw [hψeq]
        exact Z.starProjection_apply_mem _⟩
      rw [hN0, Submodule.mem_bot] at hψN
      rw [← hψeq, hψN, map_zero]
    have hle : W.map Φ₁ ≤ LinearMap.ker (Z.starProjection : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₀) := by
      rintro _ ⟨φ, hφ, rfl⟩
      exact hz φ hφ
    have hcl := Submodule.topologicalClosure_minimal _ hle Z.starProjection.isClosed_ker
    refine (Submodule.eq_bot_iff Z).mpr fun z hz' => ?_
    have h1 : Z.starProjection z = 0 := hcl (hZle hz')
    rwa [Z.starProjection_eq_self_iff.mpr hz'] at h1
  · right
    refine le_antisymm hZle (Submodule.topologicalClosure_minimal _ ?_ hZc)
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← hNW] at hφ
    exact hφ.2

/-! ### Derivatives along one-parameter subgroups -/

/-- **Derivative along one-parameter subgroups.** For `X` in the real Lie algebra, the curve
`t ↦ R(exp tX) Φ(φ)` is differentiable at `0` with derivative `Φ(X φ)`. -/
theorem hasDerivAt_pointsExpPath_cuspidalL2Map (X : D.realLieAlgebra) (φ : Forms₁) :
    HasDerivAt (fun t : ℝ => π∞ (D.pointsExpPath C X t) (Φ₁ φ))
      (Φ₁ (πA ((1 : ℂ) ⊗ₜ[ℝ] X) φ)) 0 := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  have h := hasDerivAt_orbit_path (A := smoothModel ℚ d) π∞
    (D.cuspidalL2Map_mem_smoothVectors C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ)
    (D.pointsExpPath C X) (D.contMDiff_pointsExpPath C hsmooth X) (D.pointsExpPath_zero C X)
  have h2 : Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d) π∞
      (leftPathVelocity (D.pointsExpPath C X) 0) (Φ₁ φ) = Φ₁ (πA ((1 : ℂ) ⊗ₜ[ℝ] X) φ) := by
    let : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
      LieGroup.of_le (n := ∞) (by simp)
    exact D.lieDerivative_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      (D.adelicLieVector C hsmooth X) ((1 : ℂ) ⊗ₜ[ℝ] X)
      (D.complexAdelicLieEquiv_tmul C hsmooth 1 X) φ
  rw [h2] at h
  exact h

end Closure

end Langlands.Shimura.CentralSimpleUnitaryData
