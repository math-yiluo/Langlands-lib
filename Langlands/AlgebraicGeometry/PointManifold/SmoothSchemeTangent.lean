import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues
import Langlands.AlgebraicGeometry.FieldPointTangentLocalRegularityProof
import Langlands.AlgebraicGeometry.FieldSmoothClosedPointStalkDimensionProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Point derivations of stalks obtained by differentiating analytic families of points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u v

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology AlgebraicSpace Langlands.CommutativeAlgebra.PointDerivation
open Langlands.Scheme.SectionPoint

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
variable {X : Over (Spec (CommRingCat.of K))} {n : ℕ}

attribute [local instance] rationalSchemeTopology

variable (X) in
/-- Stalk evaluation of a local section at an identity-test point, extended by zero. -/
def localValue (U : X.left.Opens) (a : Γ(X.left, U)) (p : RationalPoint K X) : K := by
  classical
  exact if hp : p.left (IsLocalRing.closedPoint K) ∈ U then
    Picard.pointEval X p (X.left.presheaf.germ U _ hp a) else 0

omit [CompleteSpace K] in
theorem localValue_of_mem {U : X.left.Opens} (a : Γ(X.left, U)) {p : RationalPoint K X}
    (hp : p.left (IsLocalRing.closedPoint K) ∈ U) :
    localValue X U a p = Picard.pointEval X p (X.left.presheaf.germ U _ hp a) := by
  unfold localValue
  exact dite_eq_left hp

omit [CompleteSpace K] in
theorem localValue_of_notMem {U : X.left.Opens} (a : Γ(X.left, U)) {p : RationalPoint K X}
    (hp : p.left (IsLocalRing.closedPoint K) ∉ U) : localValue X U a p = 0 := by
  unfold localValue
  exact dite_eq_right hp

omit [CompleteSpace K] in
theorem localValue_add (U : X.left.Opens) (a b : Γ(X.left, U)) (p : RationalPoint K X) :
    localValue X U (a + b) p = localValue X U a p + localValue X U b p := by
  by_cases hp : p.left (IsLocalRing.closedPoint K) ∈ U
  · rw [localValue_of_mem _ hp, localValue_of_mem _ hp, localValue_of_mem _ hp, map_add, map_add]
  · rw [localValue_of_notMem _ hp, localValue_of_notMem _ hp, localValue_of_notMem _ hp,
      add_zero]

omit [CompleteSpace K] in
theorem localValue_mul (U : X.left.Opens) (a b : Γ(X.left, U)) (p : RationalPoint K X) :
    localValue X U (a * b) p = localValue X U a p * localValue X U b p := by
  by_cases hp : p.left (IsLocalRing.closedPoint K) ∈ U
  · rw [localValue_of_mem _ hp, localValue_of_mem _ hp, localValue_of_mem _ hp, map_mul, map_mul]
  · rw [localValue_of_notMem _ hp, localValue_of_notMem _ hp, localValue_of_notMem _ hp,
      mul_zero]

omit [CompleteSpace K] in
/-- Base sections have constant stalk values. -/
theorem localValue_base (c : Γ(Spec (CommRingCat.of K), ⊤)) (p : RationalPoint K X) :
    localValue X (X.hom ⁻¹ᵁ ⊤) (X.hom.app ⊤ c) p = (Scheme.ΓSpecIso (CommRingCat.of K)).hom c := by
  have hp : p.left (IsLocalRing.closedPoint K) ∈ X.hom ⁻¹ᵁ ⊤ :=
    X.hom.mem_preimage.2 (TopologicalSpace.Opens.mem_top _)
  rw [localValue_of_mem _ hp]
  exact Picard.pointEval_baseMap X p c

omit [CompleteSpace K] in
/-- Stalk values are natural under postcomposition by morphisms of schemes. -/
theorem localValue_comp {Y : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y) (V : Y.left.Opens)
    (b : Γ(Y.left, V)) (p : RationalPoint K X) :
    localValue Y V b (p ≫ f) = localValue X (f.left ⁻¹ᵁ V) (f.left.app V b) p := by
  by_cases hp : p.left (IsLocalRing.closedPoint K) ∈ f.left ⁻¹ᵁ V
  · have hp' : (p ≫ f).left (IsLocalRing.closedPoint K) ∈ V := hp
    rw [localValue_of_mem _ hp, localValue_of_mem _ hp', pointEval_germ_eq_appLE,
      pointEval_germ_eq_appLE]
    congr 1
  · have hp' : (p ≫ f).left (IsLocalRing.closedPoint K) ∉ V := hp
    rw [localValue_of_notMem _ hp, localValue_of_notMem _ hp']

/-- Stalk values on an affine open subscheme are regular evaluations of the restriction. -/
theorem localValue_openOver (V U : X.left.Opens) (hVU : V ≤ U) [IsAffine (openOver K X V).left]
    (a : Γ(X.left, U)) (r : RationalPoint K (openOver K X V)) :
    localValue X U a (r ≫ openOverι K X V) =
      Analytic.regularEvaluation (rationalPointEquiv K _ r)
        (V.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans (V.ι.preimage_mono hVU)) a) := by
  have hr : (r ≫ openOverι K X V).left (IsLocalRing.closedPoint K) ∈ U :=
    hVU (mem_of_openOverι V r)
  rw [localValue_of_mem _ hr]
  exact pointEval_germ_openOver V U hVU r a hr

section Curve

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]

/-- Derivative at the origin, along a family of points, of the stalk value of a section. -/
def curveDeriv (γ : E → RationalPoint K X) (U : X.left.Opens) (a : Γ(X.left, U)) : E →L[K] K :=
  fderiv K (fun y => localValue X U a (γ y)) 0

variable (hX : SmoothOfRelativeDimension n X.hom) {γ : E → RationalPoint K X}

include hX in
theorem differentiableAt_localValue
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {U : X.left.Opens} (a : Γ(X.left, U)) (hU : (γ 0).left (IsLocalRing.closedPoint K) ∈ U) :
    DifferentiableAt K (fun y => localValue X U a (γ y)) 0 := by
  letI := smoothSchemePointCharts hX
  have h := (contMDiffAt_of_pointEval hX U a (localValue X U a)
    (fun p hp => localValue_of_mem a hp) (γ 0) hU).comp (0 : E) hγ
  exact mdifferentiableAt_iff_differentiableAt.mp (h.mdifferentiableAt (by simp))

include hX in
theorem curveDeriv_eq_of_germ_eq
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {U U' : X.left.Opens} (a : Γ(X.left, U)) (a' : Γ(X.left, U'))
    (h₀ : (γ 0).left (IsLocalRing.closedPoint K) ∈ U)
    (h₀' : (γ 0).left (IsLocalRing.closedPoint K) ∈ U')
    (h : X.left.presheaf.germ U _ h₀ a = X.left.presheaf.germ U' _ h₀' a') :
    curveDeriv γ U a = curveDeriv γ U' a' := by
  letI := smoothSchemePointCharts hX
  have hev := eventually_eq_of_germ_eq hX a a' (localValue X U a) (localValue X U' a')
    (fun p hp => localValue_of_mem a hp) (fun p hp => localValue_of_mem a' hp) (γ 0) h₀ h₀' h
  have hev' : (fun y => localValue X U a (γ y)) =ᶠ[𝓝 (0 : E)]
      (fun y => localValue X U' a' (γ y)) := hev.comp_tendsto hγ.continuousAt
  exact hev'.fderiv_eq

include hX in
theorem curveDeriv_add
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {U : X.left.Opens} (hU : (γ 0).left (IsLocalRing.closedPoint K) ∈ U) (a b : Γ(X.left, U)) :
    curveDeriv γ U (a + b) = curveDeriv γ U a + curveDeriv γ U b := by
  have h : (fun y => localValue X U (a + b) (γ y)) =
      fun y => localValue X U a (γ y) + localValue X U b (γ y) :=
    funext fun y => localValue_add U a b (γ y)
  unfold curveDeriv
  rw [h]
  exact fderiv_fun_add (differentiableAt_localValue hX hγ a hU)
    (differentiableAt_localValue hX hγ b hU)

include hX in
theorem curveDeriv_mul
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {U : X.left.Opens} (hU : (γ 0).left (IsLocalRing.closedPoint K) ∈ U) (a b : Γ(X.left, U)) :
    curveDeriv γ U (a * b) =
      localValue X U a (γ 0) • curveDeriv γ U b + localValue X U b (γ 0) • curveDeriv γ U a := by
  have h : (fun y => localValue X U (a * b) (γ y)) =
      fun y => localValue X U a (γ y) * localValue X U b (γ y) :=
    funext fun y => localValue_mul U a b (γ y)
  unfold curveDeriv
  rw [h]
  exact fderiv_fun_mul (differentiableAt_localValue hX hγ a hU)
    (differentiableAt_localValue hX hγ b hU)

variable (γ) in
/-- Differentiation along `γ` of a chosen representative of a germ at `e`. -/
def stalkCurveDeriv (e : RationalPoint K X) (v : E)
    (s : X.left.presheaf.stalk (e.left (IsLocalRing.closedPoint K))) : K :=
  curveDeriv γ (X.left.presheaf.exists_germ_eq s).choose
    (X.left.presheaf.exists_germ_eq s).choose_spec.choose_spec.choose v

include hX in
theorem stalkCurveDeriv_germ
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) (v : E) {U : X.left.Opens}
    (hU : e.left (IsLocalRing.closedPoint K) ∈ U) (a : Γ(X.left, U)) :
    stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU a) = curveDeriv γ U a v := by
  subst he
  have h := (X.left.presheaf.exists_germ_eq
    (X.left.presheaf.germ U _ hU a)).choose_spec.choose_spec.choose_spec
  exact congrArg (fun L : E →L[K] K => L v) (curveDeriv_eq_of_germ_eq hX hγ _ _ _ _ h)

include hX in
theorem stalkCurveDeriv_germ_add
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) (v : E) {U : X.left.Opens}
    (hU : e.left (IsLocalRing.closedPoint K) ∈ U) (a b : Γ(X.left, U)) :
    stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU (a + b)) =
      stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU a) +
        stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU b) := by
  subst he
  rw [stalkCurveDeriv_germ hX hγ rfl, stalkCurveDeriv_germ hX hγ rfl,
    stalkCurveDeriv_germ hX hγ rfl, curveDeriv_add hX hγ hU]
  rfl

include hX in
theorem stalkCurveDeriv_germ_mul
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) (v : E) {U : X.left.Opens}
    (hU : e.left (IsLocalRing.closedPoint K) ∈ U) (a b : Γ(X.left, U)) :
    stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU (a * b)) =
      Picard.pointEval X e (X.left.presheaf.germ U _ hU a) *
          stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU b) +
        Picard.pointEval X e (X.left.presheaf.germ U _ hU b) *
          stalkCurveDeriv γ e v (X.left.presheaf.germ U _ hU a) := by
  subst he
  rw [stalkCurveDeriv_germ hX hγ rfl, stalkCurveDeriv_germ hX hγ rfl,
    stalkCurveDeriv_germ hX hγ rfl, curveDeriv_mul hX hγ hU, localValue_of_mem a hU,
    localValue_of_mem b hU]
  rfl

include hX in
/-- The point derivation of the stalk at `e` obtained by differentiating along `γ`. -/
def curveDerivation
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) (v : E) :
    derivations (baseMap X.hom e.left (Picard.basePoint (k := K))) (Picard.pointEval X e) :=
  ⟨AddMonoidHom.mk' (stalkCurveDeriv γ e v) fun t₁ t₂ => by
      obtain ⟨U, hx, a, b, rfl, rfl⟩ := exists_common_germ t₁ t₂
      rw [← map_add]
      exact stalkCurveDeriv_germ_add hX hγ he v hx a b,
    fun t₁ t₂ => by
      obtain ⟨U, hx, a, b, rfl, rfl⟩ := exists_common_germ t₁ t₂
      simp only [AddMonoidHom.mk'_apply]
      rw [← map_mul]
      exact stalkCurveDeriv_germ_mul hX hγ he v hx a b,
    fun c => by
      simp only [AddMonoidHom.mk'_apply]
      change stalkCurveDeriv γ e v (X.left.presheaf.germ (X.hom ⁻¹ᵁ ⊤) _
        (X.hom.mem_preimage.2 (TopologicalSpace.Opens.mem_top _)) (X.hom.app ⊤ c)) = 0
      rw [stalkCurveDeriv_germ hX hγ he]
      have h : (fun y => localValue X (X.hom ⁻¹ᵁ ⊤) (X.hom.app ⊤ c) (γ y)) =
          fun _ => (Scheme.ΓSpecIso (CommRingCat.of K)).hom c :=
        funext fun y => localValue_base c (γ y)
      unfold curveDeriv
      rw [h, fderiv_const_apply]
      rfl⟩

include hX in
/-- Differentiation along `γ` is linear in the direction. -/
def curveDerivationMap
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) :
    E →ₗ[K] derivations (baseMap X.hom e.left (Picard.basePoint (k := K)))
      (Picard.pointEval X e) where
  toFun := curveDerivation hX hγ he
  map_add' v w := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro s
    change stalkCurveDeriv γ e (v + w) s = stalkCurveDeriv γ e v s + stalkCurveDeriv γ e w s
    unfold stalkCurveDeriv
    exact map_add _ _ _
  map_smul' c v := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro s
    change stalkCurveDeriv γ e (c • v) s = c • stalkCurveDeriv γ e v s
    unfold stalkCurveDeriv
    exact map_smul _ _ _

theorem curveDerivationMap_germ
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) (v : E) {U : X.left.Opens}
    (hU : e.left (IsLocalRing.closedPoint K) ∈ U) (a : Γ(X.left, U)) :
    ((curveDerivationMap hX hγ he v : derivations _ _) : _ →+ K)
        (X.left.presheaf.germ U _ hU a) = fderiv K (fun y => localValue X U a (γ y)) 0 v :=
  stalkCurveDeriv_germ hX hγ he v hU a

omit [CompleteSpace K] in
/-- The chart formula for the manifold derivative of a map out of a normed space. -/
theorem hasMFDerivAt_iff_chart {F M : Type*} [NormedAddCommGroup F] [NormedSpace K F]
    [TopologicalSpace M] [ChartedSpace F M] {f : E → M} {x : E} {L : E →L[K] F} :
    HasMFDerivAt 𝓘(K, E) 𝓘(K, F) f x L ↔
      ContinuousAt f x ∧ HasFDerivAt (chartAt F (f x) ∘ f) L x := by
  change (ContinuousAt f x ∧
    HasFDerivWithinAt (chartAt F (f x) ∘ f) L (range (id : E → E)) x) ↔ _
  rw [range_id, hasFDerivWithinAt_univ]

include hX in
/-- A family with injective differential at the origin gives injective point derivations. -/
theorem curveDerivationMap_injective
    (hγ : letI := smoothSchemePointCharts hX; ContMDiffAt 𝓘(K, E) 𝓘(K, Fin n → K) ω γ 0)
    {e : RationalPoint K X} (he : γ 0 = e) {L : E →L[K] (Fin n → K)}
    (hL : letI := smoothSchemePointCharts hX; HasMFDerivAt 𝓘(K, E) 𝓘(K, Fin n → K) γ 0 L)
    (hLi : Function.Injective L) :
    Function.Injective (curveDerivationMap hX hγ he) := by
  letI := smoothSchemePointCharts hX
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : ∀ (U : X.left.Opens) (hU : e.left (IsLocalRing.closedPoint K) ∈ U)
      (a : Γ(X.left, U)), fderiv K (fun y => localValue X U a (γ y)) 0 v = 0 := by
    intro U hU a
    have h := congrArg (fun δ : derivations (baseMap X.hom e.left (Picard.basePoint (k := K)))
      (Picard.pointEval X e) => (δ : _ →+ K) (X.left.presheaf.germ U _ hU a)) hv
    rw [curveDerivationMap_germ hX hγ he v hU a] at h
    exact h
  subst he
  obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (γ 0).left (IsLocalRing.closedPoint K) ∈ (⊤ : X.left.Opens) from trivial)
  haveI : IsAffine (openOver K X V).left := hV
  obtain ⟨q₀, hq₀⟩ := exists_rationalPoint_lift V (γ 0) hpV
  let hXV := smoothOfRelativeDimension_openOver hX V
  letI := smoothSchemePointCharts hXV
  letI := Analytic.smoothAffineChartedSpace K (openOver K X V) n hXV
  let A := Analytic.smoothAffineRegularAtlas K (openOver K X V) n hXV
  let δ := smoothAffineRationalPointDiffeomorph hXV
  have l := isLocalDiffeomorph_openOverι hX V q₀
  let σ := l.localInverse
  let β : E → RingPoint K (openOver K X V) K := fun y => δ (σ (γ y))
  have hγc : ContinuousAt γ 0 := hγ.continuousAt
  have hσγ : ∀ᶠ y in 𝓝 (0 : E), σ (γ y) ≫ openOverι K X V = γ y := by
    have h := l.localInverse_eventuallyEq_right
    have hγc' : Tendsto γ (𝓝 0) (𝓝 (q₀ ≫ openOverι K X V)) := by
      rw [hq₀]
      exact hγc
    exact h.comp_tendsto hγc'
  -- Differentials.
  have hσd : HasMFDerivAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) σ (γ 0)
      (mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) σ (γ 0)) := by
    have h := (l.mdifferentiableAt_localInverse (by simp)).hasMFDerivAt
    rw [← hq₀]
    exact h
  have hσi : Function.Injective (mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) σ (γ 0)) := by
    have h := (l.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp)).injective
    rw [← hq₀]
    exact h
  have hδd : HasMFDerivAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) δ (σ (γ 0))
      (mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) δ (σ (γ 0))) :=
    ((δ.contMDiff (σ (γ 0))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hδi : Function.Injective (mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) δ (σ (γ 0))) :=
    (δ.mfderivToContinuousLinearEquiv (by simp) (σ (γ 0))).injective
  let M := (mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) δ (σ (γ 0))).comp
    ((mfderiv 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) σ (γ 0)).comp L)
  have hβ : HasMFDerivAt 𝓘(K, E) 𝓘(K, Fin n → K) β 0 M :=
    hδd.comp (0 : E) (hσd.comp (0 : E) hL)
  have hMi : Function.Injective M := hδi.comp (hσi.comp hLi)
  obtain ⟨hβc, hβf⟩ := hasMFDerivAt_iff_chart.mp hβ
  -- Regular evaluations along `β` have zero derivative in direction `v`.
  have hreg : ∀ b : AffineCoordinateRing K (openOver K X V), ∃ D : E →L[K] K,
      HasFDerivAt (fun y => Analytic.regularEvaluation (β y) b) D 0 ∧ D v = 0 := by
    intro b
    let ψ := asIso (V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge)
    let a : Γ(X.left, V) := ψ.inv b
    have hab : V.ι.appLE V ⊤ ((Scheme.Opens.ι_preimage_self V).ge.trans
        (V.ι.preimage_mono le_rfl)) a = b := ψ.inv_hom_id_apply b
    have hd := (differentiableAt_localValue hX hγ a hpV).hasFDerivAt
    refine ⟨fderiv K (fun y => localValue X V a (γ y)) 0, hd.congr_of_eventuallyEq ?_, h0 V hpV a⟩
    filter_upwards [hσγ] with y hy
    change Analytic.regularEvaluation (δ (σ (γ y))) b = localValue X V a (γ y)
    rw [smoothAffineRationalPointDiffeomorph_apply]
    conv_rhs => rw [← hy]
    rw [localValue_openOver V V le_rfl a, hab]
  -- The coordinates of the chart at `β 0` have zero derivative in direction `v`.
  let c := A.chartAt (β 0)
  have hsrc : ∀ᶠ y in 𝓝 (0 : E), β y ∈ c.homeomorph.source :=
    hβc.preimage_mem_nhds (c.homeomorph.open_source.mem_nhds (A.mem_source (β 0)))
  have hMv : M v = 0 := by
    funext i
    obtain ⟨Dn, hDn, hDnv⟩ := hreg (c.numerator i)
    obtain ⟨Dd, hDd, hDdv⟩ := hreg (c.denominator i)
    have hci : HasFDerivAt (fun y => c.homeomorph (β y) i)
        ((ContinuousLinearMap.proj i).comp M) 0 := hasFDerivAt_pi'.mp hβf i
    have hprod := hci.mul hDd
    have hEq : (fun y => c.homeomorph (β y) i * Analytic.regularEvaluation (β y) (c.denominator i))
        =ᶠ[𝓝 (0 : E)] fun y => Analytic.regularEvaluation (β y) (c.numerator i) := by
      filter_upwards [hsrc] with y hy
      rw [c.apply_eq _ hy i, div_mul_cancel₀ _ (c.denominator_ne_zero _ hy i)]
    have huniq := (hprod.congr_of_eventuallyEq hEq.symm).unique hDn
    have hval := congrArg (fun D : E →L[K] K => D v) huniq
    simp only [add_apply, smul_apply, smul_eq_mul,
      hDdv, hDnv, mul_zero, zero_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] at hval
    rcases mul_eq_zero.mp hval with h | h
    · exact absurd h (c.denominator_ne_zero _ (A.mem_source (β 0)) i)
    · exact h
  exact hMi (hMv.trans M.map_zero.symm)

omit [CompleteSpace K] in
/-- Over a field, the point derivations at a closed rational point of a scheme smooth of
relative dimension `n` form an `n`-dimensional space. -/
theorem finrank_derivations (hX : SmoothOfRelativeDimension n X.hom) (e : RationalPoint K X)
    (hclosed : IsClosed ({e.left (IsLocalRing.closedPoint K)} : Set X.left)) :
    Module.finrank K (derivations (baseMap X.hom e.left (Picard.basePoint (k := K)))
      (Picard.pointEval X e)) = n := by
  have : SmoothOfRelativeDimension n X.hom := hX
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  rw [← (Picard.tangentDerivationsLinearEquiv X e).finrank_eq]
  obtain ⟨-, hcot, -⟩ := Langlands.Scheme.fieldPointTangentLocalRegularity K X e inferInstance
  have hreg := Smooth.isRegularLocalRing_stalkFLT (f := X.hom) (e.left (IsLocalRing.closedPoint K))
  have hdim := Langlands.AlgebraicGeometry.fieldSmoothClosedPointStalkDimension K X.left X.hom n hX
    _ hclosed
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp hreg
  rw [hdim] at h
  have h' : (Module.finrank K (Langlands.Scheme.tangentSpaceAtPoint X e) : WithBot ℕ∞) = n := by
    rw [hcot]
    exact h
  exact_mod_cast h'

omit [CompleteSpace K] in
/-- The point derivations at a rational point of a smooth scheme are finite dimensional. -/
theorem finiteDimensional_derivations (hX : SmoothOfRelativeDimension n X.hom)
    (e : RationalPoint K X) :
    FiniteDimensional K (derivations (baseMap X.hom e.left (Picard.basePoint (k := K)))
      (Picard.pointEval X e)) := by
  have : SmoothOfRelativeDimension n X.hom := hX
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  obtain ⟨hfin, -, -⟩ := Langlands.Scheme.fieldPointTangentLocalRegularity K X e inferInstance
  exact LinearEquiv.finiteDimensional (Picard.tangentDerivationsLinearEquiv X e)

end Curve

end Langlands.AlgebraicGeometry.PointManifold
