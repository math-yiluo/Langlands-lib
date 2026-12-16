import Langlands.Covering.KazhdanPatterson.KPComplexPlaceAdelicSplitting
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison
import Langlands.Covering.KazhdanPatterson.KPTraceCompatibleCentre
import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.BaseChange.WeylDiscriminantEigenvalues

/-! # Complex coordinates and anti-genuine tests at a complex trace place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
open KTheory NumberField BaseChange Covering.GenuineAutomorphic TraceFormula QuotientIntegration
open NormalizedTwoCocycle.Extension (projection projection_surjective inl sectionMap
  range_inl_eq_ker_projection projection_sectionMap)
open _root_.MeasureTheory
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex) (r : ℕ)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => GeneralLinear r F
local notation "G" => GeneralLinear r ℂ
local notation "B" => baseChange K F r
local notation "X" => GeneralLinear r K
local notation "q" => kpComplexPlaceLinearEquiv hv r

/-- The matrix model of the general linear group of a complex completion. -/
def linearModel : L ≃ₜ* G where
  toEquiv := (q).toEquiv
  map_mul' := map_mul (q)
  continuous_toFun := by
    apply Units.continuous_map
    exact continuous_matrix fun i k =>
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous.comp
        (continuous_apply k |>.comp (continuous_apply i))
  continuous_invFun := by
    apply Units.continuous_map
    exact continuous_matrix fun i k =>
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous.comp
        (continuous_apply k |>.comp (continuous_apply i))

open InfinitePlace.Completion in
theorem weyl_linearModel (x : X) : kpTracePlaceWeyl x w =
    ‖weylDiscriminant (linearModel hv r (B x))‖ := by
  let φ := ringEquivComplexOfIsComplex hv
  have hφ : Isometry φ := isometry_extensionEmbedding v
  have hn (u : K) : ‖φ (algebraMap K v.Completion u)‖ = v u := by
    rw [hφ.norm_map_of_map_zero (map_zero φ),
      InfinitePlace.Completion.algebraMap_apply, ← (WithAbs.equiv v.1).apply_symm_apply u]
    exact InfinitePlace.Completion.norm_coe (v := v) _
  change Real.sqrt (v (weylDiscriminant x) ^ v.mult) =
    ‖weylDiscriminant (Matrix.GeneralLinearGroup.map φ.toRingHom (B x))‖
  rw [hv.mult_eq_two, Real.sqrt_sq (by positivity), ← map_weylDiscriminant, ← hn]
  change _ = ‖φ (weylDiscriminant (Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) x))‖
  rw [← map_weylDiscriminant]

variable {r} {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "A" => rootsOfUnity n K

/-- Untwist the cocycle at a complex place before reading its coefficient. -/
def splitEquiv : E ≃* A × L :=
  WeilHilbertSymbol.kpComplexPlaceCoverEquiv hζ hv c C.hc C.ρ C.hJ C.s C.hs
    (kpComplexPlaceKernelCharacter K n hζ v r hv (C.hc w) (C.ρ w) _ (Or.inr rfl) (C.hcoeff w))

/-- The projection of the cover in the complex matrix model. -/
def project : E →* G := (q).toMonoidHom.comp (projection S)

/-- Inverse central character on the coefficient in the split coordinates. -/
def phase : E →* ℂˣ :=
  (C.ε.val⁻¹).comp ((MonoidHom.fst A L).comp (splitEquiv hv C).toMonoidHom)

/-- Extend a function from the linear model by the inverse character. -/
def coverTest (f : G → ℂ) (g : E) : ℂ := phase hv C g * f (project hv C g)

local notation "P" => project hv C
local notation "χ" => phase hv C
local notation "e" => linearModel hv r

theorem phase_inl (a : A) : χ (inl S a) = C.ε.val⁻¹ a := by
  change C.ε.val⁻¹ ((splitEquiv hv C (inl S a)).1) = _
  rw [splitEquiv, WeilHilbertSymbol.kpComplexPlaceCoverEquiv_inl]

theorem coverTest_anti (f : G → ℂ) (a : A) (g : E) :
    coverTest hv C f (inl S a * g) = (C.ε.val⁻¹ a : ℂ) * coverTest hv C f g := by
  have h : P (inl S a) = 1 := (q).map_one
  rw [coverTest, coverTest, map_mul, map_mul, phase_inl, h, one_mul, Units.val_mul, mul_assoc]

theorem project_local : letI := C.topology w
    IsLocalHomeomorph P := by
  let := C.topology w
  exact (e).toHomeomorph.isLocalHomeomorph.comp (C.proj w)

theorem project_surjective : Function.Surjective P :=
  (q).surjective.comp (projection_surjective S)

theorem project_proper : letI := C.topology w
    IsProperMap P := by
  let := C.topology w
  let := C.group w
  have hp := project_local hv C
  apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap
    (project_surjective hv C)
  have he : (P).ker = (projection S).ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, project, MonoidHom.comp_apply]
    exact map_eq_one_iff (q).toMonoidHom (q).injective
  rw [he, ← range_inl_eq_ker_projection]
  exact Set.finite_range _

/-- The split coefficient is locally constant even with the supplied cover topology. -/
theorem locallyConstant_phase : letI := C.topology w
    IsLocallyConstant χ := by
  let := C.topology w
  let := C.group w
  let j : G →* E := (splitEquiv hv C).symm.toMonoidHom.comp
    ((MonoidHom.inr A L).comp (q).symm.toMonoidHom)
  have hj (b : G) : projection S (j b) = (q).symm b := rfl
  have hc : Continuous j := continuous_lift_of_isLocalHomeomorph (C.proj w)
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (S).ker_projection_le_center ((S).ker_projection_pow n (fun a => Subtype.ext a.property))
    (q).symm.toMonoidHom (e).symm.continuous j hj
  let π := projection S
  have hp : Continuous P := (project_local hv C).continuous
  have hker (g : E) : g * (j (P g))⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hj]
    change π g * ((q).symm (q (π g)))⁻¹ = 1
    rw [MulEquiv.symm_apply_apply, mul_inv_cancel]
  let s : E → π.ker := fun g => ⟨_, hker g⟩
  have hs : Continuous s := (continuous_id.mul (hc.comp hp).inv).subtype_mk _
  have := t2Space_of_group_local_homeomorph (project_local hv C)
  have : Finite π.ker := Set.finite_coe_iff.mpr (by
    rw [← range_inl_eq_ker_projection]
    exact Set.finite_range _)
  have he : (χ : E → ℂˣ) = (fun u : π.ker => χ u.val) ∘ s := by
    funext g
    have hχ : χ (j (P g)) = 1 := by
      change C.ε.val⁻¹ ((splitEquiv hv C ((splitEquiv hv C).symm (1, (q).symm (P g)))).1) = 1
      rw [MulEquiv.apply_symm_apply]
      exact map_one _
    change χ g = χ (g * (j (P g))⁻¹)
    rw [map_mul, map_inv, hχ, inv_one, mul_one]
  rw [he]
  exact (IsLocallyConstant.of_discrete _).comp_continuous hs

theorem continuous_coverTest {f : G → ℂ} (hf : Continuous f) : letI := C.topology w
    Continuous (coverTest hv C f) := by
  let := C.topology w
  exact ((locallyConstant_phase hv C).comp Units.val).continuous.mul
    (hf.comp (project_local hv C).continuous)

theorem compact_coverTest {f : G → ℂ} (hf : HasCompactSupport f) : letI := C.topology w
    HasCompactSupport (coverTest hv C f) := by
  let := C.topology w
  let := C.group w
  have := t2Space_of_group_local_homeomorph (project_local hv C)
  refine HasCompactSupport.of_support_subset_isCompact
    ((project_proper hv C).isCompact_preimage hf.isCompact) fun g hg => ?_
  apply subset_tsupport
  exact fun h => hg (by simp [coverTest, h])

include hv in
theorem star_eq_power (x : X) :
    kpTraceStarCoordinate C x w 1 = sectionMap S (B x) ^ n := by
  have hc : kpTraceDeterminantCorrection hζ c x w = 1 := by
    unfold kpTraceDeterminantCorrection
    simp [WeilHilbertSymbol.kpNumberFieldPlacePairing_of_isComplex hζ hv]
  rw [kpTraceStarCoordinate, hc, map_one, one_mul, one_mul]
  rfl

theorem phase_power (g : E) : χ (g ^ n) = 1 := by
  change C.ε.val⁻¹ ((splitEquiv hv C (g ^ n)).1) = 1
  rw [map_pow]
  change C.ε.val⁻¹ ((splitEquiv hv C g).1 ^ n) = 1
  have h : (splitEquiv hv C g).1 ^ n = 1 := Subtype.ext (splitEquiv hv C g).1.property
  rw [h, map_one]

/-- On the star with trivial sign the coefficient disappears. Both integrals use
the quotient by the centralizer of the original element. -/
theorem coverIntegral_eq (x : X) (ν : Measure (LeftQuotient (glCentralizer (B x))))
    (f : G → ℂ) :
    coverOrbitalIntegral S (B x) (kpTraceStarCoordinate C x w 1) ν (coverTest hv C f) =
      orbitalIntegral (B x) ν (fun y => f (e y ^ n)) := by
  rw [star_eq_power hv C]
  apply integral_congr_ae
  filter_upwards with z
  let y := Quotient.out z
  have hp (l : L) : P (sectionMap S l) = e l := rfl
  have hχ : χ ((sectionMap S y)⁻¹ * sectionMap S (B x) ^ n * sectionMap S y) = 1 := by
    rw [map_mul, map_mul, map_inv, phase_power, mul_one, inv_mul_cancel]
  rw [coverTest, hχ, Units.val_one, one_mul, map_mul, map_mul, map_inv, map_pow, hp, hp]
  conv => rhs; rw [← Quotient.out_eq z]
  change f ((e y)⁻¹ * e (B x) ^ n * e y) = f (e (y⁻¹ * B x * y) ^ n)
  rw [map_mul, map_mul, map_inv]
  exact congrArg f (by simpa only [inv_inv] using
    (_root_.conj_pow (a := (e y)⁻¹) (b := e (B x)) (i := n)).symm)

end Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
