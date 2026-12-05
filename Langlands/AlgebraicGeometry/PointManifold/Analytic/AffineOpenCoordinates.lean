import Langlands.AlgebraicGeometry.PointManifold.Analytic.PointIdentityTheorem
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.AlgebraicGeometry.PointTopology.AffineProofs

/-! # Regular coordinates on an affine open of a smooth complex scheme -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Langlands.CommutativeAlgebra.PointDerivation

attribute [local instance] rationalSchemeTopology

variable {T : Over (Spec (CommRingCat.of ℂ))} (W : T.left.Opens)

/-- Sections over an open set are the coordinate ring of the open subscheme. -/
def sectionsCoordEquiv : Γ(T.left, W) ≃+* AffineCoordinateRing ℂ (openOver ℂ T W) :=
  (asIso (W.ι.appLE W ⊤ W.ι_preimage_self.ge)).commRingCatIsoToRingEquiv

/-- The value at a complex point of `T` of the section over `W` with a given image in the
coordinate ring of the open subscheme `W`, extended by zero outside `W`. -/
def coordValue (x : AffineCoordinateRing ℂ (openOver ℂ T W)) (p : RationalPoint ℂ T) : ℂ :=
  localValue T W ((sectionsCoordEquiv W).symm x) p

theorem coordValue_comp [IsAffine (openOver ℂ T W).left]
    (x : AffineCoordinateRing ℂ (openOver ℂ T W)) (r : RationalPoint ℂ (openOver ℂ T W)) :
    coordValue W x (r ≫ openOverι ℂ T W) =
      Analytic.regularEvaluation (rationalPointEquiv ℂ _ r) x := by
  rw [coordValue, localValue_openOver W W le_rfl]
  congr 1
  exact (sectionsCoordEquiv W).apply_symm_apply x

/-- Coordinate values of polynomial expressions in coordinate functions. -/
theorem coordValue_aeval [IsAffine (openOver ℂ T W).left] {m : ℕ}
    (a : Fin m → AffineCoordinateRing ℂ (openOver ℂ T W)) (F : MvPolynomial (Fin m) ℂ)
    {p : RationalPoint ℂ T} (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ W) :
    coordValue W (MvPolynomial.aeval a F) p =
      MvPolynomial.eval (fun j => coordValue W (a j) p) F := by
  obtain ⟨r, rfl⟩ := exists_rationalPoint_lift W p hp
  simp only [coordValue_comp]
  rw [MvPolynomial.comp_aeval_apply]
  rfl

/-- Composition with the inclusion of an open subscheme is injective on complex points. -/
theorem comp_openOverι_injective :
    Function.Injective fun r : RationalPoint ℂ (openOver ℂ T W) => r ≫ openOverι ℂ T W := by
  have : IsOpenImmersion (openOverι ℂ T W).left := by
    change IsOpenImmersion W.ι
    infer_instance
  exact (isOpenEmbedding_rationalSchemePointMap ℂ (openOverι ℂ T W)).injective

/-- Coordinate values are analytic on the complex points over `W`. -/
theorem contMDiffAt_coordValue {N : ℕ} (hT : SmoothOfRelativeDimension N T.hom)
    (x : AffineCoordinateRing ℂ (openOver ℂ T W)) {p₀ : RationalPoint ℂ T}
    (hp₀ : p₀.left (IsLocalRing.closedPoint ℂ) ∈ W) :
    letI := smoothSchemePointCharts hT
    ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, ℂ) ω (coordValue W x) p₀ :=
  contMDiffAt_of_pointEval hT W _ (coordValue W x) (fun _ hp => localValue_of_mem _ hp) p₀ hp₀

/-- Coordinate values at a generating family give a closed embedding of the complex points of
the affine open subscheme into affine space. -/
theorem isClosedEmbedding_coordinates [IsAffine (openOver ℂ T W).left] {m : ℕ}
    (a : Fin m → AffineCoordinateRing ℂ (openOver ℂ T W))
    (ha : Algebra.adjoin ℂ (Set.range a) = ⊤) :
    IsClosedEmbedding (fun (r : RationalPoint ℂ (openOver ℂ T W)) (j : Fin m) =>
      Analytic.regularEvaluation (rationalPointEquiv ℂ _ r) (a j)) := by
  have h1 := finiteCoordinateClosedEmbedding_proof ℂ
    (AffineCoordinateRing ℂ (openOver ℂ T W)) ℂ m a ha
  have h2 : @IsClosedEmbedding _ _ (rationalPointTopology ℂ (openOver ℂ T W)) _
      (fun r => affineSchemePointEquiv ℂ (openOver ℂ T W) ℂ (rationalPointEquiv ℂ _ r)) :=
    letI := rationalPointTopology ℂ (openOver ℂ T W)
    (affineSchemePointHomeomorph ℂ (openOver ℂ T W) ℂ).isClosedEmbedding.comp
      (rationalPointHomeomorph ℂ (openOver ℂ T W)).isClosedEmbedding
  rw [rationalPointTopology_eq_rationalSchemeTopology] at h2
  exact h1.comp h2

/-- A point derivation of the stalk at a complex point that vanishes on the germs of all
sections over an affine neighbourhood vanishes. -/
theorem derivation_apply_eq_zero (hW : IsAffineOpen W) {e : RationalPoint ℂ T}
    (he : e.left (IsLocalRing.closedPoint ℂ) ∈ W) {A : Type} [CommRing A]
    {ι : A →+* T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ))}
    (δ : derivations ι (Picard.pointEval T e))
    (h : ∀ c : Γ(T.left, W), (δ : _ →+ ℂ) (T.left.presheaf.germ W _ he c) = 0)
    (t : T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ))) :
    (δ : _ →+ ℂ) t = 0 := by
  let := T.left.presheaf.algebra_section_stalk (⟨_, he⟩ : W)
  have := hW.isLocalization_stalk ⟨_, he⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective
    (hW.primeIdealOf ⟨_, he⟩).asIdeal.primeCompl t
  have hspec := IsLocalization.mk'_spec (T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ)))
    x y
  have hunit : IsUnit (algebraMap Γ(T.left, W)
      (T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ))) (y : Γ(T.left, W))) :=
    IsLocalization.map_units _ y
  have hne : Picard.pointEval T e (algebraMap Γ(T.left, W)
      (T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ))) (y : Γ(T.left, W))) ≠ 0 :=
    (hunit.map _).ne_zero
  have h1 := derivations_mul δ (IsLocalization.mk' _ x y)
    (algebraMap Γ(T.left, W) (T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ)))
      (y : Γ(T.left, W)))
  rw [hspec] at h1
  have hx : (δ : _ →+ ℂ) (algebraMap Γ(T.left, W)
      (T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ))) x) = 0 := h x
  have hy : (δ : _ →+ ℂ) (algebraMap Γ(T.left, W)
      (T.left.presheaf.stalk (e.left (IsLocalRing.closedPoint ℂ))) (y : Γ(T.left, W))) = 0 :=
    h y
  rw [hx, hy, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hne

variable {N : ℕ} (hT : SmoothOfRelativeDimension N T.hom)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]

include hT in
/-- In a chart of the source, the coordinate functions of an immersion have injective
differential. -/
theorem injective_fderiv_coordValue [IsAffine (openOver ℂ T W).left] {s : M → RationalPoint ℂ T}
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    {x₀ : M} (hx₀ : (s x₀).left (IsLocalRing.closedPoint ℂ) ∈ W)
    (himm : letI := smoothSchemePointCharts hT
      Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x₀))
    {m : ℕ} (a : Fin m → AffineCoordinateRing ℂ (openOver ℂ T W))
    (ha : Function.Surjective
      (MvPolynomial.aeval a : MvPolynomial (Fin m) ℂ →ₐ[ℂ] AffineCoordinateRing ℂ (openOver ℂ T W))) :
    Function.Injective (fderiv ℂ ((fun x (j : Fin m) => coordValue W (a j) (s x)) ∘
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm) (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀ x₀)) := by
  let := smoothSchemePointCharts hT
  have hW : IsAffineOpen W := (inferInstance : IsAffine (openOver ℂ T W).left)
  let z₀ : Fin n → ℂ := extChartAt 𝓘(ℂ, Fin n → ℂ) x₀ x₀
  let u : (Fin n → ℂ) → Fin m → ℂ :=
    (fun x (j : Fin m) => coordValue W (a j) (s x)) ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm
  let γ : (Fin n → ℂ) → RationalPoint ℂ T :=
    fun t => s ((extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm (z₀ + t))
  have hz₀t : z₀ ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).target := mem_extChartAt_target x₀
  have hγ0 : γ 0 = s x₀ := by
    simp only [γ, z₀, add_zero, extChartAt_to_inv]
  have htrans : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun t : Fin n → ℂ => z₀ + t) 0 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.add contDiffAt_id)
  have hsymm : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm (z₀ + 0) := by
    rw [add_zero]
    exact (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz₀t)
  have hγ : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω γ 0 :=
    (hs _).comp (0 : Fin n → ℂ) (hsymm.comp (0 : Fin n → ℂ) htrans)
  -- the differential of `γ` at the origin is that of `s` at `x₀`
  have hsd : HasMFDerivAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x₀
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x₀) :=
    ((hs x₀).mdifferentiableAt (by simp)).hasMFDerivAt
  have hw : HasFDerivAt (chartAt (Fin N → ℂ) (s x₀) ∘ s ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm)
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x₀) (z₀ + 0) := by
    have h := hsd.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
    rw [add_zero]
    exact h
  have hL : HasMFDerivAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) γ 0
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) s x₀) := by
    rw [hasMFDerivAt_iff_chart]
    refine ⟨hγ.continuousAt, ?_⟩
    rw [hγ0]
    have h3 := hw.comp (0 : Fin n → ℂ) ((hasFDerivAt_id (0 : Fin n → ℂ)).const_add z₀)
    rw [ContinuousLinearMap.comp_id] at h3
    exact h3
  have hD := curveDerivationMap_injective hT hγ hγ0 hL himm
  -- analyticity of the coordinate functions in the chart
  have hu : AnalyticAt ℂ u z₀ := by
    refine analyticAt_comp_extChartAt_symm hz₀t ?_
    rw [extChartAt_to_inv]
    refine contMDiffAt_pi_module_iff.mpr fun j => ?_
    exact (contMDiffAt_coordValue W hT (a j) hx₀).comp x₀ (hs x₀)
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  refine (injective_iff_map_eq_zero _).mp hD v ?_
  have hx₀' : (γ 0).left (IsLocalRing.closedPoint ℂ) ∈ W := by rw [hγ0]; exact hx₀
  have hev : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), (γ t).left (IsLocalRing.closedPoint ℂ) ∈ W :=
    hγ.continuousAt.eventually (eventually_mem_open hT W (γ 0) hx₀')
  -- the derivation vanishes on germs of sections over `W`
  have hsec : ∀ c : Γ(T.left, W), ((curveDerivationMap hT hγ hγ0 v : derivations _ _) : _ →+ ℂ)
      (T.left.presheaf.germ W _ hx₀ c) = 0 := by
    intro c
    obtain ⟨F, hF⟩ := ha (sectionsCoordEquiv W c)
    have hc : c = (sectionsCoordEquiv W).symm (MvPolynomial.aeval a F) := by
      rw [hF, RingEquiv.symm_apply_apply]
    rw [curveDerivationMap_germ hT hγ hγ0 v hx₀ c]
    have hfun : (fun t => localValue T W c (γ t)) =ᶠ[𝓝 0]
        fun t => MvPolynomial.eval (u (z₀ + t)) F := by
      filter_upwards [hev] with t ht
      rw [hc]
      exact coordValue_aeval W a F ht
    rw [hfun.fderiv_eq]
    have hP : HasFDerivAt (fun w : Fin m → ℂ => MvPolynomial.eval w F)
        (fderiv ℂ (fun w : Fin m → ℂ => MvPolynomial.eval w F) (u (z₀ + 0))) (u (z₀ + 0)) :=
      (AnalyticOnNhd.eval_mvPolynomial F _ trivial).differentiableAt.hasFDerivAt
    have hU : HasFDerivAt u (fderiv ℂ u z₀) (z₀ + 0) := by
      rw [add_zero]
      exact hu.differentiableAt.hasFDerivAt
    have hcomp := hP.comp (0 : Fin n → ℂ)
      (hU.comp (0 : Fin n → ℂ) ((hasFDerivAt_id (0 : Fin n → ℂ)).const_add z₀))
    rw [show (fun t => MvPolynomial.eval (u (z₀ + t)) F) =
      (fun w : Fin m → ℂ => MvPolynomial.eval w F) ∘ u ∘ HAdd.hAdd z₀ from rfl, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    change (fderiv ℂ (fun w : Fin m → ℂ => MvPolynomial.eval w F) (u (z₀ + 0)))
      (fderiv ℂ u z₀ v) = 0
    rw [hv, map_zero]
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro t
  refine (derivation_apply_eq_zero W hW hx₀ _ hsec t).trans ?_
  rfl

end Langlands.AlgebraicGeometry.PointManifold
