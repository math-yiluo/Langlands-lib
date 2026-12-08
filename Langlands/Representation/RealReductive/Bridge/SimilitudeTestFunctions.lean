import Langlands.Representation.RealReductive.Instances.Similitude
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling

/-!
# Harris test functions as test functions of the similitude group

For an involution `σ` of a finite-dimensional `ℚ`-algebra `A` and a positive complex
homomorphism `h`, `similitudeReal σ h` realizes the real similitude group `σ.Points ℝ` as a
linear real reductive group in `(ℝ ⊗[ℚ] A) × ℝ`. This module compares its general notions with
those of the Library's Harris test functions `Langlands.Shimura.KottwitzReal.TestFunction`:

* `contMDiff_coe_toUnits`: the realization `G → 𝔸` of any linear real reductive group is smooth
  for the exponential charts;
* `zeroGroup_le_normOne`: `⁰G` lies in the slice `normOne σ = {ν² = 1}`, since the multiplier is
  a continuous homomorphism to `ℝˣ`; `hasCompactSupport_zeroGroup` restricts compact support
  from `normOne σ` to `⁰G`;
* `contMDiff_of_isSmoothReal`: a function smooth in linear coordinates of `ℝ ⊗[ℚ] A`
  (`AlgebraInvolution.IsSmoothReal`) is smooth for the exponential charts;
* `mem_similitudeReal_lieAlgebra_iff`: the Lie algebra consists of the pairs
  `(x, t)` satisfying `x + σ(x) = t · 1`;
* `mem_harrisSimilitude_splitComponent`: the split component of `harrisSimilitude D C`
  consists of the positive real scalars;
* `harrisSimilitudeTestFunction`: a Harris test function is a test function of
  `harrisSimilitude D C` with the character restricted to the split component.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.LinearLieGroup

namespace Langlands.RealReductive.Bridge

universe u v w

section General

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The realization `g ↦ toUnits g ∈ 𝔸` of a linear real reductive group is smooth for its
exponential charts: it is the inclusion of the image, which is smooth, after the
diffeomorphism `rangeEquiv`. -/
theorem contMDiff_coe_toUnits (R : RealReductiveGroup 𝔸 G) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, 𝔸) ∞ (fun g : G => ((R.toUnits g : 𝔸ˣ) : 𝔸)) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let := R.rangeChartedSpace
  let := R.expChartedSpace
  exact (R.isExpLieAlgebra.contMDiff_val ∞).comp (R.contMDiff_rangeEquiv_and_symm ∞).1

end General

section Similitude

open SimilitudeAmbient

variable {A : Type w} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)
  (h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ))

/-- `⁰G ⊆ normOne σ`: the multiplier is a continuous homomorphism `σ.Points ℝ → ℝˣ`, so its
square is `1` on `⁰G`. -/
theorem zeroGroup_le_normOne : (similitudeReal σ h).zeroGroup ≤ normOne σ := fun _ hg =>
  MonoidHom.mem_ker.2 (hg (multiplier σ) (AlgebraInvolution.Points.continuous_multiplier σ ℝ))

/-- The inclusion of `⁰G` into `normOne σ` is a closed embedding. -/
theorem isClosedEmbedding_zeroGroup_normOne :
    Topology.IsClosedEmbedding (fun g : (similitudeReal σ h).zeroGroup =>
      (⟨g, zeroGroup_le_normOne σ h g.2⟩ : normOne σ)) := by
  have hz := (similitudeReal σ h).isClosed_zeroGroup.isClosedEmbedding_subtypeVal
  have h1 := (isClosed_normOne σ).isClosedEmbedding_subtypeVal
  refine ⟨h1.isEmbedding.of_comp_iff.1 hz.isEmbedding, ?_⟩
  have : Set.range (fun g : (similitudeReal σ h).zeroGroup =>
      (⟨g, zeroGroup_le_normOne σ h g.2⟩ : normOne σ)) =
      Subtype.val ⁻¹' ((similitudeReal σ h).zeroGroup : Set (σ.Points ℝ)) := by
    ext x
    exact ⟨fun ⟨g, hg⟩ => hg ▸ g.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
  rw [this]
  exact (similitudeReal σ h).isClosed_zeroGroup.preimage continuous_subtype_val

/-- A function whose restriction to `normOne σ` has compact support has compactly supported
restriction to `⁰G`. -/
theorem hasCompactSupport_zeroGroup {f : σ.Points ℝ → ℂ}
    (hf : HasCompactSupport fun g : normOne σ => f g) :
    HasCompactSupport fun g : (similitudeReal σ h).zeroGroup => f g :=
  hf.comp_isClosedEmbedding (isClosedEmbedding_zeroGroup_normOne σ h)

/-- **Smoothness in linear coordinates is smoothness for the exponential charts**: near every
point, `f` is a smooth function of the linear coordinates of the algebra component, and these
coordinates are a linear function of the realization `g ↦ toUnits g`, which is smooth
(`contMDiff_coe_toUnits`). -/
theorem contMDiff_of_isSmoothReal {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothReal f) :
    letI := moduleNormedRing (SimilitudeAmbient A)
    letI := moduleNormedAlgebra (SimilitudeAmbient A)
    letI := (similitudeReal σ h).expChartedSpace
    ContMDiff 𝓘(ℝ, (similitudeReal σ h).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := by
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  let := (similitudeReal σ h).expChartedSpace
  let c := AlgebraInvolution.realLinearCoordinates A
  let L : SimilitudeAmbient A →L[ℝ] (Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) :=
    LinearMap.toContinuousLinearMap
      (c.toLinearMap ∘ₗ (fst : SimilitudeAmbient A →ₐ[ℝ] ℝ ⊗[ℚ] A).toLinearMap)
  have hL : ContMDiff 𝓘(ℝ, (similitudeReal σ h).lieAlgebra)
      𝓘(ℝ, Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) ∞
      (fun g : σ.Points ℝ => c g.realElement) :=
    L.contDiff.contMDiff.comp (contMDiff_coe_toUnits (similitudeReal σ h))
  intro g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf.isSmoothIn g₀
  have hU : (fun g : σ.Points ℝ => c g.realElement) ⁻¹' Ω ∈ 𝓝 g₀ :=
    (hΩ.preimage hL.continuous).mem_nhds hg₀
  have hFg : ContMDiffAt 𝓘(ℝ, (similitudeReal σ h).lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun g : σ.Points ℝ => F (c g.realElement)) g₀ :=
    (hF.contDiffAt (hΩ.mem_nhds hg₀)).contMDiffAt.comp g₀ (hL g₀)
  exact hFg.congr_of_eventuallyEq (Filter.mem_of_superset hU fun g hg => hfF g hg)

local notation "B" => (ℝ ⊗[ℚ] A)

private theorem exp_projections (X : SimilitudeAmbient A) :
    letI := moduleNormedRing (SimilitudeAmbient A)
    letI : TopologicalSpace B := moduleTopology ℝ B
    letI : IsModuleTopology ℝ B := ⟨rfl⟩
    letI := moduleNormedRing B
    fst (NormedSpace.exp X) = NormedSpace.exp (fst X) ∧
      snd (NormedSpace.exp X) = NormedSpace.exp (snd X) := by
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  let tB : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  have hr : X ∈ Metric.eball (0 : SimilitudeAmbient A)
      (NormedSpace.expSeries ℝ (SimilitudeAmbient A)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  exact ⟨NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (fst : SimilitudeAmbient A →ₐ[ℝ] B)
      (by exact continuous_fst) X hr,
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (snd : SimilitudeAmbient A →ₐ[ℝ] ℝ)
      (by exact continuous_snd) X hr⟩

/-- In `(ℝ ⊗[ℚ] A) × ℝ` the exponential of `(a · 1, b)` is `(eᵃ · 1, eᵇ)`. -/
theorem exp_scalarPair (a b : ℝ) :
    letI := moduleNormedRing (SimilitudeAmbient A)
    NormedSpace.exp (show SimilitudeAmbient A from (algebraMap ℝ B a, b)) =
      (show SimilitudeAmbient A from (algebraMap ℝ B (Real.exp a), Real.exp b)) := by
  let := moduleNormedRing (SimilitudeAmbient A)
  let tB : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  let X : SimilitudeAmbient A := (algebraMap ℝ B a, b)
  obtain ⟨hfst, hsnd⟩ := exp_projections X
  apply SimilitudeAmbient.ext
  · rw [hfst]
    change NormedSpace.exp (algebraMap ℝ B a) = algebraMap ℝ B (Real.exp a)
    rw [← NormedSpace.algebraMap_exp_comm, Real.exp_eq_exp_ℝ]
  · rw [hsnd, ← Real.exp_eq_exp_ℝ]
    rfl

/-- The Lie algebra equation for the similitude group is the linearization of
`x σ(x) = r` at `(1, 1)`. Conversely, when `x + σ(x) = r · 1`, the two summands commute,
so exponentiating the identity recovers the group equation along the entire exponential curve. -/
theorem mem_similitudeReal_lieAlgebra_iff {X : SimilitudeAmbient A} :
    X ∈ (similitudeReal σ h).lieAlgebra ↔
      fst X + σ.baseChange ℝ (fst X) = algebraMap ℝ B (snd X) := by
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  let tB : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  rw [(similitudeReal σ h).mem_lieAlgebra]
  have hcurve (t : ℝ) :
      (∃ g : σ.Points ℝ, ((similitudeReal σ h).toUnits g : SimilitudeAmbient A) =
        NormedSpace.exp (t • X)) ↔
      NormedSpace.exp (t • fst X) * NormedSpace.exp (t • σ.baseChange ℝ (fst X)) =
        NormedSpace.exp (t • algebraMap ℝ B (snd X)) := by
    let u : (SimilitudeAmbient A)ˣ := expUnit (SimilitudeAmbient A) (t • X)
    have hu : (u : SimilitudeAmbient A) = NormedSpace.exp (t • X) := coe_expUnit _ _
    have he :
        (∃ g : σ.Points ℝ, ((similitudeReal σ h).toUnits g : SimilitudeAmbient A) =
          (u : SimilitudeAmbient A)) ↔ u ∈ similitudeHull σ := by
      rw [← range_similitudeToUnits]
      exact exists_congr fun _ => Units.ext_iff.symm
    rw [← hu, he, mem_similitudeHull, hu]
    obtain ⟨hfst, hsnd⟩ := exp_projections (t • X)
    rw [hfst, hsnd, involution_apply_exp, NormedSpace.algebraMap_exp_comm]
    change NormedSpace.exp (t • fst X) *
        NormedSpace.exp (σ.baseChange ℝ (t • fst X)) =
      NormedSpace.exp (algebraMap ℝ B (t • snd X)) ↔ _
    rw [(σ.baseChange ℝ).apply_smul, show algebraMap ℝ B (t • snd X) =
      t • algebraMap ℝ B (snd X) from map_smul (Algebra.linearMap ℝ B) _ _]
  simp only [hcurve]
  constructor
  · intro hX
    have hd (x : B) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • x)) x 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const x (0 : ℝ)
    have hprod : HasDerivAt
        (fun t : ℝ => NormedSpace.exp (t • fst X) * NormedSpace.exp (t • σ.baseChange ℝ (fst X)))
        (fst X + σ.baseChange ℝ (fst X)) 0 := by
      simpa only [Pi.mul_def, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] using
        (hd (fst X)).mul (hd (σ.baseChange ℝ (fst X)))
    rw [funext hX] at hprod
    exact hprod.unique (hd (algebraMap ℝ B (snd X)))
  · intro hX t
    have hc : Commute (fst X) (σ.baseChange ℝ (fst X)) := by
      have he : σ.baseChange ℝ (fst X) = algebraMap ℝ B (snd X) - fst X := by
        rw [← hX, add_sub_cancel_left]
      rw [he]
      have hscalar : Commute (fst X) (algebraMap ℝ B (snd X)) :=
        (Algebra.commutes (snd X) (fst X)).symm
      exact hscalar.sub_right (Commute.refl _)
    have hct := (hc.smul_left t).smul_right t
    have hball (x : B) : x ∈ Metric.eball (0 : B) (NormedSpace.expSeries ℝ B).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hct (hball _) (hball _),
      ← smul_add, hX]

local notation "R" => (similitudeReal σ h)

private theorem commute_fst_of_mem_lieSplitComponent
    {z : B} (hunit : IsUnit z) (hcentral : ∀ y : B, Commute z y)
    (hskew : σ.baseChange ℝ z = -z)
    {X : (R).lieAlgebra} (hX : X ∈ (R).lieSplitComponent) (y : B) :
    Commute (fst (X : SimilitudeAmbient A)) y := by
  let x := fst (X : SimilitudeAmbient A)
  let τ := σ.baseChange ℝ
  have hskewComm (a : B) (ha : τ a = -a) : Commute x a := by
    let Y : (R).lieAlgebra := ⟨(a, 0), (mem_similitudeReal_lieAlgebra_iff σ h).2 (by
      change a + τ a = algebraMap ℝ B 0
      rw [ha, add_neg_cancel, map_zero])⟩
    have hXY := ((R).mem_lieSplitComponent_iff_commute.mp hX).2 Y
    exact congrArg (fst : SimilitudeAmbient A →ₐ[ℝ] B) hXY.eq
  have hminus : Commute x (y - τ y) := hskewComm _ (by
    rw [map_sub]
    change τ y - τ (τ y) = _
    rw [τ.apply_apply, neg_sub])
  have hzplus : Commute x (z * (y + τ y)) := hskewComm _ (by
    rw [τ.apply_mul, τ.apply_add, τ.apply_apply, show τ z = -z from hskew,
      mul_neg, add_comm (τ y) y, (hcentral (y + τ y)).eq])
  have hplus : Commute x (y + τ y) := by
    apply hunit.mul_left_cancel
    calc
      z * (x * (y + τ y)) = x * (z * (y + τ y)) := by
        rw [← mul_assoc, (hcentral x).eq, mul_assoc]
      _ = z * ((y + τ y) * x) := by rw [hzplus.eq, mul_assoc]
  have hsum : (y - τ y) + (y + τ y) = (2 : ℝ) • y := by
    rw [two_smul]
    abel
  exact (Commute.smul_right_iff₀ (by norm_num : (2 : ℝ) ≠ 0)).mp
    (hsum ▸ hminus.add_right hplus)

omit [Module.Finite ℚ A] in
private theorem twist_eq_of_commute (x : B)
    (hx : Commute (h.val.hom (-Complex.I)) (σ.baseChange ℝ x)) :
    h.val.twist x = σ.baseChange ℝ x := by
  rw [AlgebraInvolution.ComplexHom.twist_apply, hx.eq, mul_assoc,
    h.val.hom_neg_I_mul_hom_I, mul_one]

private theorem exp_eq_scalarPoint_of_eq_scalarPair {X : (R).lieAlgebra} {a : ℝ}
    (hX : (X : SimilitudeAmbient A) = (show SimilitudeAmbient A from (algebraMap ℝ B a, 2 * a))) :
    (R).exp X = scalarPoint σ (Units.mk0 (Real.exp a) (Real.exp_pos a).ne') := by
  let := moduleNormedRing (SimilitudeAmbient A)
  apply (R).toUnits_injective
  apply Units.ext
  rw [(R).coe_toUnits_exp, hX, exp_scalarPair]
  apply SimilitudeAmbient.ext
  · rfl
  · change Real.exp (2 * a) = Real.exp a ^ 2
    rw [pow_two, ← Real.exp_add, two_mul]

/-- In the presence of a central skew unit, the split component of the real similitude
group consists of the positive real scalars. The skew tangent vectors detect commutation
with the whole algebra, since multiplying a symmetric vector by the central skew unit
makes it skew. The self-adjoint condition and the similitude Lie algebra equation then
give the scalar line `(a · 1, 2a)`, whose exponential is the positive scalar of value `eᵃ`. -/
theorem mem_similitude_splitComponent
    (hskew : ∃ z : B, IsUnit z ∧ (∀ y : B, Commute z y) ∧ σ.baseChange ℝ z = -z)
    {g : σ.Points ℝ} :
    g ∈ (R).splitComponent ↔ ∃ r : positiveRealScalars, scalarPoint σ r.1 = g := by
  rw [(R).mem_splitComponent]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨z, hunit, hcentral, hz⟩ := hskew
    let x := fst (X : SimilitudeAmbient A)
    let t := snd (X : SimilitudeAmbient A)
    let τ := σ.baseChange ℝ
    have hx (y : B) : Commute x y :=
      commute_fst_of_mem_lieSplitComponent σ h hunit hcentral hz hX y
    have hτx (y : B) : Commute (τ x) y := by
      have he := congrArg τ (hx (τ y)).eq
      change τ (x * τ y) = τ (τ y * x) at he
      rw [τ.apply_mul, τ.apply_mul, τ.apply_apply] at he
      exact he.symm
    have he := congrArg (fst : SimilitudeAmbient A →ₐ[ℝ] B)
      ((R).mem_lieSplitComponent_iff_commute.mp hX).1
    change h.val.twist x = x at he
    rw [twist_eq_of_commute σ h x (hτx _).symm] at he
    have hsum : x + τ x = algebraMap ℝ B t := (mem_similitudeReal_lieAlgebra_iff σ h).mp X.2
    rw [he] at hsum
    let a := t / 2
    have ha : a + a = t := by dsimp [a]; ring
    have hpair : (X : SimilitudeAmbient A) =
        (show SimilitudeAmbient A from (algebraMap ℝ B a, 2 * a)) := by
      apply SimilitudeAmbient.ext
      · change x = algebraMap ℝ B a
        apply smul_right_injective B (by norm_num : (2 : ℝ) ≠ 0)
        change (2 : ℝ) • x = (2 : ℝ) • algebraMap ℝ B a
        rw [two_smul, two_smul, hsum, ← map_add, ha]
      · change t = 2 * a
        rw [two_mul, ha]
    exact ⟨⟨Units.mk0 (Real.exp a) (Real.exp_pos a).ne', Real.exp_pos a⟩,
      (exp_eq_scalarPoint_of_eq_scalarPair σ h hpair).symm⟩
  · rintro ⟨r, rfl⟩
    let a := Real.log (r.1 : ℝ)
    let X : (R).lieAlgebra := ⟨(algebraMap ℝ B a, 2 * a),
      (mem_similitudeReal_lieAlgebra_iff σ h).2 (by
        change algebraMap ℝ B a + σ.baseChange ℝ (algebraMap ℝ B a) =
          algebraMap ℝ B (2 * a)
        rw [AlgebraInvolution.apply_algebraMap, ← map_add, two_mul])⟩
    refine ⟨X, (R).mem_lieSplitComponent_iff_commute.mpr ⟨?_, ?_⟩, ?_⟩
    · apply SimilitudeAmbient.ext
      · change h.val.twist (algebraMap ℝ B a) = algebraMap ℝ B a
        rw [twist_eq_of_commute σ h (algebraMap ℝ B a) (by
          rw [AlgebraInvolution.apply_algebraMap]
          exact (Algebra.commutes a _).symm), AlgebraInvolution.apply_algebraMap]
      · rfl
    · intro Y
      apply SimilitudeAmbient.ext
      · exact Algebra.commutes a (fst (Y : SimilitudeAmbient A))
      · exact mul_comm _ _
    · rw [exp_eq_scalarPoint_of_eq_scalarPair σ h (X := X) (a := a) rfl]
      apply congrArg (scalarPoint σ)
      exact Units.ext (Real.exp_log r.2)

/-- The split component of a real similitude group with a central skew unit lies in its
group centre. -/
theorem similitude_splitComponent_le_center
    (hskew : ∃ z : B, IsUnit z ∧ (∀ y : B, Commute z y) ∧ σ.baseChange ℝ z = -z) :
    (R).splitComponent ≤ Subgroup.center (σ.Points ℝ) := by
  intro g hg
  obtain ⟨r, rfl⟩ := (mem_similitude_splitComponent σ h hskew).mp hg
  exact (scalarCentral σ r.1).2

end Similitude

section Harris

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

omit [IsScalarTower E F A] in
private theorem exists_harris_central_skew_unit :
    ∃ z : ℝ ⊗[ℚ] A, IsUnit z ∧ (∀ y : ℝ ⊗[ℚ] A, Commute z y) ∧
      D.rationalInvolution.baseChange ℝ z = -z := by
  obtain ⟨k, hk⟩ : ∃ k : F, cmConjugation E F k ≠ k := by
    by_contra! he
    apply cmConjugation_ne_one E F
    ext k
    exact he k
  let δ := k - cmConjugation E F k
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hconj : cmConjugation E F δ = -δ := by
    dsimp only [δ]
    rw [map_sub, cmConjugation_involutive E F, neg_sub]
  let f : A →ₐ[ℚ] ℝ ⊗[ℚ] A := Algebra.TensorProduct.includeRight
  refine ⟨f (algebraMap F A δ), ((isUnit_iff_ne_zero.mpr hδ).map (algebraMap F A)).map f, ?_, ?_⟩
  · intro y
    induction y using TensorProduct.inductionOn with
    | tmul r y =>
      change Commute (1 ⊗ₜ[ℚ] algebraMap F A δ) (r ⊗ₜ[ℚ] y)
      exact (Commute.one_left r).tmul (Algebra.commutes δ y)
    | add y z hy hz => exact hy.add_right hz
  · change D.rationalInvolution.baseChange ℝ (1 ⊗ₜ[ℚ] algebraMap F A δ) =
      -(1 ⊗ₜ[ℚ] algebraMap F A δ)
    rw [AlgebraInvolution.baseChange_tmul, D.toSecondKindInvolution.rationalInvolution_center,
      hconj, map_neg, TensorProduct.tmul_neg]

/-- The split component of the real Harris similitude group consists of the positive
real scalars. A nonzero imaginary element of its CM centre gives a central skew unit. -/
theorem mem_harrisSimilitude_splitComponent {g : D.rationalInvolution.Points ℝ} :
    letI : Module.Finite ℚ A := D.finite_rat
    g ∈ (harrisSimilitude D C).splitComponent ↔
      ∃ r : positiveRealScalars, scalarPoint D.rationalInvolution r.1 = g := by
  let : Module.Finite ℚ A := D.finite_rat
  exact mem_similitude_splitComponent D.rationalInvolution (D.realPositiveKottwitzHom C)
    (exists_harris_central_skew_unit D)

/-- The inclusion of the split component of the Harris similitude group in the full
group centre. -/
theorem harrisSimilitude_splitComponent_le_center :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).splitComponent ≤ Subgroup.center (D.rationalInvolution.Points ℝ) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact similitude_splitComponent_le_center D.rationalInvolution (D.realPositiveKottwitzHom C)
    (exists_harris_central_skew_unit D)

/-- A Harris test function defines a test function in the linear real reductive group
realization, with the original complex-valued function and the character restricted to the
split component. -/
def harrisSimilitudeTestFunction
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : KottwitzReal.TestFunction D.rationalInvolution χ) :
    letI : Module.Finite ℚ A := D.finite_rat
    RealReductive.TestFunction (harrisSimilitude D C)
      (χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C))) := by
  letI : Module.Finite ℚ A := D.finite_rat
  refine ⟨f.toFun, (mem_testFunction (harrisSimilitude D C)).mpr ⟨?_, ?_, ?_⟩⟩
  · exact contMDiff_of_isSmoothReal D.rationalInvolution (D.realPositiveKottwitzHom C) f.smooth
  · exact hasCompactSupport_zeroGroup D.rationalInvolution (D.realPositiveKottwitzHom C) f.compact
  · intro r g
    obtain ⟨a, ha⟩ := (mem_harrisSimilitude_splitComponent D C).mp r.2
    have hc : Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C) r =
        scalarCentral D.rationalInvolution a.1 := Subtype.ext ha.symm
    change f.toFun (r.1 * g) =
      (χ (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C) r) : ℂ) * f.toFun g
    rw [hc, ← ha]
    exact f.equivariant a g

@[simp] theorem harrisSimilitudeTestFunction_apply
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : KottwitzReal.TestFunction D.rationalInvolution χ) (g : D.rationalInvolution.Points ℝ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitudeTestFunction D C f : D.rationalInvolution.Points ℝ → ℂ) g = f.toFun g :=
  rfl

end Harris

end Langlands.RealReductive.Bridge
