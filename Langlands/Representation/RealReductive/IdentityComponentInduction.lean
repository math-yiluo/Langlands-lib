import Langlands.Representation.RealReductive.IdentityComponentLevi
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.ParabolicRefinementContinuous
import Langlands.Representation.RealReductive.UnitaryInductionTemperedProof
import Langlands.Representation.RealReductive.CompactCentreTraceTransfer

/-! # Restriction of normalized parabolic induction to the identity component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Function
namespace Langlands.RealReductive.ParabolicPair
open private norm_sq_eq_integral_of_aeEq from
  Langlands.Representation.RealReductive.ParabolicRefinementContinuous
open private covariantSections sectionToInduced smoothSections from
  Langlands.Representation.RealReductive.UnitaryInductionTemperedProof
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "K" => R.maximalCompact
local notation "K₀" => R.identityComponent.maximalCompact
local notation "j₀" => R.identityCompactInclusion
local notation "Q" => P.componentPair

/-- The original coefficient on the zero Levi of the component pair, via inclusion. -/
def componentCoefficient : HilbertRepresentation.{v,w} P.componentPair.zeroLeviSubgroup where
  Space := σ.Space
  action := σ.action.comp P.componentZeroLeviInclusion
  continuous_action := σ.continuous_action.comp
    ((P.continuous_componentZeroLeviInclusion.comp continuous_fst).prodMk continuous_snd)

local notation "τ" => P.componentCoefficient σ
local notation "S" => covariantSections P σ
local notation "S₀" => covariantSections P.componentPair (P.componentCoefficient σ)

theorem componentPair_inducingRep (s : P.componentPair.inducingSubgroup) :
    P.inducingRep σ ν (P.componentInducingInclusion s) = (Q).inducingRep τ ν s := by
  rw [inducingRep_apply, inducingRep_apply, P.componentPair_inducingLevi,
    P.componentPair_splitCoord, P.componentPair_zeroLeviPart, P.componentPair_rho]
  rfl

/-- Restrict a continuous function on the maximal compact subgroup to the
compact subgroup of the identity component. -/
def componentCompactRestriction (f : C(K, σ.Space)) : C(K₀, σ.Space) :=
  f.comp ⟨j₀, R.continuous_identityCompactInclusion⟩

theorem isCompactCovariant_componentCompactRestriction {f : C(K, σ.Space)}
    (hf : P.IsCompactCovariant σ f) :
    (Q).IsCompactCovariant τ (P.componentCompactRestriction σ f) := by
  intro a x hx hm
  exact hf (j₀ a) x ((R.mem_identityComponent_maximalCompact_iff x).mp hx)
    ((P.componentPair_zeroLevi x).mp hm)

private def restrictSection : S →ₗ[ℂ] S₀ where
  toFun f := ⟨P.componentCompactRestriction σ f.val,
    P.isCompactCovariant_componentCompactRestriction σ f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictSection_injective (hR : R.IsInnerType) :
    Injective (P.restrictSection σ) := by
  intro f g he
  apply Subtype.ext
  apply ContinuousMap.ext
  intro k
  obtain ⟨a,m,hm,rfl⟩ := P.exists_identityCompact_mul_zeroLevi hR k
  have he' : f.val (j₀ a) = g.val (j₀ a) := congrArg (fun x : S₀ => x.val a) he
  rw [f.property (j₀ a) m m.property hm,g.property (j₀ a) m m.property hm, he']

private theorem component_glue_eq (f : S₀) {a b : K₀} {m n : P.compactLevi}
    (he : j₀ a * (m : K) = j₀ b * (n : K)) :
    σ.action (P.compactLeviToZeroLevi m)⁻¹ (f.val a) =
      σ.action (P.compactLeviToZeroLevi n)⁻¹ (f.val b) := by
  have hd : j₀ (a⁻¹ * b) = (m : K) * (n : K)⁻¹ := by
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
  have hm : (((a⁻¹ * b : K₀) : H) : G) ∈ P.zeroLeviSubgroup := by
    change ((j₀ (a⁻¹ * b) : K) : G) ∈ P.zeroLeviSubgroup
    rw [hd]
    exact P.zeroLeviSubgroup.mul_mem m.property (P.zeroLeviSubgroup.inv_mem n.property)
  let z : (Q).zeroLeviSubgroup := ⟨(a⁻¹ * b : K₀),(P.componentPair_zeroLevi _).mpr hm⟩
  have hz : P.componentZeroLeviInclusion z = P.compactLeviToZeroLevi m * (P.compactLeviToZeroLevi n)⁻¹ :=
    Subtype.ext (congrArg (fun k : K => (k : G)) hd)
  have hf : f.val (a * (a⁻¹ * b)) = σ.action (P.componentZeroLeviInclusion z)⁻¹ (f.val a) :=
    f.property a _ (a⁻¹ * b).property z.property
  rw [mul_inv_cancel_left, hz] at hf
  rw [hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]

private theorem restrictSection_surjective (hR : R.IsInnerType) :
    Surjective (P.restrictSection σ) := by
  let := R.t2Space
  let q : K₀ × P.compactLevi → K := fun p => j₀ p.1 * p.2
  have hq : Continuous q := (R.continuous_identityCompactInclusion.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have hs : Surjective q := by
    intro k
    obtain ⟨a,m,hm,he⟩ := P.exists_identityCompact_mul_zeroLevi hR k
    exact ⟨(a,⟨m,hm⟩),he⟩
  have hqc : IsClosedMap q := fun _ hc => (hc.isCompact.image hq).isClosed
  intro f
  let F (k : K) := σ.action (P.compactLeviToZeroLevi (hs k).choose.2)⁻¹ (f.val (hs k).choose.1)
  have hF (a : K₀) (m : P.compactLevi) :
      F (j₀ a * (m : K)) = σ.action (P.compactLeviToZeroLevi m)⁻¹ (f.val a) :=
    P.component_glue_eq σ f (hs _).choose_spec
  have hc : Continuous F := by
    apply (hqc.isQuotientMap hq hs).continuous_iff.mpr
    have he : F ∘ q = fun p : K₀ × P.compactLevi =>
        σ.action (P.compactLeviToZeroLevi p.2)⁻¹ (f.val p.1) := funext fun p => hF p.1 p.2
    rw [he]
    exact σ.continuous_action.comp
      ((P.continuous_compactLeviToZeroLevi.comp continuous_snd).inv.prodMk
        (f.val.continuous.comp continuous_fst))
  have hv : P.IsCompactCovariant σ F := by
    intro k x hx hx'
    let m : P.compactLevi := ⟨⟨x,hx⟩,hx'⟩
    obtain ⟨⟨a,n⟩,rfl⟩ := hs k
    change F (j₀ a * (n : K) * (m : K)) = σ.action (P.compactLeviToZeroLevi m)⁻¹ (F (j₀ a * (n : K)))
    rw [mul_assoc, ← Subgroup.coe_mul, hF, hF, map_mul, mul_inv_rev, map_mul]
    rfl
  refine ⟨⟨⟨F,hc⟩,hv⟩,Subtype.ext (ContinuousMap.ext fun a => ?_)⟩
  change F (j₀ a) = f.val a
  simpa using hF a 1

private theorem dense_sectionToInduced : DenseRange (sectionToInduced P σ ν).toLinearMap :=
  fun x => closure_mono (show Set.range (P.normalizedInductionEmbed σ ν) ⊆
      Set.range (sectionToInduced P σ ν).toLinearMap from by
    rintro _ ⟨F,rfl⟩
    exact ⟨smoothSections P σ ν F,rfl⟩) (P.denseRange_normalizedInductionEmbed σ ν x)

set_option maxHeartbeats 800000 in
private theorem norm_restrictSection (hR : R.IsInnerType) (hu : σ.IsUnitary) (f : S) :
    ‖sectionToInduced Q τ ν (P.restrictSection σ f)‖ = ‖sectionToInduced P σ ν f‖ := by
  let := R.t2Space
  let μ := R.maximalCompactHaar
  let μ₀ := R.identityComponent.maximalCompactHaar
  let φ (k : K) := ‖f.val k‖ ^ 2
  have hc : Continuous fun x : K₀ × K => φ (j₀ x.1 * x.2) :=
    (f.val.continuous.comp ((R.continuous_identityCompactInclusion.comp continuous_fst).mul
      continuous_snd)).norm.pow _
  have hi (k : K) : (∫ a : K₀, φ (j₀ a * k) ∂μ₀) = ∫ a : K₀, φ (j₀ a) ∂μ₀ := by
    obtain ⟨b,m,hm,rfl⟩ := P.exists_identityCompact_mul_zeroLevi hR k
    refine Eq.trans ?_ (integral_mul_right_eq_self (μ := μ₀) (fun a => φ (j₀ a)) b)
    apply integral_congr_ae
    filter_upwards with a
    dsimp only [φ]
    rw [← mul_assoc, map_mul j₀, f.property (j₀ a * j₀ b) m m.property hm,
      norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖ContinuousMap.toLp 2 μ₀ ℂ (P.componentCompactRestriction σ f.val)‖ ^ 2 =
    ‖ContinuousMap.toLp 2 μ ℂ f.val‖ ^ 2
  rw [norm_sq_eq_integral_of_aeEq _ _ (ContinuousMap.coeFn_toLp (p := 2) (μ := μ₀)
      (𝕜 := ℂ) (P.componentCompactRestriction σ f.val)),
    norm_sq_eq_integral_of_aeEq _ _ (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) f.val)]
  change (∫ a : K₀, φ (j₀ a) ∂μ₀) = ∫ k : K, φ k ∂μ
  calc
    _ = ∫ k : K, ∫ a : K₀, φ (j₀ a * k) ∂μ₀ ∂μ := by simp only [hi]; simp [μ]
    _ = ∫ a : K₀, ∫ k : K, φ (j₀ a * k) ∂μ ∂μ₀ :=
      (integral_integral_swap (hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    _ = ∫ _ : K₀, ∫ k : K, φ k ∂μ ∂μ₀ := by
      apply integral_congr_ae
      filter_upwards with a
      exact integral_mul_left_eq_self φ (j₀ a)
    _ = _ := by simp [μ₀]

private def sectionEquiv (hR : R.IsInnerType) : S ≃ₗ[ℂ] S₀ :=
  LinearEquiv.ofBijective (P.restrictSection σ)
    ⟨P.restrictSection_injective σ hR, P.restrictSection_surjective σ hR⟩

/-- Restriction in the compact picture, extended to Hilbert completions. -/
def componentInductionEquiv (hR : R.IsInnerType) (hu : σ.IsUnitary) :
    P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] (Q).normalizedInductionSpace τ ν :=
  (P.sectionEquiv σ hR).extendOfIsometry (sectionToInduced P σ ν).toLinearMap
    (sectionToInduced Q τ ν).toLinearMap (P.dense_sectionToInduced σ ν)
      ((Q).dense_sectionToInduced τ ν) (P.norm_restrictSection σ ν hR hu)

theorem componentInductionEquiv_compactPictureVector (hR : R.IsInnerType) (hu : σ.IsUnitary)
    {f : C(K,σ.Space)} (hf : P.IsCompactCovariant σ f) :
    P.componentInductionEquiv σ ν hR hu (P.compactPictureVector ν hf) =
      (Q).compactPictureVector ν (P.isCompactCovariant_componentCompactRestriction σ hf) :=
  (P.sectionEquiv σ hR).extendOfIsometry_eq (sectionToInduced P σ ν).toLinearMap
    (sectionToInduced Q τ ν).toLinearMap (P.dense_sectionToInduced σ ν)
      ((Q).dense_sectionToInduced τ ν) (P.norm_restrictSection σ ν hR hu) ⟨f,hf⟩

/-- Extending a compact picture section and then restricting to the identity
component agrees with performing the extension in the identity component. -/
theorem component_compactExtension {f : C(K, σ.Space)} (hf : P.IsCompactCovariant σ f) (g : H) :
    P.compactExtension σ ν f (g : G) =
      (Q).compactExtension τ ν (P.componentCompactRestriction σ f) g := by
  obtain ⟨a,s,rfl⟩ := (Q).exists_compact_mul_inducing g
  rw [compactExtension_eq hf (g := ((a.val * s.val : H) : G)) (k := j₀ a) (s := P.componentInducingInclusion s) rfl,
    compactExtension_eq (P.isCompactCovariant_componentCompactRestriction σ hf)
      (k := a) (s := s) rfl,
    ← map_inv P.componentInducingInclusion, P.componentPair_inducingRep]
  rfl

set_option maxHeartbeats 1400000 in
theorem componentInductionEquiv_intertwines (hR : R.IsInnerType) (hu : σ.IsUnitary)
    (g : H) (x : P.normalizedInductionSpace σ ν) :
    P.componentInductionEquiv σ ν hR hu (P.normalizedInductionRep σ ν g x) =
      (Q).normalizedInductionRep τ ν g (P.componentInductionEquiv σ ν hR hu x) := by
  let e := P.componentInductionEquiv σ ν hR hu
  suffices e ∘ P.normalizedInductionRep σ ν g = (Q).normalizedInductionRep τ ν g ∘ e from
    congrFun this x
  apply ext_compactPictureVector (e.continuous.comp (P.normalizedInductionRep σ ν g).continuous)
    (((Q).normalizedInductionRep τ ν g).continuous.comp e.continuous)
  intro f hf
  dsimp only [comp_apply, e]
  rw [normalizedInductionRep_compactPictureVector, P.componentInductionEquiv_compactPictureVector,
    P.componentInductionEquiv_compactPictureVector, normalizedInductionRep_compactPictureVector]
  refine (Q).compactPictureVector_congr ?_ _ _
  exact ContinuousMap.ext fun a => P.component_compactExtension σ ν hf (g⁻¹ * a)

/-- Restriction of the full normalized induction to the identity component
is equivalent to induction of the restricted coefficient, for any exponent. -/
theorem restrict_normalizedInduction_isEquivalent (hR : R.IsInnerType) (hu : σ.IsUnitary) :
    ((P.normalizedInduction σ ν).restrict H).IsEquivalent ((Q).normalizedInduction τ ν) :=
  ⟨(P.componentInductionEquiv σ ν hR hu).toContinuousLinearEquiv,
    P.componentInductionEquiv_intertwines σ ν hR hu⟩

end Langlands.RealReductive.ParabolicPair
