import Langlands.Representation.Archimedean.CoverJacquetFrobeniusSmooth
import Langlands.Representation.Archimedean.CoverInducedCompactHaar
import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Langlands.Analysis.CompactGroupAverage

/-!
# Smooth density for Frobenius lifts to full sections

Evaluation at the identity intertwines the compact actions. A compact-finite
section is determined by a compact-finite Hilbert vector and hence lies in the
Frobenius image. Compact averaging makes these sections dense in all derivative
coordinates.
-/

noncomputable section

open Function MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup
open scoped _root_.Topology ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P) (hR : R.IsInnerType)
  {D : ParabolicPair R} (hD : D.splitPart = ⊥)

local notation "K" => R.coverMaximalCompact p
local notation "σ" => MonoidHom.comp π.action (Subgroup.subtype (D.coverM p))
local notation "τ" => d.inducing.action
local notation "η" => P.hermitianDualExponent d.normalizedExponent
local notation "S" => P.inducedSmooth p τ η
local notation "U" => InducedFamilyCompactPicture p D σ
local notation "e" => coverInducedCompactRestrictionEquiv p D hp σ
local notation "ρ" => inducedFamilyCompactContinuousAction p D hp σ
local notation "A" => d.frobeniusSmoothLift ν μ hP hR hD

/-- The smooth Frobenius lift followed by compact restriction on the target. -/
def frobeniusFullCompactLift : S →ₗ[ℂ] U :=
  (e).toLinearMap.comp A

local notation "B" => d.frobeniusFullCompactLift ν μ hP hR hD

include hp in
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem fullSection_eq_inverseOrbit (hM : D.coverM p = ⊤)
    (J : D.inducedSmooth p σ 0) (g : E) :
    J.val g = π.action g⁻¹ (J.val 1) := by
  let m : D.coverM p := ⟨g, hM ▸ Subgroup.mem_top g⟩
  have h := J.property.2 1 m 0 1
  simp only [one_mul, D.coverA_zero p hp, mul_one, map_zero, Complex.ofReal_zero,
    add_zero, neg_zero, Complex.exp_zero, one_smul, Subgroup.coe_one] at h
  exact h

include hD in
private theorem mem_range_frobeniusFullCompactLift_of_isOrbitFinite
    (hM : D.coverM p = ⊤) [CompactSpace ↥(R.coverMaximalCompact p)]
    (u : U) (hu : IsOrbitFinite ρ u) : u ∈ Set.range B := by
  let J := (e).symm u
  let L : U →ₗ[ℂ] π.Space :=
    (LinearMap.proj (1 : K)).comp (LinearMap.range (inducedCompactRestriction p D σ 0)).subtype
  have hJ (k : K) : u k = J.val k.val :=
    congrArg (fun z : U => z k) ((e).apply_symm_apply u).symm
  have hL (k : K) : L (ρ k u) = π.restrictToCompact k (J.val 1) := by
    change u (k⁻¹ * 1) = π.action k.val (J.val 1)
    rw [mul_one, hJ, fullSection_eq_inverseOrbit (hp := hp) hM, Subgroup.coe_inv, inv_inv]
  have hspan : (Submodule.span ℂ (Set.range fun k : K => ρ k u)).map L =
      Submodule.span ℂ (Set.range fun k : K => π.restrictToCompact k (J.val 1)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun f : K → π.Space => Submodule.span ℂ (Set.range f)) (funext hL)
  have hfin : FiniteVectors.IsFiniteVector π.restrictToCompact (J.val 1) := by
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K =>
      π.restrictToCompact k (J.val 1)))
    rw [← hspan]
    let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => ρ k u)) := hu
    infer_instance
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : T2Space E := hp.t2Space
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let v : R.coverCompactFinitePart p hp π :=
    ⟨⟨J.val 1, π.isSmoothVector_of_compactFinite 𝓘(ℝ, R.lieAlgebra) ν μ hfin⟩, hfin⟩
  obtain ⟨F, hF⟩ := d.exists_frobeniusSectionEvaluation_eq_compactFinite ν μ hP hR v
  refine ⟨F, ?_⟩
  change e (A F) = u
  apply (e).symm.injective
  rw [(e).symm_apply_apply]
  apply Subtype.ext
  funext g
  change (A F).val g = J.val g
  rw [d.frobeniusSmoothLift_apply ν μ hP hR hD, hF, fullSection_eq_inverseOrbit (hp := hp) hM J g]
  rfl

set_option maxHeartbeats 1500000 in
/-- The compact restriction of the smooth Frobenius image is dense in the
full derivative topology for a full pair. -/
theorem denseRange_frobeniusFullCompactLift (hM : D.coverM p = ⊤) : DenseRange B := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : UniformSpace U := coverInducedCompactUniformSpace p D hp σ
  let : IsUniformAddGroup U := isUniformAddGroup_coverInducedCompactPicture p D hp σ
  let : T2Space U := t2Space_coverInducedCompactPicture p D hp σ
  let : PolynormableSpace ℝ U := polynormableSpace_coverInducedCompactPicture p D hp σ
  let : ContinuousSMul ℂ U := continuousSMul_inducedFamilyCompactPicture p D hp σ
  have hσ (m : D.coverM p) (v : π.Space) : ‖σ m v‖ = ‖v‖ := by
    change ‖π.action (m : E) v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  let : CompleteSpace U := completeSpace_coverInducedCompactPicture p D hp σ hσ
  have hsep (x y : K) (hxy : x ≠ y) : ∃ c : C(K, ℂ), IsLeftFinite c ∧ c x ≠ c y := by
    have hdisj : Disjoint ({x} : Set K) {y} := Set.disjoint_singleton.mpr hxy
    obtain ⟨f, hx, hy, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton hdisj
    let b : C(K, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hb : b x ≠ b y := by
      change (f x : ℂ) ≠ (f y : ℂ)
      simp [hx (Set.mem_singleton x), hy (Set.mem_singleton y)]
    have hopen : IsOpen {c : C(K, ℂ) | c x ≠ c y} :=
      (isClosed_eq (continuous_eval_const x) (continuous_eval_const y)).isOpen_compl
    obtain ⟨c, hc, hne⟩ := (dense_finiteWeights_of_compactGroup ν).exists_mem_open
      hopen ⟨b, hb⟩
    exact ⟨c, hc, hne⟩
  intro u
  have hu := mem_closure_isOrbitFinite (μ := ν) («σ» := ρ)
    (continuous_inducedFamilyCompactAction p D hp σ) hsep
    (⊤ : Submodule ℂ U) isClosed_univ (fun _ _ _ => Submodule.mem_top)
    (Submodule.mem_top (x := u))
  exact closure_mono (fun x hx =>
    d.mem_range_frobeniusFullCompactLift_of_isOrbitFinite ν μ hP hR hD hM x hx.1) hu

/-- The range of the Frobenius lift is dense in the smooth full-section topology. -/
theorem denseRange_frobeniusSmoothLift (hM : D.coverM p = ⊤) :
    let : TopologicalSpace ↥(D.inducedSmooth p σ 0) := coverInducedSectionTopology p D σ 0
    DenseRange A := by
  intro
  have hd := d.denseRange_frobeniusFullCompactLift ν μ hP hR hD hM
  let hc := (coverInducedCompactRestrictionHomeomorph p D hp σ).symm
  have hcomp : (fun F : S => hc (B F)) = (fun F : S => A F) := by
    funext F
    change (e).symm (e (A F)) = A F
    exact (e).symm_apply_apply (A F)
  have hd' : DenseRange (fun F : S => hc (B F)) :=
    hc.surjective.denseRange.comp hd hc.continuous
  rw [hcomp] at hd'
  exact hd'

/-- Closed smooth image suffices for surjectivity of the Frobenius lift onto full sections. -/
theorem surjective_frobeniusSmoothLift_of_isClosed_range (hM : D.coverM p = ⊤)
    (hc : @IsClosed _ (coverInducedSectionTopology p D σ 0) (Set.range A)) :
    Surjective A := by
  let : TopologicalSpace ↥(D.inducedSmooth p σ 0) := coverInducedSectionTopology p D σ 0
  intro J
  change J ∈ Set.range A
  rw [← hc.closure_eq]
  exact d.denseRange_frobeniusSmoothLift ν μ hP hR hD hM J

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
