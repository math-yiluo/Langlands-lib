import Langlands.Representation.Archimedean.CoverInducedSectionBasisTopology
import Langlands.Representation.Archimedean.CoverParabolicSectionBounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Completeness of normalized smooth induction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Filter Function Langlands.RealReductive Set _root_.Topology
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (τ : P.coverM p →* (W →L[ℂ] W)) (ν : P.ComplexDual)
  [CompactSpace ↥(R.coverMaximalCompact p)]

local notation "γ" => R.coverOneParameter p
local notation "K" => R.coverMaximalCompact p

/-- Take the limit of a Cauchy filter of normalized sections by taking the
compact-open limits of its ambient right derivative words. -/
def coverInducedSectionCauchyLimit (hτ : ∀ m v, ‖τ m v‖ = ‖v‖) :
    let : UniformSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionUniformSpace p P hp τ ν
    ∀ l : Filter ↥(P.inducedSmooth p τ ν), Cauchy l →
      {F : P.inducedSmooth p τ ν // l ≤ @nhds _ (coverInducedSectionTopology p P τ ν) F} := by
  intro u l hl
  let S := ↥(P.inducedSmooth p τ ν)
  let : TopologicalSpace S := coverInducedSectionTopology p P τ ν
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : LocallyCompactSpace E := hp.locallyCompactSpace
  let : IsUniformAddGroup S := isUniformAddGroup_coverInducedSection p P hp τ ν
  let : NeBot l := hl.1
  let J (B : Set E) (hB : IsCompact B) (w : List ↥R.lieAlgebra) :=
    coverInducedSectionRightWordOnCompact p P hp τ ν hτ hB w
  have hlimit (B : Set E) (hB : IsCompact B) (w : List ↥R.lieAlgebra) :
      ∃ q : C(B, W), Tendsto (J B hB w) l (𝓝 q) := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp hB
    exact CompleteSpace.complete (hl.map (J B hB w).uniformContinuous)
  choose q hq using hlimit
  let D (w : List ↥R.lieAlgebra) (g : E) := q {g} isCompact_singleton w ⟨g, rfl⟩
  have hpoint (B : Set E) (hB : IsCompact B) (w : List ↥R.lieAlgebra) (g : B) :
      Tendsto (fun F : S => iteratedRightDerivative γ w F.val g.val) l (𝓝 (q B hB w g)) :=
    ((continuous_eval_const g).tendsto _).comp (hq B hB w)
  have hD (w : List ↥R.lieAlgebra) (g : E) :
      Tendsto (fun F : S => iteratedRightDerivative γ w F.val g) l (𝓝 (D w g)) :=
    hpoint {g} isCompact_singleton w ⟨g, rfl⟩
  have hqD (B : Set E) (hB : IsCompact B) (w : List ↥R.lieAlgebra) :
      (q B hB w : B → W) = D w ∘ Subtype.val :=
    funext fun g => tendsto_nhds_unique (hpoint B hB w g) (hD w g.val)
  have hc (w : List ↥R.lieAlgebra) : Continuous (D w) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    obtain ⟨B, hB, hBg⟩ := exists_compact_mem_nhds g
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt hBg
    change Continuous (D w ∘ (Subtype.val : B → E))
    rw [← hqD B hB w]
    exact (q B hB w).continuous
  have hUniform (B : Set E) (hB : IsCompact B) (w : List ↥R.lieAlgebra) :
      TendstoUniformlyOn (fun F : S => iteratedRightDerivative γ w F.val) (D w) l B := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp hB
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    have h := ContinuousMap.tendsto_iff_tendstoUniformly.mp (hq B hB w)
    rw [hqD B hB w] at h
    exact h
  have hd (X : R.lieAlgebra) (w : List ↥R.lieAlgebra) (g : E) :
      HasDerivAt (fun t : ℝ => D w (g * γ X (Multiplicative.ofAdd t))) (D (X :: w) g) 0 := by
    let c (t : ℝ) := g * γ X (Multiplicative.ofAdd t)
    have hγ : Continuous (fun t : ℝ => γ X (Multiplicative.ofAdd t)) := by
      simpa only [R.coverOneParameter_apply p hp, comp_def, Pi.smul_apply', id_eq] using
        (R.continuous_coverExp p hp).comp (continuous_id.smul (continuous_const (y := X)))
    have hc' : Continuous c := continuous_const.mul hγ
    have hB := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hc'
    have hu := (hUniform (c '' Icc (-1) 1) hB (X :: w)).comp c
    have hu' := hu.mono (s' := Ioo (-1) 1) (fun t ht => ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    have hshift (F : S) (t : ℝ) :
        HasDerivAt (fun s : ℝ => iteratedRightDerivative γ w F.val (c s))
          (iteratedRightDerivative γ (X :: w) F.val (c t)) t :=
      hasDerivAt_rightCurve (γ X) ((sectionRightWord_spec p P τ F).2 X w) g t
    have h := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu'
      (Eventually.of_forall fun F t _ => hshift F t)
      (fun t _ => hD w (c t)) (x := (0 : ℝ)) (by norm_num)
    have hzero : c 0 = g := by
      change g * γ X 1 = g
      rw [map_one, mul_one]
    simpa only [Function.comp_apply, hzero] using h
  have hcov (g : E) (m : P.coverM p) (A : P.splitPart) (n : P.coverN p) :
      D [] (g * (m : E) * P.coverA p A * (n : E)) =
        Complex.exp (-(ν A + (P.rho A : ℂ))) • τ m⁻¹ (D [] g) := by
    refine tendsto_nhds_unique (hD [] (g * (m : E) * P.coverA p A * (n : E))) ?_
    exact (((τ m⁻¹).continuous.tendsto _).comp (hD [] g)).const_smul
      (Complex.exp (-(ν A + (P.rho A : ℂ)))) |>.congr fun F => (F.property.2 g m A n).symm
  let F : S := ⟨D [], ⟨⟨D, rfl, hc, hd⟩, hcov⟩⟩
  have hF := iteratedRightDerivative_eq_witness γ D (f := F.val) rfl hd
  refine ⟨F, tendsto_id'.mp ?_⟩
  apply (isEmbedding_coverInducedSectionBasisWordMap p P hp τ ν).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro v
  let w := v.map (Module.finBasis ℝ ↥R.lieAlgebra)
  have hK : IsCompact (K : Set E) := hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  have hu := tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hUniform (K : Set E) hK w)
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  change TendstoUniformly (fun (F' : S) (k : K) => iteratedRightDerivative γ w F'.val k.val)
    (fun k : K => iteratedRightDerivative γ w F.val k.val) l
  rw [hF w]
  exact hu

/-- The compact derivative uniformity is complete for norm-isometric
induction from a Banach coefficient space. -/
theorem completeSpace_coverInducedSection (hτ : ∀ m v, ‖τ m v‖ = ‖v‖) :
    let : UniformSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionUniformSpace p P hp τ ν
    CompleteSpace ↥(P.inducedSmooth p τ ν) := by
  intro
  exact ⟨fun {l} hl => ⟨(coverInducedSectionCauchyLimit p P hp τ ν hτ l hl).val,
    (coverInducedSectionCauchyLimit p P hp τ ν hτ l hl).property⟩⟩

end Langlands.Archimedean
