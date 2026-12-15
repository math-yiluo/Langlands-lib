import Langlands.Representation.RealReductive.CayleyLeviSeries
import Langlands.Representation.RealReductive.BasicImaginaryTemperedProof
import Langlands.Representation.RealReductive.ConnectedLimitRegularCharacter
import Langlands.Representation.RealReductive.InducedCartanSplitSupport
import Langlands.Representation.RealReductive.CartanConjugationSections
import Langlands.Representation.RealReductive.SchmidCompactCartanCancellation
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof

/-! # Characters of adjacent limits and of induction from the Cayley Levi -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] [BorelSpace G]

namespace ParabolicPair
variable (Q : ParabolicPair R)

omit [MeasurableSpace G] [BorelSpace G] in
/-- The almost everywhere support condition of the induction formula extends to
all regular Cartan points of insufficient split dimension. -/
theorem hasCartanSplitDimensionSupport_of_ae (hR : R.IsConnectedRealPoints)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hc : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)})
    (ha : ∀ᵐ g : R.zeroGroup ∂μ, R.IsRegular (g : G) →
      (∀ x : G, x * (g : G) * x⁻¹ ∉ Q.leviSubgroup) → Θ g = 0) :
    Q.HasCartanSplitDimensionSupport Θ := by
  intro t ht hdim g hg hr
  let V := R.cartanRegularConjugates t
  have ho := R.isOpen_cartanRegularConjugates hR ht.1
  have hreg : V ⊆ {y : R.zeroGroup | R.IsRegular (y : G)} := by
    rintro _ ⟨x,s,hs,rfl⟩
    simpa only [Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      (R.isRegular_conjugate_iff (x : G)⁻¹ (s : G)).mpr hs
  have he : Θ =ᵐ[μ.restrict V] fun _ => (0 : ℂ) := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [ha] with y hy hyV
    apply hy (hreg hyV)
    obtain ⟨x,s,hs,rfl⟩ := hyV
    intro z hz
    apply hdim.not_ge
    apply Q.finrank_splitPart_le_of_conj_mem_leviSubgroup ht s.property hs (x := z * (x : G)⁻¹)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc] using hz
  exact Measure.eqOn_open_of_ae_eq he ho (hc.mono hreg) continuousOn_const
    (show g ∈ V from ⟨1,⟨g,hg⟩,hr,by simp⟩)

set_option maxHeartbeats 1200000 in
theorem exists_regularCharacter_basic_zero_of_fullSlice (hR : R.IsConnectedRealPoints)
    (h₀ : R.zeroGroup = ⊤) {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
    (hd : Q.IsBasicData δ 0) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ := by
  have hχ : HasSplitCharacter R (Q.normalizedInduction δ 0) (1 : R.splitComponent →* ℂˣ)⁻¹ := by
    intro a x
    rw [R.splitComponent_coe_eq_one h₀ (connectedRealPointsInnerType 𝔸 G R hR) a, map_one]
    simp
  obtain ⟨_,_,_,_,_,_,_,_,hΘ⟩ := Q.exists_temperedRegularCharacterSum hR
    (basicImaginaryTempered R) harishChandraRegularCharacter δ 0 hd (fun _ _ => rfl)
    1 continuous_const μ hχ
  exact ⟨_,hΘ⟩

end ParabolicPair
namespace RealReductiveGroup
variable [ConnectedSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
theorem IsLimitOfDiscreteSeries.exists_regularCharacter_of_nondegenerate
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
    {δ : HilbertRepresentation.{v,w} G} (hl : R.IsLimitOfDiscreteSeries t lam Δ δ)
    (hn : R.IsNondegenerateParameter t lam Δ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) δ 1 μ Θ := by
  have hAdm := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hl
  apply hl.exists_regularCharacterFunction μ
  exact (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := δ.toFrechet) hAdm
    (isHarishChandraModuleOf_harishChandra R δ.toFrechet)).mpr
      (connectedNondegenerateLimitIrreducible 𝔸 G R t lam Δ δ hl hn)
namespace RealCartanRootTriple
attribute [local instance] wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra}
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "Z" => rankOneRootKernel α
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => P.wallLeviExtension hh ht Q hQ

/-- On the compact Cartan both sides vanish. On the split Cartan compare the
values in the positive tubes based at all rank-one walls for the real root. -/
def HasAdjacentWallValues (Θ Θ₁ Θ₂ : R.zeroGroup → ℂ) : Prop :=
  (∀ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup k → R.IsRegular (g : G) →
    Θ g = 0 ∧ Θ₁ g + Θ₂ g = 0) ∧
  ∀ b : R.cartanSubgroup h, IsRankOneCartanWall α b →
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      let x : R.zeroGroup := P.wallCartanPoint hh ht b (P.splitWallChart (z,t))
      Θ x = Θ₁ x + Θ₂ x

omit [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G] in
private theorem localDensity_one (h₀ : R.zeroGroup = ⊤)
    {π : HilbertRepresentation.{v,w} G} {μ : Measure R.zeroGroup} {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ) :
    IsLocalRegularTraceDensity (R := R) π 1 μ (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  let e := R.fullSliceEquiv h₀
  refine ⟨hΘ.1.comp e.symm.continuous.continuousOn (fun _ h => h), fun x hx => ?_⟩
  refine ⟨⟨R.regularSet, R.isOpen_regularSet⟩,hx,Set.Subset.rfl,fun f _ => ?_⟩
  exact ⟨hΘ.2.1 f.val f.property, hΘ.2.2 f.val f.property⟩

variable {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
    (hd : Q.IsBasicData δ 0) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
    (hirr : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {δ₁ δ₂ : HilbertRepresentation.{v,w} G}

include hd hirr hg hα in
set_option maxHeartbeats 3200000 in
theorem hasAdjacentWallValues_of_wallLeviSeries [Fintype (M ⧸ U)]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hseries : P.IsWallLeviSeries hh ht Q hQ μM S β lam δ)
    {Θ Θ₁ Θ₂ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ)
    (hΘ₁ : IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁)
    (hΘ₂ : IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂) :
    P.HasAdjacentWallValues hh ht Θ Θ₁ Θ₂ := by
  let := R.t2Space
  let := R.secondCountableTopology
  have hI := R.isInnerType_of_connectedSpace
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hχ : ∀ (a : R.splitComponent) (x : (Q.normalizedInduction δ 0).Space),
      (Q.normalizedInduction δ 0).action (a : G) x =
        (↑(((1 : R.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • x := by
    intro a x
    rw [R.splitComponent_coe_eq_one h₀ hI a, map_one]
    simp
  constructor
  · have hIM := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
    obtain ⟨Θδ,hδ⟩ := exists_regularCharacter_of_discreteSeries_fullSlice hIM
      Q.zeroLevi_zeroGroup_eq_top μM hirr
    have hs := Q.hasCartanSplitDimensionSupport_of_ae hR μ hΘ.1
      (inducedCartanCharacter R hR Q δ 0 hd μM inferInstance 1 Θδ hδ 1 hχ μ inferInstance Θ hΘ).1
    have hbot : (k).toSubmodule ⊓ R.pSpace = ⊥ :=
      eq_bot_iff.mpr fun X hX => Submodule.disjoint_def.mp
        R.isCompl_realKAlgebra_pSpace.disjoint X (ht.2 hX.1) hX.2
    have hdim : Module.finrank ℝ ↥((k).toSubmodule ⊓ R.pSpace) < Module.finrank ℝ Q.splitPart := by
      rw [hbot, finrank_bot]
      apply Nat.pos_of_ne_zero
      intro he
      have hx : ((P.coroot : R.lieAlgebra) : 𝔸) ∈ Q.splitPart := (P.corootInSplitPart Q hQ).property
      rw [Submodule.finrank_eq_zero.mp he, Submodule.mem_bot] at hx
      have hz : P.coroot = 0 := Subtype.ext (Subtype.ext hx)
      simpa [hz] using P.coroot_value
    intro g hg hr
    exact ⟨hs k ht.isThetaStableCartan hdim g
      (R.mem_cartanSubgroup.mpr (R.mem_compactCartanSubgroup.mp hg).2) hr,
      R.hasVanishingCompactCartanSum_of_single_root_flip k ht S β hβ hn h₁.2.2.1 h₂.2.2.1 lam
        (h₁.compactCartanCharacter hΘ₁) (h₂.compactCartanCharacter hΘ₂) g hg hr⟩
  · intro b hb
    let : Finite (R.compactWeylGroup k) := R.finite_compactWeylGroup (compactCartanExponential R) ht
    let : Fintype (R.compactWeylGroup k) := Fintype.ofFinite _
    let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
    let : LocallyCompactSpace (R.cartanSubgroup h) := (R.isClosed_cartanSubgroup h).locallyCompactSpace
    exact P.inducedCharacter_eq_adjacent_of_wallLeviSeries hh hα ht Q hQ hg hb hd μM hirr
      hχ μ hΘ Measure.haar hR hβ hn h₁ h₂ (localDensity_one h₀ hΘ₁) (localDensity_one h₀ hΘ₂) hseries

include hg hα in
set_option maxHeartbeats 2200000 in
theorem exists_wallLeviSeries_with_adjacent_characters [Fintype (M ⧸ U)]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hn₁ : R.IsNondegenerateParameter k lam Δ₁) (hn₂ : R.IsNondegenerateParameter k lam Δ₂)
    (hr : ∀ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ → γ (P.inverseCayleyNormal hh.1) = 0 →
      R.rootPairing k lam γ ≠ 0) :
    ∃ (δ : HilbertRepresentation.{v,i} M) (Θ Θ₁ Θ₂ : R.zeroGroup → ℂ),
      P.IsWallLeviSeries hh ht Q hQ μM S β lam δ ∧ Q.IsBasicData δ 0 ∧
      Q.zeroLevi.IsIrreducibleDiscreteSeries δ ∧
      IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ ∧
      IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁ ∧
      IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂ ∧ P.HasAdjacentWallValues hh ht Θ Θ₁ Θ₂ := by
  obtain ⟨δ,hseries,hd,hirr⟩ := P.exists_wallLeviSeries.{u,v,i} hh hα ht Q hQ h₁.2.2.1 hg μM
    hβ hn h₂.2.2.1 h₁.2.1 h₁.2.2.2.1 hr
  obtain ⟨Θ,hΘ⟩ := Q.exists_regularCharacter_basic_zero_of_fullSlice hR
    (R.zeroGroup_eq_top_of_isCompactCartan ht) hd μ
  obtain ⟨Θ₁,hΘ₁⟩ := h₁.exists_regularCharacter_of_nondegenerate hn₁ μ
  obtain ⟨Θ₂,hΘ₂⟩ := h₂.exists_regularCharacter_of_nondegenerate hn₂ μ
  exact ⟨δ,Θ,Θ₁,Θ₂,hseries,hd,hirr,hΘ,hΘ₁,hΘ₂,
    P.hasAdjacentWallValues_of_wallLeviSeries hh hα ht Q hQ hg hd μM hirr μ
      hR hβ hn h₁ h₂ hseries hΘ hΘ₁ hΘ₂⟩

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
