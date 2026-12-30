import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalCells
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicClosedChamberConjugation

/-! # Compact representatives of a generic character and their Jacquet cells -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory
open private ad_mem_rootSpace positiveRoots_conjugate_iff from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
open private ad_dagger_fixed ad_mul_eq_mul_iff from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicClosedChamberConjugation

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P B : ParabolicPair R} {U : Subgroup G} {χ : U →* ℂˣ} {g : G}

/-- A compact representative identifying the radical of a minimal pair with the
Whittaker subgroup, with nontrivial character on each simple restricted root. -/
structure GenericPosition (B : ParabolicPair R) {U : Subgroup G} (χ : U →* ℂˣ) (g : G) : Prop where
  minimal : B.IsMinimal
  compact : g ∈ R.maximalCompact
  radical : ∀ x : G, g * x * g⁻¹ ∈ U ↔ x ∈ B.nilradicalSubgroup
  continuous : Continuous (fun n : U => (χ n : ℂ))
  unitary : ∀ n, ‖(χ n : ℂ)‖ = 1
  generic : ∀ α ∈ B.simpleRestrictedRoots, ∃ X : R.lieAlgebra, (X : 𝔸) ∈ B.rootSpace α ∧
    ∃ n : U, (n : G) = g * R.exp X * g⁻¹ ∧ χ n ≠ 1

namespace GenericPosition

private theorem minimal_conjugate (h : B.IsMinimal) (k : R.maximalCompact) :
    (B.compactConjugate k).IsMinimal := by
  intro X hX hd hc
  refine ⟨R.ad (k : G)⁻¹ X, h _ (R.ad_mem_lieAlgebra_of_mem _ hX)
    (ad_dagger_fixed k⁻¹ hX hd) ?_, R.ad_ad_inv _ _⟩
  intro H hH
  apply (ad_mul_eq_mul_iff (R := R) (k : G) _ _).mp
  rw [R.ad_ad_inv]
  exact hc _ ⟨H,hH,rfl⟩

variable (h : GenericPosition B χ g)

include h in
theorem conjugate (k : R.maximalCompact) :
    GenericPosition (B.compactConjugate k) χ (g * (k : G)⁻¹) := by
  have hs : B.splitPart.map (R.ad (k : G)) = (B.compactConjugate k).splitPart := rfl
  have hp := B.parabolicSubgroup_compactConjugate k
  refine ⟨minimal_conjugate h.minimal k, R.maximalCompact.mul_mem h.compact
    (R.maximalCompact.inv_mem k.property), ?_, h.continuous, h.unitary, ?_⟩
  · intro x
    rw [← (parabolicConjugation B _ _ hp hs).1, Subgroup.mem_map_equiv]
    change _ ↔ (k : G)⁻¹ * x * (k : G) ∈ B.nilradicalSubgroup
    rw [← h.radical]
    group
  · intro α ha
    let e := (ParabolicPair.conjugateSplitEquiv B hs).symm.dualMap
    obtain ⟨β,rfl⟩ := e.surjective α
    have hb : β ∈ B.simpleRestrictedRoots := by
      refine ⟨(positiveRoots_conjugate_iff hp hs _).mp ha.1, ?_⟩
      intro γ hγ δ hδ he
      exact ha.2 (e γ) ((positiveRoots_conjugate_iff hp hs _).mpr hγ)
        (e δ) ((positiveRoots_conjugate_iff hp hs _).mpr hδ) (by rw [he,map_add])
    obtain ⟨X,hX,n,hn,hχ⟩ := h.generic β hb
    refine ⟨R.adjoint (k : G) X,?_,n,?_,hχ⟩
    · rw [R.coe_adjoint_apply,← R.ad_apply]
      exact ad_mem_rootSpace hs hX
    · rw [hn,R.exp_adjoint_apply]
      group

include h in
theorem mem_iff (n : G) : n ∈ U ↔ g⁻¹ * n * g ∈ B.nilradicalSubgroup := by
  rw [← h.radical]
  simp [mul_assoc]

variable [MeasurableSpace G]

include h in
/-- A cell on the whole Whittaker subgroup with the specified Haar measure. -/
def full (μ : Measure U) (hμ : μ.IsHaarMeasure) : JacquetCell U where
  opp := B.nilradicalSubgroup
  long := g
  domain := U
  mem_domain := h.mem_iff
  le := le_rfl
  μ := μ
  haar := hμ

theorem generic_full (h : GenericPosition P.oppositePair χ g) (μ : Measure U) (hμ : μ.IsHaarMeasure) :
    GenericCell P.oppositePair P (h.full μ hμ) χ :=
  ⟨h.minimal, ⟨⟨le_rfl,fun _ hx => hx.2.le⟩⟩, P.coverNbar_id.symm, h.compact,
    h.radical,h.continuous,h.unitary,h.generic⟩

include h in
/-- For a larger parabolic use Haar measure on the conjugated opposite radical. -/
theorem exists_cell [BorelSpace G] (s : B.StandardFace P.oppositePair)
    (hle : P.oppositePair.nilradicalSubgroup ≤ B.nilradicalSubgroup) :
    ∃ c : JacquetCell U, c.long = g ∧ GenericCell B P c χ := by
  let V := P.oppositePair.nilradicalSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom
  have he (n : G) : n ∈ V ↔ g⁻¹ * n * g ∈ P.oppositePair.nilradicalSubgroup := by
    change g⁻¹ * n * (g⁻¹)⁻¹ ∈ P.oppositePair.nilradicalSubgroup ↔ _
    rw [inv_inv]
  have hv : IsClosed (V : Set G) := by
    have eq : (V : Set G) = (fun n => g⁻¹ * n * g) ⁻¹' (P.oppositePair.nilradicalSubgroup : Set G) :=
      Set.ext he
    rw [eq]
    exact P.oppositePair.isClosed_nilradicalSubgroup.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have := R.locallyCompactSpace
  have : LocallyCompactSpace V := hv.locallyCompactSpace
  let c : JacquetCell U := ⟨P.oppositePair.nilradicalSubgroup,g,V,he,
    fun n hn => (h.mem_iff n).mpr (hle ((he n).mp hn)),Measure.haar,inferInstance⟩
  exact ⟨c,rfl,h.minimal,⟨s⟩,P.coverNbar_id.symm,h.compact,h.radical,h.continuous,h.unitary,h.generic⟩

end GenericPosition
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
