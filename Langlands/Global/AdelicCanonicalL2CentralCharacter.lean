import Langlands.Analysis.EndomorphismPowerBound
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Representation.Unitary.SelfAdjointCommutant
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # Central characters of closed irreducible canonical adelic summands -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Global

open Langlands.GroupScheme RestrictionSplitCentre
open Langlands.TraceFormula.IsotypicTrace

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "Gₐ" => AdelicGroupPoints F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Zₐ" => Subgroup.center Gₐ
local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- A continuous character of the adelic centre acting on a canonical closed summand. -/
structure CanonicalL2CentralCharacter (V : Submodule ℂ H) where
  character : Zₐ →ₜ* ℂˣ
  acts (z : Zₐ) (v : H) (hv : v ∈ V) : R (z : Gₐ) v = (character z : ℂ) • v
  trivial_on_quotient_subgroup (z : Zₐ) (hz : (z : Gₐ) ∈ canonicalRationalSubgroup F G) :
    character z = 1

set_option maxHeartbeats 600000 in
private theorem canonicalL2RightAction_central_quotient_subgroup
    (z : Zₐ) (hz : (z : Gₐ) ∈ canonicalRationalSubgroup F G) (v : H) :
    R (z : Gₐ) v = v := by
  let Γ := canonicalRationalSubgroup F G
  have htranslate (q : LeftCosetSpace Γ) :
      LeftCosetSpace.rightTranslate Γ (z : Gₐ) q = q := by
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    rw [LeftCosetSpace.rightTranslate_mk, Subgroup.mem_center_iff.mp z.property x]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨z, hz⟩ x
  apply Lp.ext
  refine (coeFn_rationalQuotientL2RightTranslate F G _
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) (z : Gₐ) v).trans ?_
  exact Filter.Eventually.of_forall fun q => congrArg (v : LeftCosetSpace Γ → ℂ) (htranslate q)

set_option maxHeartbeats 1200000 in
/-- A closed irreducible subrepresentation of the canonical quotient has a central character. -/
theorem nonempty_canonicalL2CentralCharacter (V : Submodule ℂ H)
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation R V) :
    Nonempty (CanonicalL2CentralCharacter hG V) := by
  classical
  obtain ⟨w, hwV, hw⟩ := (Submodule.ne_bot_iff V).mp hV.2.1
  let wV : V := ⟨w, hwV⟩
  let : Nontrivial V := ⟨⟨wV, 0, fun h => hw (congrArg Subtype.val h)⟩⟩
  let : CompleteSpace V := hV.1.completeSpace_coe
  let π := restrictAction (canonicalL2BoundedRightAction hG) V hV.2.2.1
  have hinner : ∀ g (v v' : V), inner ℂ (π g v) (π g v') = inner ℂ v v' :=
    restrictAction_inner (canonicalL2BoundedRightAction hG) V hV.2.2.1
      (inner_canonicalL2RightAction hG)
  have hstar : ∀ a ∈ Set.range π, star a ∈ Set.range π := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, by rw [ContinuousLinearMap.star_eq_adjoint, adjoint_eq_inv π hinner]⟩
  have hirr (W : Submodule ℂ V) (hc : IsClosed (W : Set V))
      (hi : ∀ a ∈ Set.range π, ∀ v ∈ W, a v ∈ W) : W = ⊥ ∨ W = ⊤ :=
    restrictAction_irreducible (canonicalL2BoundedRightAction hG) V hV.2.2.1
      hV.2.2.2 W hc (fun g => hi (π g) ⟨g, rfl⟩)
  have hscalar (z : Zₐ) : ∃ c : ℂ, ∀ v ∈ V, R (z : Gₐ) v = c • v := by
    obtain ⟨c, hc⟩ := Langlands.Analysis.exists_eq_scalar_of_commute_of_star_mem
      (Set.range π) hstar hirr (π (z : Gₐ)) (by
        rintro _ ⟨g, rfl⟩
        exact (Commute.symm (Subgroup.mem_center_iff.mp z.property g)).map π)
    refine ⟨c, fun v hv => ?_⟩
    exact congrArg (fun f : V →L[ℂ] V => (f ⟨v, hv⟩ : H)) hc
  obtain ⟨χ, hχ⟩ := Langlands.EndomorphismBound.exists_character_of_forall_eigen
    (MonoidHom.comp R (Subgroup.center Gₐ).subtype) hw (fun z => by
      obtain ⟨c, hc⟩ := hscalar z
      exact ⟨c, hc w hwV⟩)
  have hχw (z : Zₐ) : R (z : Gₐ) w = (χ z : ℂ) • w := hχ z
  have hχContinuous : Continuous χ := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    let ell := innerSL ℂ w
    have hell : ell w ≠ 0 := inner_self_ne_zero.mpr hw
    refine ((ell.continuous.comp ((continuous_canonicalL2RightAction_orbit hG w).comp
      continuous_subtype_val)).div_const (ell w)).congr ?_
    intro z
    change ell (R (z : Gₐ) w) / ell w = (χ z : ℂ)
    rw [hχw, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hell]
  refine ⟨⟨⟨χ, hχContinuous⟩, ?_, ?_⟩⟩
  · intro z v hv
    obtain ⟨c, hc⟩ := hscalar z
    have hcz : c = (χ z : ℂ) := smul_left_injective ℂ hw ((hc w hwV).symm.trans (hχw z))
    exact hcz ▸ hc v hv
  · intro z hz
    apply Units.ext
    exact smul_left_injective ℂ hw ((hχw z).symm.trans
      ((canonicalL2RightAction_central_quotient_subgroup hG z hz w).trans (one_smul ℂ w).symm))
