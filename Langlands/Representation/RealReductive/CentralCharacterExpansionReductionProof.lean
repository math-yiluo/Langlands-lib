import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.CentralCharacterExpansionReductionStatement
import Langlands.Representation.RealReductive.GKCompositionClassProof
import Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter
import Langlands.Representation.RealReductive.BasicCentralCharacterProof
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.InnerTypeProof
import Langlands.Representation.RealReductive.HilbertSplitGrowth
import Langlands.Representation.RealReductive.ZeroGroupCentre
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Algebra.CentralLieProjection

/-! # Central characters in integral expansions by basic representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.VirtualRepresentation GKModule grothendieckGroup
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace CentralExpansion

private def CompactScalar (X : GKModule.{u,v,w} R) (ω : Subgroup.center G →* ℂˣ) : Prop :=
  ∀ (z : Subgroup.center G) (hz : z.val ∈ R.maximalCompact) (x : X.Space),
    X.compactAction ⟨z.val, hz⟩ x = (ω z : ℂ) • x

private theorem compactScalar_equiv {X Y : GKModule.{u,v,w} R} (e : X.IsEquivalent Y)
    {ω : Subgroup.center G →* ℂˣ} (h : CompactScalar Y ω) : CompactScalar X ω := by
  obtain ⟨f, hf⟩ := e
  intro z hz x
  apply f.injective
  rw [map_smul]
  exact (hf.1 _ _).trans (h z hz _)

private theorem compactScalar_subquotient {X : GKModule.{u,v,w} R}
    {ω : Subgroup.center G →* ℂˣ} (h : CompactScalar X ω) (U V : X.StableLattice) :
    CompactScalar (X.subquotient U V) ω := by
  intro z hz x
  let S := U.val.comap V.val.subtype
  obtain ⟨y, rfl⟩ := S.mkQ_surjective x
  have hy : (X.ofStable V).compactAction ⟨z.val, hz⟩ y = (ω z : ℂ) • y :=
    Subtype.ext (h z hz _)
  exact (congrArg S.mkQ hy).trans (map_smul S.mkQ _ _)

private theorem compactScalar_of_hilbert {X : GKModule.{u,v,w} R}
    {π : HilbertRepresentation.{v,w} G} {ω : Subgroup.center G →* ℂˣ}
    (hX : X.IsOfHilbertRepresentation π)
    (hω : HasCentralCharacter R (linearRepresentation π.action) ω) : CompactScalar X ω := by
  obtain ⟨ρ, d, h, e⟩ := hX
  apply compactScalar_equiv e
  intro z hz x
  exact Subtype.ext ((h.1 ⟨z.val, hz⟩ x).trans (hω z x.val))

private def Agrees (R : RealReductiveGroup 𝔸 G) (ω ω' : Subgroup.center G →* ℂˣ) : Prop :=
  ∀ z : Subgroup.center G, z.val ∈ R.maximalCompact → ω z = ω' z

private theorem agrees_iff {X : GKModule.{u,v,w} R} (hn : Nontrivial X.Space)
    {ω ω' : Subgroup.center G →* ℂˣ} (h : CompactScalar X ω') :
    CompactScalar X ω ↔ Agrees R ω ω' := by
  refine ⟨fun h' z hz => ?_, fun ha z hz x => by rw [ha z hz]; exact h z hz x⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
  exact Units.ext (smul_left_injective ℂ hx ((h' z hz x).symm.trans (h z hz x)))

open Classical in
private theorem exists_projection (R : RealReductiveGroup 𝔸 G) (ω : Subgroup.center G →* ℂˣ) :
    ∃ Θ : grothendieckGroup.{u,v,w} R →+ grothendieckGroup.{u,v,w} R,
      ∀ (X : FiniteLengthHarishChandraModule.{u,v,w} R) (ω' : Subgroup.center G →* ℂˣ),
        CompactScalar X.val ω' → Θ (ofObject R X) = if Agrees R ω ω' then ofObject R X else 0 := by
  let p := fun X : GKModule.{u,v,w} R => X.IsAdmissible ∧ X.HasFiniteLength ∧ CompactScalar X ω
  have hp : ∀ X Y : GKModule.{u,v,w} R, X.IsEquivalent Y → p Y → p X := by
    rintro X Y ⟨f, hf⟩ ⟨ha, hl, hc⟩
    exact ⟨ha.of_injective (f.toLinearMap.intertwiningMap_of_isIntertwiningMap
      X.compactAction Y.compactAction hf.1) f.injective,
      hl.of_injective f.toLinearMap hf f.injective, compactScalar_equiv ⟨f, hf⟩ hc⟩
  let τ := fun X : GKModule.{u,v,w} R =>
    if h : p X then ofObject R ⟨X, h.1, h.2.1⟩ else 0
  have hτ : ∀ X Y : GKModule.{u,v,w} R, X.IsEquivalent Y → τ X = τ Y := by
    intro X Y e
    unfold τ
    by_cases h : p X
    · rw [dite_eq_left h, dite_eq_left (hp Y X e.symm h)]
      exact ofObject_congr e
    · rw [dite_eq_right h, dite_eq_right (mt (hp X Y e) h)]
  obtain ⟨Θ, hΘ⟩ := exists_addMonoidHom_factorSum τ hτ
  refine ⟨Θ, fun X ω' hc => ?_⟩
  obtain ⟨s, hs, ht⟩ := gkCompositionSeries X.val.compactAction X.val.lieAction
    X.prop.2.1 X.prop.2.2 ⊥ ⊤ bot_le
  obtain ⟨hf, hi, he⟩ := gkCompositionClass R X s hs ht
  rw [hΘ X s hs ht, he]
  unfold factorSum
  split
  next ha =>
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (agrees_iff (hi i).1 (compactScalar_subquotient hc _ _)).mpr ha
    exact dite_eq_left (show p _ from ⟨(hf i).1, (hf i).2, h⟩)
  next ha =>
    refine Finset.sum_eq_zero fun i _ => ?_
    exact dite_eq_right (fun h => ha ((agrees_iff (hi i).1 (compactScalar_subquotient hc _ _)).mp h.2.2))

open Langlands.Algebra UniversalEnvelopingAlgebra

private theorem split_value {X : GKModule.{u,v,w} R} {π : HilbertRepresentation.{v,w} G}
    {ω : Subgroup.center G →* ℂˣ} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hn : Nontrivial X.Space) (hX : X.IsOfHilbertRepresentation π)
    (hξ : X.HasInfinitesimalCharacter ξ)
    (hω : HasCentralCharacter R (linearRepresentation π.action) ω)
    (z : Subgroup.center G) (T : R.lieAlgebra) (hT : R.exp T = z.val)
    (hc : ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] T) ∈ R.envelopingCenter) :
    (ω z : ℂ) = Complex.exp (ξ ⟨_, hc⟩) := by
  obtain ⟨ρ, d, h, e, he⟩ := hX
  let Z : R.envelopingCenter := ⟨_, hc⟩
  have hsc : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] T) =
      algebraMap ℂ (Module.End ℂ X.Space) (ξ Z) := by
    have H := hξ Z
    change envelopingAction _ (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] T)) = _ at H
    rwa [envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply] at H
  have hd : ∀ w, d ((1 : ℂ) ⊗ₜ[ℝ] T) w = ξ Z • w := by
    intro w
    obtain ⟨x, rfl⟩ := e.surjective w
    have H := he.2 ((1 : ℂ) ⊗ₜ[ℝ] T) x
    rw [hsc] at H
    exact H.symm.trans (map_smul e (ξ Z) x)
  obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
  let y : harishChandraSpace R π.toFrechet := e x
  have hy : (y.val : π.Space) ≠ 0 := fun h0 => hx (e.map_eq_zero_iff.mp (Subtype.ext h0))
  have H := SplitGrowth.action_exp_smul_eq_of_scalar (π := π) h T (ξ Z) hd y 1
  rw [one_smul, hT, Complex.ofReal_one, one_mul] at H
  exact smul_left_injective ℂ hy ((hω z y.val).symm.trans H)

private theorem character_eq (hR : R.IsInnerType) {X Y : GKModule.{u,v,w} R}
    {π σ : HilbertRepresentation.{v,w} G} {ω ω' : Subgroup.center G →* ℂˣ}
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hn : Nontrivial X.Space) (hX : X.IsOfHilbertRepresentation π)
    (hξ : X.HasInfinitesimalCharacter ξ) (hω : HasCentralCharacter R (linearRepresentation π.action) ω)
    (hn' : Nontrivial Y.Space) (hY : Y.IsOfHilbertRepresentation σ)
    (hξ' : Y.HasInfinitesimalCharacter ξ)
    (hω' : HasCentralCharacter R (linearRepresentation σ.action) ω')
    (ha : Agrees R ω ω') : ω = ω' := by
  have hs : ∀ z : Subgroup.center G, z.val ∈ R.splitComponent → ω z = ω' z := by
    intro z hz
    obtain ⟨T, ht, hT⟩ := R.mem_splitComponent.mp hz
    have hc : ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] T) ∈ R.envelopingCenter :=
      LieCasimir.ι_mem_center_of_lie_eq_zero _ (IsPositiveAdjointForm.lie_one_tmul_of_mem_center
        (show T ∈ LieAlgebra.center ℝ R.lieAlgebra from ht.2))
    exact Units.ext ((split_value hn hX hξ hω z T hT hc).trans
      (split_value hn' hY hξ' hω' z T hT hc).symm)
  apply MonoidHom.ext
  intro z
  let a := R.splitProjection hR z.val
  let m := R.zeroProjection hR z.val
  have he : m.val * a.val = z.val := R.zeroProjection_mul_splitProjection hR z.val
  have hc : a.val ∈ Subgroup.center G := R.splitComponent_le_center hR a.prop
  have hm : m.val ∈ Subgroup.center G := by
    rw [← mul_inv_cancel_right m.val a.val, he]
    exact Subgroup.mul_mem _ z.prop (Subgroup.inv_mem _ hc)
  have hma : (⟨m.val, hm⟩ : Subgroup.center G) * ⟨a.val, hc⟩ = z := Subtype.ext he
  have hmk := R.mem_maximalCompact_of_mem_center hR hm m.prop
  exact (congrArg ω hma).symm.trans (by
    rw [map_mul, ha ⟨m.val, hm⟩ hmk, hs ⟨a.val, hc⟩ a.prop, ← map_mul, hma])

private theorem basic_character (hR : R.IsInnerType) {P : ParabolicPair R}
    {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (h : P.IsBasicData δ ν) : ∃ ω : Subgroup.center G →* ℂˣ,
      HasCentralCharacter R (linearRepresentation (P.normalizedInduction δ ν).action) ω := by
  obtain ⟨ωδ, hδ⟩ := h.exists_centralCharacter
  obtain ⟨ω, _, hω, _⟩ := (basicCentralCharacter R hR P).2.2 δ ν ωδ hδ
  exact ⟨ω, hω⟩

private theorem exists_module {π : HilbertRepresentation.{v,w} G} (hirr : π.IsIrreducible)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) :
    ∃ X : FiniteLengthHarishChandraModule.{u,v,w} R,
      X.val.IsOfHilbertRepresentation π ∧ X.val.IsIrreducible := by
  obtain ⟨ρ, d, h⟩ := harishChandraModuleExists 𝔸 G R π.toFrechet
  let X := GKModule.ofRepresentation π.toFrechet ρ d h
  have hi : X.IsIrreducible := isIrreducibleGKModule_of_isHarishChandraModuleOf hadm hirr h
  exact ⟨⟨X, isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h,
    hasFiniteLength_of_isIrreducible hi⟩, ⟨ρ, d, h, isEquivalent_refl X⟩, hi⟩

end CentralExpansion

open CentralExpansion

/-- Selection by the compact central action, with the split character determined by the
infinitesimal character. -/
theorem centralCharacterExpansionReduction (R : RealReductiveGroup 𝔸 G) :
    CentralCharacterExpansionReductionStatement.{u,v,w} R := by
  classical
  intro hgen hconn ω π hirr hadm hω
  have hR := innerType.2.2 𝔸 G R hconn
  obtain ⟨X, hX, hi⟩ := exists_module hirr hadm
  obtain ⟨ξ, n, a, Y, hξ, hY, he⟩ := (hgen hconn).2 X hi
  choose P δ ν hb hr using fun j => (hY j).1
  choose ω' hω' using fun j => basic_character hR (hb j).1
  obtain ⟨Θ, hΘ⟩ := exists_projection.{u,v,max v w} R ω
  have hl : Θ (ofObject R X) = ofObject R X := by
    rw [hΘ X ω (compactScalar_of_hilbert hX hω), ite_eq_left (show Agrees R ω ω from fun _ _ => rfl)]
  let p := fun j => Agrees R ω (ω' j) ∧ Nontrivial (Y j).val.Space
  have hm (j : Fin n) : Θ (ofObject R (Y j)) = if Agrees R ω (ω' j) then ofObject R (Y j) else 0 :=
    hΘ (Y j) (ω' j) (compactScalar_of_hilbert (hr j) (hω' j))
  have he' : ofObject R X = ∑ j : Subtype p, a j.val • ofObject R (Y j.val) := by
    have H := congrArg Θ he
    rw [hl, map_sum, ← Fintype.sum_subtype_add_sum_subtype p] at H
    refine H.trans ?_
    have hz : (∑ j : {i // ¬p i}, Θ (a j.val • ofObject R (Y j.val))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, hm]
      split
      next ha =>
        have : Subsingleton (Y j.val).val.Space := not_nontrivial_iff_subsingleton.mp
          (fun hn => j.prop ⟨ha, hn⟩)
        rw [ofObject_eq_zero_of_subsingleton, smul_zero]
      next => exact smul_zero _
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hm, ite_eq_left j.prop.1]
  let e := (Fintype.equivFin (Subtype p)).symm
  let i := fun j => (e j).val
  refine ⟨_, fun j => a (i j), fun j => P (i j), fun j => δ (i j), fun j => ν (i j),
    ξ, X, fun j => Y (i j), hX, hξ, ?_, ?_⟩
  · intro j
    refine ⟨(hb (i j)).1, hr (i j), (hY (i j)).2, ?_⟩
    have H := character_eq hR hi.1 hX hξ hω (e j).prop.2 (hr (i j)) (hY (i j)).2
      (hω' (i j)) (e j).prop.1
    exact Eq.mpr (congrArg (HasCentralCharacter R (linearRepresentation
      ((P (i j)).normalizedInduction (δ (i j)) (ν (i j))).action)) H) (hω' (i j))
  · exact he'.trans (Fintype.sum_equiv e _ _ fun _ => rfl).symm

end Langlands.RealReductive
