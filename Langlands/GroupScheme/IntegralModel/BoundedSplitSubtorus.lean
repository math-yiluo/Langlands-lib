import Langlands.GroupScheme.IntegralModel.SplitTorusBoundedPoints
import Langlands.GroupScheme.IntegralModel.SpecialTorusNeutralModel
import Langlands.GroupScheme.Torus.HenselianContainingMaximal
import Langlands.GroupScheme.Torus.StrictHenselianRelativeSplit
import Langlands.GroupScheme.IntegralModel.ResidueMaximalSplitTorus

/-! # Containment of a bounded split subtorus in a maximal split torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Geometry.Building

namespace Langlands.GroupScheme.IntegralModel

variable {k : Type u} [Field k] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation k Γ₀)
    {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "bᵥ" => Spec.algebraMap v.valuationSubring k

variable {M N : IntegralModel v.valuationSubring k G}
    [IsDiscreteValuationRing v.valuationSubring]
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)]

private theorem exists_neutralSplitClosure (inc : N.Hom M (𝟙 G))
    (hinc : IsRelativeIdentityComponent M.group inc.hom)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (s : S.toGrp ⟶ G)
    (hs : IsSplitSubtorus s)
    (hb : (characterValuationKernel v S.toGrp).map (rationalPoints.map s) ≤ M.integralPoints) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of v.valuationSubring))) (j : T.toGrp ⟶ N.group)
      (e : (CommGroupScheme.baseChange bᵥ).obj T ≅ S),
      IsSplitTorus T.toGrp ∧ IsClosedSubgroup j ∧
        N.genericTorusMap T j = CommGroupScheme.groupHom e.hom ≫ s := by
  obtain ⟨T, j, e, hT, hj, hgen⟩ :=
    SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded M v
      (fun a => (Valuation.valuationSubring.integers v).valuation_unit a) s hs.1 hs.2 hb
  let : GeometricallyConnected T.toGrp.X.hom := hT.isReductive.geometricallyConnected
  obtain ⟨j', hj'⟩ := hinc.exists_hom_lift j
  refine ⟨T, j', e, hT, hinc.isClosedSubgroup_of_comp (hj' ▸ hj), ?_⟩
  have heq := inc.genericTorusMap_comp_of_id T j'
  rw [hj'] at heq
  exact heq.symm.trans hgen

variable [HenselianLocalRing v.valuationSubring]

/-- In a smooth model of a connected reductive group, a split subtorus with integral
character-kernel points is carried into a maximal split reference torus by an integral
conjugator, provided that the reference torus also has integral character-kernel points. -/
theorem exists_integral_conj_factor_of_characterKernel (M : IntegralModel v.valuationSubring k G)
    (hM : M.IsSmooth) (hG : IsConnectedReductive G)
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (hs : IsSplitSubtorus s) (ht : IsMaximalSplitTorus t)
    (hbs : (characterValuationKernel v S.toGrp).map (rationalPoints.map s) ≤ M.integralPoints)
    (hbt : (characterValuationKernel v T.toGrp).map (rationalPoints.map t) ≤ M.integralPoints) :
    ∃ c : rationalPoints G, c ∈ M.integralPoints ∧
      ∃ φ : S ⟶ T, s ≫ (G.innerIso c).hom = CommGroupScheme.groupHom φ ≫ t := by
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : GeometricallyConnected G.X.hom := geometricallyConnected_of_connected G
  obtain ⟨H, i, hi, hH, hgc⟩ := RelativeIdentityComponent.smoothExistence _ M.group hM
  let N := M.neutralModel hM hi hH
  let inc := M.neutralInclusion hM hi hH
  let : Smooth N.group.X.hom := M.neutralModel_isSmooth hM hi hH
  let : IsAffineHom N.group.X.hom := N.affine
  let : GeometricallyConnected N.group.X.hom := hgc
  obtain ⟨S₀, s₀, es, hS₀, hs₀, hgenS⟩ := exists_neutralSplitClosure v inc hi s hs hbs
  obtain ⟨T₀, t₀, et, hT₀, ht₀, hgenT⟩ := exists_neutralSplitClosure v inc hi t ht.1 hbt
  let R := IsLocalRing.ResidueField v.valuationSubring
  let hr : Function.Surjective (algebraMap v.valuationSubring R) := IsLocalRing.residue_surjective
  let L := HenselianTorusLifting.containingMaximalData hr s₀ hS₀ hs₀
  have hL : IsSplitTorus L.torus.toGrp := L.relativeTorus.isSplitTorus_of_isSepClosed v.valuationSubring
  have hmax := L.residueMaximal.isMaximalSplitTorus (hL.baseChange (Spec.algebraMap v.valuationSubring R))
  let etG : ((CommGroupScheme.baseChange bᵥ).obj T₀).toGrp ≅ T.toGrp :=
    { hom := CommGroupScheme.groupHom et.hom
      inv := CommGroupScheme.groupHom et.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom et.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom et.inv_hom_id }
  have hmaxT : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange bᵥ).obj T₀)
      (N.genericHom t₀) := by
    change IsMaximalSplitTorus (N.genericTorusMap T₀ t₀)
    rw [hgenT]
    exact ht.iso_comp etG
  let : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap v.valuationSubring R)).obj N.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected N.group _
  let A := N.henselianSplitTorusConjugatorOfResidueGeneric hH hr hG hL hT₀ ht₀ hmax hmaxT
  let c := A.genericPoint N
  have hc : c ∈ M.integralPoints := by
    have hc' := inc.map_mem_integralPoints (A.genericPoint_mem_integralPoints N)
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hc'
  let j : (CommGroupScheme.baseChange bᵥ).obj S₀ ⟶
      (CommGroupScheme.baseChange bᵥ).obj L.torus :=
    Additive.ofMul ((GroupScheme.baseChange bᵥ).map L.subtorusHom)
  let e := (CommGroupScheme.baseChange bᵥ).mapIso A.torusIso
  refine ⟨c, hc, es.inv ≫ j ≫ e.hom ≫ et.hom, ?_⟩
  have hsub : CommGroupScheme.groupHom j ≫ N.genericTorusMap L.torus L.inclusion =
      N.genericTorusMap S₀ s₀ := by
    change (GroupScheme.baseChange bᵥ).map L.subtorusHom ≫
      ((GroupScheme.baseChange bᵥ).map L.inclusion ≫ N.genericIso.hom) =
        (GroupScheme.baseChange bᵥ).map s₀ ≫ N.genericIso.hom
    rw [← Category.assoc, ← Functor.map_comp, L.contains]
  have ha : CommGroupScheme.groupHom es.inv ≫ N.genericTorusMap S₀ s₀ = s := by
    rw [hgenS, ← Category.assoc]
    change CommGroupScheme.groupHom (es.inv ≫ es.hom) ≫ s = s
    rw [Iso.inv_hom_id]
    exact Category.id_comp s
  rw [← ha, ← hsub]
  simp only [Category.assoc]
  change CommGroupScheme.groupHom es.inv ≫ CommGroupScheme.groupHom j ≫
    (N.genericHom L.inclusion ≫ (G.innerIso (A.genericPoint N)).hom) = _
  rw [A.generic_comm N]
  change CommGroupScheme.groupHom es.inv ≫ CommGroupScheme.groupHom j ≫
    CommGroupScheme.groupHom e.hom ≫ N.genericTorusMap T₀ t₀ = _
  rw [hgenT]
  rfl

end Langlands.GroupScheme.IntegralModel
