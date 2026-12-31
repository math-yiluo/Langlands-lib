import Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan
import Langlands.Endoscopy.TransferFactor.TorusTransporter
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.TransferFactor.SplittingProduct
import Langlands.Endoscopy.Weighted.ScalarCocharacterPoints
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Reductive.InnerStarWeights
import Langlands.GroupScheme.Torus.SplitCocharacterGeneration

/-! # Recognizing a conjugating isomorphism by projected coroot values -/

noncomputable section
namespace Langlands.Endoscopy.TransferFactor
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    [IsAffineHom a.cover.X.hom] (d : GaloisPinningData F K a.cover)
    (h : affinePoints a.cover (CommAlgCat.of F K))

local notation "P" => d.toSplitPinning
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "πK" => coverPoints F K a

/-- The image in the ambient torus of every conjugated coroot of the pinned cover. -/
def CorootImages (ν : d.rootIndex → cocharacterLattice ((CBC).obj a.torus)) : Prop :=
  ∀ i (t : Kˣ), πK (h * Splitting.embed d (Splitting.corootValue P i t) * h⁻¹) =
    torusPoints F K a (Weighted.ScalarPoints.atUnit F K a.torus (ν i) t)

namespace CorootImages

variable {a d h} {ν : d.rootIndex → cocharacterLattice ((CommGroupScheme.baseChange
    (algebraBaseMap F K)).obj a.torus)} (H : CorootImages a d h ν)

include H in
private theorem containment (x : rationalPoints (P).torus.toGrp) :
    h * Splitting.embed d x * h⁻¹ ∈ (scTorusPoints F K a).range := by
  let f := (MulAut.conj h).toMonoidHom.comp (Splitting.embed d)
  let S := (scTorusPoints F K a).range.comap f
  change x ∈ S
  have hmem (t : Kˣ) (lam : cocharacterLattice (P).torus) :
      CocharacterUniformizer.cocharacterPoints K (P).torus lam t ∈ S := by
    let y := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm t
    change (evalPoint y lam).toMul ∈ S
    have hspan : lam ∈ Submodule.span ℤ (Set.range (P).rootDatum.coroot) := by
      change lam ∈ (P).rootDatum.corootSpan ℤ
      rw [d.corootSpan_eq_top_of_simplyConnected a.isCover.isSimplyConnectedCover.isSimplyConnected]
      exact Submodule.mem_top
    induction hspan using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      exact exists_scTorusPoints_eq F K a _ _ (H i t)
    | zero => rw [map_zero]; exact S.one_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.mul_mem hx hy
    | smul n x _ hx => rw [map_zsmul]; exact S.zpow_mem hx n
  obtain ⟨J, _, lam, he⟩ := (P).isSplitTorus.exists_cocharacterPoints_prod
  obtain ⟨t, rfl⟩ := he x
  exact S.prod_mem (fun j _ => hmem (t j) (lam j))

include H in
/-- The projected coroot identities suffice for conjugacy of the two tori. -/
theorem conjugator [IsAlgClosed K] :
    ∃ e : (P).torus ≅ (CBC).obj a.scTorus, IsConjugatingIso d a.scInclusion h e := by
  let g := (basePoints F K a.cover).symm h
  let j := (P).inclusion ≫ (((BC).obj a.cover).innerIso g).hom
  have he (x : rationalPoints (P).torus.toGrp) :
      basePoints F K a.cover (x ≫ j.hom.hom) = h * Splitting.embed d x * h⁻¹ := by
    unfold j
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      ConjugatingIsoRoots.constantPoint_self, map_mul, map_mul, map_inv]
    simp only [g, MulEquiv.apply_symm_apply]
    rfl
  have hj := (P).isMaximalTorus.comp_iso (((BC).obj a.cover).innerIso g)
  have : Smooth a.cover.X.hom :=
    a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have hk : IsMaximalTorus (T := (CBC).obj a.scTorus) ((BC).map a.scInclusion) :=
    (maximalTorusBaseChange F K _ _ _ a.scInclusion_isMaximalTorus.1
      a.scInclusion_isMaximalTorus.2.1).mp a.scInclusion_isMaximalTorus
  obtain ⟨e, heq⟩ := torusIso_of_points_containment hk hj (fun x => by
    obtain ⟨t, ht⟩ := H.containment x
    refine ⟨(basePoints F K a.scTorus.toGrp).symm t, (basePoints F K a.cover).injective ?_⟩
    rw [he, ← ht]
    exact (Splitting.basePoints_map a.scInclusion _).trans (by rw [MulEquiv.apply_symm_apply]))
  refine ⟨e.symm, fun x => ?_⟩
  have he' : CommGroupScheme.groupHom e.inv ≫ (BC).map a.scInclusion = j := by
    rw [← heq, ← Category.assoc]
    change CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ j = j
    rw [e.inv_hom_id]
    exact Category.id_comp j
  rw [Iso.symm_hom, he']
  exact he x

variable {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus}

include H in
theorem point (he : IsConjugatingIso d a.scInclusion h e) (i : d.rootIndex) (t : Kˣ) :
    Weighted.ScalarPoints.atUnit F K a.torus
      (((P).rootDatum.coroot i ≫ e.hom) ≫ (CBC).map a.scToTorus) t =
    Weighted.ScalarPoints.atUnit F K a.torus (ν i) t := by
  have ht := H i t
  rw [← Splitting.conjugating d he, ← scTorusPoints_square] at ht
  have hT : Function.Injective (torusPoints F K a) := Splitting.target_injective a.isMaximal
  apply hT
  rw [← ht, ← Splitting.basePoints_map]
  have ha := Splitting.eval_eq a.torus (((P).rootDatum.coroot i ≫ e.hom) ≫
    (CBC).map a.scToTorus) t
  refine congrArg (torusPoints F K a) (ha.symm.trans ?_)
  rw [Splitting.eval, Splitting.corootValue]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rationalPoints.map_apply,
    Category.assoc]
  rfl

include H in
/-- The coroot pairings determine the pullback of each ambient character. -/
theorem root [Infinite K] (he : IsConjugatingIso d a.scInclusion h e)
    (j : d.rootIndex) (α : splitCharacters F K a.torus)
    (hp : ∀ i, latticePairing _ α (ν i) =
      (P).rootDatum.toLinearMap ((P).rootDatum.root j) ((P).rootDatum.coroot i)) :
    characterLattice.precompose ((CBC).map a.scToTorus) α = transportedRoot d e j := by
  apply (cancel_epi e.hom).mp
  rw [transportedRoot, e.hom_inv_id_assoc]
  apply (P).rootDatum.toLinearMap.toPerfPair.injective
  apply LinearMap.ext
  intro lam
  change (P).rootDatum.toLinearMap (e.hom ≫ ((CBC).map a.scToTorus ≫ α)) lam =
    (P).rootDatum.toLinearMap ((P).rootDatum.root j) lam
  have hspan : lam ∈ Submodule.span ℤ (Set.range (P).rootDatum.coroot) := by
    change lam ∈ (P).rootDatum.corootSpan ℤ
    rw [d.corootSpan_eq_top_of_simplyConnected a.isCover.isSimplyConnectedCover.isSimplyConnected]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    refine Eq.trans ?_ (hp i)
    have hi := Weighted.ScalarPoints.pairing_of_atUnit K
      (fun t => H.point he i (Units.map (algebraMap K K).toMonoidHom t)) α
    refine Eq.trans ?_ hi
    rw [(P).isRootDatum.1, latticePairing_apply, latticePairing_apply]
    simp only [Category.assoc]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul n x _ hx => rw [map_smul, map_smul, hx]

end CorootImages
end Langlands.Endoscopy.TransferFactor
