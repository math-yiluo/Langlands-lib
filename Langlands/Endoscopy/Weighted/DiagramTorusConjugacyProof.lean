import Langlands.Endoscopy.Weighted.DiagramTorusConjugacy
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Aligning the geometric tori of two twisted centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

namespace DiagramTorusConjugacy

/-- Smooth closed embeddings with the same geometric points represent the same subgroup. -/
private theorem uniqueIso {K : Type} [Field K] [IsAlgClosed K]
    {D H M : GroupScheme (Spec (CommRingCat.of K))} [Smooth D.X.hom] [Smooth H.X.hom]
    {i : D ⟶ M} {j : H ⟶ M} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (h : (rationalPoints.map i).range = (rationalPoints.map j).range) :
    ∃! q : D ≅ H, q.hom ≫ j = i := by
  have ri : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have rj : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have he := (ri.eq_iff_algClosed_points_of_smooth rj hi hj).mpr h
  have ri' : (SubgroupFunctor.range j).IsRepresentedBy i := ⟨hi.mono_overHom, he⟩
  have hq := ri'.isoOfIsRepresentedBy_hom_comp rj
  exact ⟨ri'.isoOfIsRepresentedBy rj, hq, fun _ hq' => Iso.ext (rj.hom_ext (hq'.trans hq.symm))⟩

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {M D H : GroupScheme (Spec (CommRingCat.of F))}

/-- The pullback comparison identifies the two point images of an embedding. -/
private theorem mem_range (h : D ⟶ M) (x : rationalPoints (baseChanged F K M)) :
    x ∈ (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map h)).range ↔
      baseChangeCoeffEquiv F K M x ∈ (D.affinePointsTarget h (CommAlgCat.of F K)).range := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨baseChangeCoeffEquiv F K D z, (baseChangeCoeffEquiv_map F K h z).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (baseChangeCoeffEquiv F K D).surjective z
    exact ⟨w, (baseChangeCoeffEquiv F K M).injective ((baseChangeCoeffEquiv_map F K h w).trans hz)⟩

private theorem conjugate_range (h : D ⟶ M) (f : H ⟶ M)
    (y : M.affinePoints (CommAlgCat.of F K))
    (hy : (H.affinePointsTarget f (CommAlgCat.of F K)).range =
      (D.affinePointsTarget h (CommAlgCat.of F K)).range.map (MulAut.conj y).toMonoidHom) :
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    (rationalPoints.map (B.map h ≫
      ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm y)).hom)).range =
        (rationalPoints.map (B.map f)).range := by
  intro B
  rw [rationalPoints_range_comp_innerIso]
  ext x
  rw [Subgroup.mem_map_equiv, mem_range h, mem_range f, hy, Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

end DiagramTorusConjugacy

open DiagramTorusConjugacy

/-- Restrict conjugation to the geometric subgroups, then adjust it to match the tori. -/
theorem diagramTorusConjugacy : DiagramTorusConjugacyStatement := by
  intro F K _ _ _ _ _ M D _ g n h f hD hh hf A N B y hy
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Smooth D.X.hom := hD.smooth
  have : Smooth (baseChanged F K D).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd D.X.hom (algebraBaseMap F K)))
  have hn := n.pin.toSplitPinning.isConnectedReductive
  have : Smooth (baseChanged F K n.group).X.hom := hn.smooth
  have : IsAffineHom (baseChanged F K n.group).X.hom := hn.isAffineHom
  have : ConnectedSpace (baseChanged F K n.group).X.left := hn.connectedSpace
  let u := (baseChangeCoeffEquiv F K M).symm y
  have hu := uniqueIso ((hh.baseChange (algebraBaseMap F K)).comp_iso
    ((baseChanged F K M).innerIso u)) (hf.baseChange (algebraBaseMap F K)) (conjugate_range h f y hy)
  refine ⟨hu, ?_⟩
  obtain ⟨q, hq⟩ := hu.exists
  intro j hj
  obtain ⟨p, d, hd⟩ := maximalTorusConjugacy K (baseChanged F K n.group)
    g.pin.toSplitPinning.torus n.pin.toSplitPinning.torus (j ≫ q.hom)
    n.pin.toSplitPinning.inclusion (hj.comp_iso q) n.pin.toSplitPinning.isMaximalTorus
  have hp : baseChangeCoeffEquiv F K M (p ≫ (B.map f).hom.hom) ∈
      N.map (MulAut.conj y).toMonoidHom := by
    rw [← hy]
    exact ⟨baseChangeCoeffEquiv F K n.group p, (baseChangeCoeffEquiv_map F K f p).symm⟩
  obtain ⟨a, ha, he⟩ := hp
  refine ⟨(cocharacterLattice.congr d).toIntLinearEquiv, d, fun _ => rfl, a, ha, ?_⟩
  have hm : (p ≫ (B.map f).hom.hom) * u = (baseChangeCoeffEquiv F K M).symm (y * a) := by
    change y * a * y⁻¹ = baseChangeCoeffEquiv F K M (p ≫ (B.map f).hom.hom) at he
    apply (baseChangeCoeffEquiv F K M).injective
    simp only [map_mul, u, MulEquiv.apply_symm_apply, ← he, inv_mul_cancel_right]
  rw [← Category.assoc, ← hd, Category.assoc, innerIso_hom_comp, ← Category.assoc,
    Category.assoc j q.hom, hq, Category.assoc, Category.assoc, ← innerIso_mul_hom, hm,
    Category.assoc]

end Langlands.Endoscopy.Weighted
