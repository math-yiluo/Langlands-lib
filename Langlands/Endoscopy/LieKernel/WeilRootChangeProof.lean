import Langlands.Endoscopy.LieKernel.RootSplitting
import Langlands.Endoscopy.LieKernel.RootProduct

/-! # Change of the Lie algebra Weil index by symmetric root orbits -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis TransferFactor RootWeil PairingCentroid Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

private theorem toral_lift {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {x y : Space G} (hi : IsMaximalTorus i)
    (hZ : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i) (hy : ⁅x, y⁆ = 0) :
    ∃ t : lieKernel T.toGrp F, Lie.targetMap i F t = y.toMul := by
  have : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  obtain ⟨v, hv⟩ := (RegularCartan.mem_range_iff_lie_eq_zero x i hZ y).mpr hy
  exact ⟨v.toMul, congrArg Additive.toMul hv⟩

/-- Change of Weil index for two intertwined invariant pairings at a regular point. -/
theorem weilRootChange : WeilRootChangeStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ G _ _ hG ψ ψ' P Q τ hτ x hx
  constructor
  · obtain ⟨T, i, hi, hZ⟩ := hx.2
    obtain ⟨t, ht⟩ := toral_lift hi hZ (lie_self x)
    exact ⟨⟨T, i, hi, hZ, hx, t, ht⟩⟩
  intro X
  obtain ⟨t', ht'⟩ := toral_lift (y := τ x) X.maximal X.represents
    (apply_mem_cartan hG P.dg hτ x)
  have : IsGalois F K := IsAlgClosure.isGalois F K
  have : Smooth G.X.hom := hG.smooth
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) X.T X.maximal.1
  have hiK := (maximalTorusBaseChange F K G X.T X.i X.maximal.1 X.maximal.2.1).1 X.maximal
  have : IsAffineHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj X.T).toGrp.X.hom :=
    hiK.2.1.isAffineHom
  have : Mono (inclusion K X.i).hom.hom :=
    (SubgroupFunctor.IsRepresentedBy.baseChange (algebraBaseMap F K) X.represents).1
  let D := splitting hG X.maximal hT
  have he := eigen hG X.maximal hT X.t x X.point
  have he' := eigen hG X.maximal hT t' (τ x) ht'
  have hn := value_ne_zero hG X.maximal hT X.t (by rw [X.point]; exact X.represents)
  obtain ⟨hn', hratio⟩ := D.ratio he hn τ (fun v =>
    (map_lie_right hG P.dg hτ x v).symm.trans (map_lie_left hG P.dg hτ x v)) he'
  obtain ⟨a, ha, hval⟩ := D.datum he hn (value_neg (i := X.i) X.t)
  obtain ⟨a', ha', hval'⟩ := D.datum he' hn' (value_neg (i := X.i) t')
  refine ⟨t', a, a', ht', ha, ha', fun j hj => ⟨hval j hj, hval' j hj⟩, ?_⟩
  let C := PairingCentroid.twist hτ
  have hchange := D.change ψ τ P.pairing.symmetric P.pairing.nonsingular
    (opposite hG X.maximal hT (form_skew hG P.dg P.pairing)) C.symmetric C.nonsingular
    (opposite hG X.maximal hT (form_skew hG P.dg C)) (fun _ _ => rfl) ha ha'
    (fun j hj v => by rw [Units.val_div_eq_div_val, hval j hj, hval' j hj, hratio j hj])
    (Cartan G x) (D.cartan_iff he (value_zero (i := X.i) X.t) hn)
  dsimp only [Kernel.gamma]
  simp only [halfPhase_twist hτ]
  exact hchange

end Langlands.Endoscopy.LieKernel
