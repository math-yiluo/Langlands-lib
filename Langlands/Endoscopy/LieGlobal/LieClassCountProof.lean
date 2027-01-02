import Langlands.Endoscopy.LieGlobal.LieClassCount
import Langlands.Endoscopy.LieGlobal.LieHasseProof
import Langlands.Endoscopy.LieGlobal.StablePoissonProof
import Langlands.Endoscopy.LieGlobal.StableTransportProof
import Langlands.Stabilization.Elliptic.RegularClassCountProof
import Langlands.Stabilization.Elliptic.TorusShaDualityProof

/-! # Computing all rational Lie fibres from the same torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Stabilization.Elliptic

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}

private theorem compare_relative (a : Choice k G) (hG : IsConnectedReductive G)
    (hsc : IsSimplyConnected a.derived) (i : a.torus.toGrp ⟶ G)
    (h : ∀ (D : CommGroupScheme (Spec (CommRingCat.of k))) (q : G ⟶ D.toGrp),
      i ≫ q = a.inclusion ≫ q) :
    Nonempty (NumberFieldHasseKernel.Relative (F := k) i ≃
      NumberFieldHasseKernel.Relative (F := k) a.inclusion) := by
  obtain ⟨D, q, _, _, _, _, _, hq⟩ := regularTorusQuotient a hG hsc
  have det (x : NumberFieldHasseKernel k G) :
      x = NumberFieldHasseKernel.trivial ↔
      NumberFieldHasseKernel.map q x = NumberFieldHasseKernel.trivial :=
    ⟨fun hx => hx ▸ NumberFieldHasseKernel.map_trivial q, hq x⟩
  refine ⟨Equiv.subtypeEquivRight fun x => ?_⟩
  rw [det, det (NumberFieldHasseKernel.map a.inclusion x),
    ← hasseKernel_map_comp, ← hasseKernel_map_comp, h D q]

set_option maxHeartbeats 800000 in
theorem lieClassCount : LieClassCountStatement := by
  intro k _ _ G _ _ a hG hsc X hX C
  obtain ⟨_, hfin, ⟨u⟩, hcard, hratio⟩ := regularClassCount torusShaDuality a hG hsc
  refine ⟨hfin, fun b => ?_⟩
  let Y := classVector (AlgebraicClosure k) X b.out
  have ht : HasToralCentralizer X := ⟨_, _, hX, a.isMaximal.1⟩
  have hs : Y ∈ LieKernel.stable G (AlgebraicClosure k) X :=
    classVector_stable _ X b.out
  obtain ⟨_, U, j, hU, hj⟩ := regular_of_stable hG (ht.regular hG) hs
  let := SplittingAssembly.isAffine_of_isTorus _ a.isMaximal.1
  let := SplittingAssembly.isAffine_of_isTorus _ hU.1
  obtain ⟨⟨e, he, _⟩, hcomp⟩ := stableTransport (AlgebraicClosure k)
    (T := a.torus) (U := U) X Y a.inclusion j hX hj hs
  have hi : (Lie.elementCentralizer G Y.toMul).IsRepresentedBy (e.hom ≫ j) := by
    refine ⟨?_, (SubgroupFunctor.range_iso_comp e j).trans hj.2⟩
    let := hj.1
    rw [Grp.comp_hom_hom]
    infer_instance
  obtain ⟨hF, _, ⟨v⟩⟩ := lieHasse hG X b b.out (Quotient.out_eq b)
    a.torus (e.hom ≫ j) a.isMaximal.1 hi
  obtain ⟨w⟩ := compare_relative a hG hsc (e.hom ≫ j) fun D q => by
    rw [Category.assoc, hcomp e he D q]
  let f := v.trans w
  refine ⟨hF, ⟨f⟩, ⟨f.trans u⟩, (Nat.card_congr f).trans hcard, fun hell => ?_⟩
  rw [Nat.card_congr f]
  exact hratio hell

end Langlands.Endoscopy.LieGlobal
