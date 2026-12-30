import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.Endoscopy.TwistedTransferFactor.ZParameter

/-! # The natural projection of the L-group of a z-extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.Realization

/-- The natural extension to L-groups of the projection to the dual kernel torus,
for compatible matrix realizations as in Kottwitz–Shelstad §2.2, p. 21. -/
def ZDualProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
    (R : Realization D) (z : ZExtension R.group.G)
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)} (M : DualModel F z.H L)
    (d : ZPair.DualRealization D.datum (AlgebraicClosure F) z
      (L.weilPullback S.projection.toMonoidHom))
    (s : Field.absoluteGaloisGroup F →* ComplexGL L.n),
    IsSplittingSection M s →
    (∀ w, (d.s w).val = (s (S.projection w), w)) →
    ZPair.RespectsGalois d S.projection.toMonoidHom →
    (∃ (a : Choice F z.H) (b : Choice F R.group.G) (r : a.torus ⟶ b.torus),
      CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z.p ∧
      ∀ (x : TorusDualPoints b) (hx : (R.dualModel.embed b x, (1 : S.W)) ∈ D.datum.group),
        (d.i ⟨⟨_, hx⟩, rfl⟩).val.1 = M.embed a (dualPullback a b
          ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)) →
    (let a₀ := chosenChoice F z.H z.isZExtension.source_reductive
     ∀ χ, (d.new χ).val.1 = M.embed a₀
       (χ.comp (a₀.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative)) →
    (∀ w : S.W, ∃ x : D.datum.group, ZPair.source D.datum x = w ∧
      ∀ h k : (ZPair.source D.datum).ker, x * h.val = k.val * x →
        d.s w * d.i h = d.i k * d.s w) →
    ∃ P : CentralDualProjection S.projection.toMonoidHom M z.i,
      (∀ w, P.map (d.s w) = 1) ∧ (∀ h, P.map (d.i h) = 1)

end Langlands.Endoscopy.Global.Realization
