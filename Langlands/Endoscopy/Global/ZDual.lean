import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.Endoscopy.TwistedTransferFactor.ZParameter

/-! # The dual inclusion for a quasi-split z-extension in global endoscopy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.Realization

/-- Closedness of the included dual group forces separation of the Weil group. -/
theorem t1Space_of_dualRealization {F : Type} [Field F] [NumberField F]
    {S : Setting F} {D : S.Datum} {R : Realization D} {z : ZExtension R.group.G}
    {J : MatrixLGroup S.W} (d : ZPair.DualRealization D.datum (AlgebraicClosure F) z J) :
    T1Space S.W := by
  refine ⟨fun w => ?_⟩
  have he : {w} = (fun v => d.s (v * w⁻¹)) ⁻¹' Set.range d.i := by
    ext v
    change v = w ↔ ∃ h, d.i h = d.s (v * w⁻¹)
    constructor
    · rintro rfl
      exact ⟨1, by simp⟩
    · rintro ⟨h, hh⟩
      have eq := congrArg (ZPair.target J) hh
      rw [d.i_over, d.s_over] at eq
      exact mul_inv_eq_one.mp eq.symm
  rw [he]
  exact d.i_closed.isClosed_range.preimage (d.s_continuous.comp (continuous_id.mul continuous_const))

/-- The dual group and natural projection for a quasi-split z-extension, with
compatible action on the original matrix kernel. This is the realization input
to the Weil lifting argument of Kottwitz–Shelstad, §2.2, Lemma 2.2.A. -/
def ZDualStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (S : Setting F) [T1Space S.W] (D : S.Datum)
    (R : Realization D) (z : ZExtension R.group.G), IsQuasiSplit z.H →
    ∃ (L : MatrixLGroup (Field.absoluteGaloisGroup F)) (M : DualModel F z.H L)
      (d : ZPair.DualRealization D.datum (AlgebraicClosure F) z
        (L.weilPullback S.projection.toMonoidHom))
      (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
      (P : CentralDualProjection S.projection.toMonoidHom M z.i),
      IsSplittingSection M s ∧
      (∀ w, (d.s w).val = (s (S.projection w), w)) ∧
      ZPair.RespectsGalois d S.projection.toMonoidHom ∧
      (∀ w, P.map (d.s w) = 1) ∧ (∀ h, P.map (d.i h) = 1) ∧
      (∃ (a : Choice F z.H) (b : Choice F R.group.G) (r : a.torus ⟶ b.torus),
        CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ z.p ∧
        ∀ (x : TorusDualPoints b) (hx : (R.dualModel.embed b x, (1 : S.W)) ∈ D.datum.group),
          (d.i ⟨⟨_, hx⟩, rfl⟩).val.1 = M.embed a (dualPullback a b
            ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)) ∧
      (let b₀ := chosenChoice F R.group.G z.isZExtension.target_reductive
       ∀ χ, ZPair.matrix D.datum (d.old χ).val = R.dualModel.embed b₀
         (χ.comp (b₀.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative)) ∧
      ∀ w : S.W, ∃ x : D.datum.group, ZPair.source D.datum x = w ∧
        ∀ h k : (ZPair.source D.datum).ker, x * h.val = k.val * x →
          d.s w * d.i h = d.i k * d.s w

end Langlands.Endoscopy.Global.Realization
