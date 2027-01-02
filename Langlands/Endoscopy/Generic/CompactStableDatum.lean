import Langlands.Endoscopy.Generic.StableGroupDatum
import Langlands.Endoscopy.Tempered.OrderedStableFibersStatement

/-! # Compact normalization for strong ordinary classes -/

namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.DirectProduct Tempered.ChartRows Tempered.KernelRows LieKernel TraceFormula
open MeasureTheory BaseChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i r

set_option maxHeartbeats 1400000 in
/-- Volume one on the largest compact subgroups of the ordinary centralizers
supplies both the Lie torus comparison and automorphism transport. -/
def CompactStableDatumStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (Λ : Geometry F) (dg : Ambient Λ.J),
    let G := Λ.target
    let C := fun i : Λ.index => fun y => y ∈ groupClass Λ.J i.val
    (∃ R : TwistedTransferDatum.{0,0,0} G (MonoidHom.id G) Λ.index,
      R.factor = (fun _ _ => 1) ∧ IsClassSystem (MonoidHom.id G) C R.rep ∧
      R.IsNormalized dg.val ∧ ∀ k, NormalizedClasses R k) ∧
    ∀ {I : Type i} (R : TwistedTransferDatum.{0,i,r} G (MonoidHom.id G) I),
      (∀ k, NormalizedClasses R k) →
      (∀ (m : Measures Λ.J dg), CompactNormalized m → ∀ k s, let y := R.rep k s
        ∀ v (hv : Regular Λ.J v), torus Λ.J v = twistedCentralizer (MonoidHom.id G) y →
          (R.centralizerMeasure y).map Subtype.val = (m v hv).dh.map Subtype.val) ∧
      ∀ (c : G ≃ₜ* G) k j k' j' (h : G), let y := R.rep k j
        let y' := R.rep k' j'
        c y = h⁻¹ * y' * h → (R.centralizerMeasure y).map (fun x => h * c x.val * h⁻¹) =
          (R.centralizerMeasure y').map Subtype.val

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.CompactStableDatumStatement
