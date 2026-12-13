import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # Power fibres and Weyl factors of separated block matrices -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open JacquetLanglands (IsRegularSemisimple)
open Filter

/-- Finiteness and regularity of roots, separation under blockwise dilation,
and cancellation of the half modulus against the off-block Weyl factor. -/
def KPContractingBlockGeometryStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n],
    (∀ (s : ℕ) (g : GeneralLinear s F), IsRegularSemisimple g →
      Set.Finite {t : GeneralLinear s F | t ^ n = g} ∧
      ∀ t : GeneralLinear s F, t ^ n = g → IsRegularSemisimple t) ∧
    ∀ (r : ℕ) (B : BlockShape r), 0 < B.length →
    ∀ a : Fin B.length → Fˣ,
    StrictMono (fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) →
    ∀ x : B.Levi F, (∀ i, IsRegularSemisimple (x i)) →
    let z : B.Levi F := fun i => scalar (a i)
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∀ᶠ j : ℕ in atTop,
      let y := z ^ j * x
      IsRegularSemisimple (B.leviEmbedding F y) ∧
      (∀ t : GeneralLinear r F, t ^ n = B.leviEmbedding F y →
        ∃ u : B.Levi F, B.leviEmbedding F u = t) ∧
      (kpWeylDiscriminantFactor (B.leviEmbedding F y) : ℂ) * (T.leviHalfModulus B y : ℂ) =
        ∏ i, (kpWeylDiscriminantFactor (x i) : ℂ)

end Langlands.KazhdanPatterson

