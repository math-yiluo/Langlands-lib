import Langlands.Endoscopy.Global.AuxiliaryTwistTransport
import Langlands.Endoscopy.Global.RealizationTransport
import Langlands.Endoscopy.Global.CoefficientProof
import Langlands.Endoscopy.Global.CentreCoordinatesProof

/-! # Auxiliary choices for elliptic classes and stable comparison on a common refinement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {M : S.WeilModel} {pair : GlobalTorusPairingFamily F S.W}

open Realization.QuasiSplitAuxiliary

/-- Realize an elliptic class with its coefficient and apply the two
branches of the attached existence statement to that realization. -/
theorem Setting.EellOutside.withAuxiliary (hex : Attached.ExistenceStatement (F := F))
    (hn : M.Normalized pair) {V : Finset (Place F)} (c : S.EellOutside V) :
    ∃ x : S.RealizedRepresentative c.toEell, x.realization.IsRelevant ∧
      S.IsUnramifiedOutside x.datum V ∧ S.iota c.toEell = x.coefficient ∧
      (∃ A : x.realization.QuasiSplitAuxiliary, Nonempty (Attached pair A)) ∧
      ((∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
        IsUnramifiedGroup v (x.realization.localGroup (.inr v))) →
        ∃ A : x.realization.QuasiSplitAuxiliary, Nonempty (Attached pair A) ∧
          A.toAuxiliary.IsUnramifiedOutside V) := by
  induction c using Quotient.inductionOn with | h a => ?_
  obtain ⟨D, hD, hEll, hV⟩ := a
  obtain ⟨R, hr⟩ := (Setting.isRelevant_iff S.realizationTransport D).mp hD
  obtain ⟨cG⟩ := centreCoordinates F S.twist.star.G S.twist.star.reductive S.galoisL S.dualModel
  obtain ⟨cH⟩ := centreCoordinates F R.group.G R.group.reductive R.galoisL R.dualModel
  let x : S.RealizedRepresentative
      (Setting.ClassesWith.mk (P := S.IsEllipticRelevant) D ⟨hD, hEll⟩) :=
    ⟨D, ⟨hD, hEll⟩, rfl, R, cG, cH⟩
  obtain ⟨ha, hu⟩ := hex S M pair hn D R
  refine ⟨x, hr, hV, Setting.iota_eq S.coefficientIndependence x, ha, fun hg => ?_⟩
  obtain ⟨A, hA, hgood⟩ := hu V hV hg
  exact ⟨A, hA, (A.toAuxiliary_isUnramifiedOutside V).mpr hgood⟩

namespace Realization.QuasiSplitAuxiliary.Attached

variable {D : S.Datum} {R : Realization D} {A B C : R.QuasiSplitAuxiliary}
  {P : Attached pair C} {Q : Attached pair A} {U : Attached pair B}

/-- A fibre comparison equipped with the two automorphic twists, choosing
the trivial presentation on the first projection. -/
structure Refinement (Q : Attached pair A) (U : Attached pair B) where
  group : R.QuasiSplitAuxiliary
  attached : Attached pair group
  square : FibreComparison attached Q U
  left : square.left.Cocenter
  right : square.right.Cocenter
  plain : ∀ v y, left.weight v y = 1
  unramified : ∀ V : Finset (Place F), A.IsUnramifiedOutside V → B.IsUnramifiedOutside V →
    group.toAuxiliary.IsUnramifiedOutside V

theorem exists_refinement (hd : DominationStatement (F := F))
    (hc : Hom.CocenterStatement (F := F)) (hn : M.Normalized pair)
    (Q : Attached pair A) (U : Attached pair B) : Nonempty (Refinement Q U) := by
  obtain ⟨C, P, ⟨m⟩, hV⟩ := hd S M pair hn D R A B Q U
  obtain ⟨L⟩ := hc S D R pair C A P Q m.left
  obtain ⟨N⟩ := hc S D R pair C B P U m.right
  exact ⟨⟨C, P, m, L.trivial m.first, N, L.weight_trivial hn m.first,
    fun V ha hb => (C.toAuxiliary_isUnramifiedOutside V).mpr (hV V ha hb)⟩⟩

namespace Refinement

variable {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {e : Z.Z.toGrp ⟶ S.twist.star.G}
  {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
  {s : TransferLevels S.G} {hn : M.Normalized pair}
  {r : Refinement Q U} {X : Side r.attached ζ J} {Y : Side Q ζ J} {W : Side U ζ J}
  {E : TransferData (X.setup s)} {E₁ : TransferData (Y.setup s)} {E₂ : TransferData (W.setup s)}

/-- Local inputs for comparing two transfers in the same stable quotient.
Both comparisons use the same transfer data on the finer group. -/
structure Comparison (hn : M.Normalized pair) (r : Refinement Q U)
    {X : Side r.attached ζ J} {Y : Side Q ζ J} {W : Side U ζ J}
    (E : TransferData (X.setup s)) (E₁ : TransferData (Y.setup s))
    (E₂ : TransferData (W.setup s)) where
  central₁ : r.square.left.CentralMap X.central Y.central X.projection Y.projection
  central₂ : r.square.right.CentralMap X.central W.central X.projection W.projection
  analytic₁ : r.left.Analytic s X Y
  analytic₂ : r.right.Analytic s X W
  left : E₁.AuxiliaryComparison (T' := X.setup s) E Auxiliary.stronglyRegularStatement
    (r.left.weighted s central₁ hn analytic₁)
  right : E₂.AuxiliaryComparison (T' := X.setup s) E Auxiliary.stronglyRegularStatement
    (r.right.weighted s central₂ hn analytic₂)

namespace Comparison

variable (m : Comparison hn r E E₁ E₂) (a : E.Hypotheses) (b : E₁.Hypotheses) (c : E₂.Hypotheses)

def leftMap : E₁.stable.family.TestMap E.stable.family := m.left.target b a
def rightMap : E₂.stable.family.TestMap E.stable.family := m.right.target c a
def leftSource : E₁.ordinary.family.TestMap E.ordinary.family := m.left.source
def rightSource : E₂.ordinary.family.TestMap E.ordinary.family := m.right.source

theorem left_finite (p : FinitePlace F) (g : ((Y.setup s).target (.inr p)).Test) y :
    ((X.setup s).target (.inr p)).eval () y ((m.leftMap a b).op (some p) g) =
      ((Y.setup s).target (.inr p)).eval () (r.square.left.toMap.localPoints (.inr p) y) g := by
  change (r.left.weight (.inr p) y).val * _ = _
  erw [r.plain (.inr p) y, Units.val_one, one_mul]

theorem right_finite (p : FinitePlace F) (g : ((W.setup s).target (.inr p)).Test) y :
    ((X.setup s).target (.inr p)).eval () y ((m.rightMap a c).op (some p) g) =
      ((r.right.atLocal (.inr p) y)⁻¹ : ℂˣ).val *
        ((W.setup s).target (.inr p)).eval () (r.square.right.toMap.localPoints (.inr p) y) g :=
  rfl

set_option maxHeartbeats 1000000 in
theorem stableAt {V : Finset (Place F)} (hV : E.exceptional ⊆ V)
    {f : (X.setup s).source.At V} {g : (Y.setup s).target.At V} {g' : (W.setup s).target.At V}
    (t : IsTransferAt E₁ V f g) (t' : IsTransferAt E₂ V f g') :
    ∀ j, E.stable.family.orbitalAt (blocks V) j ((m.leftMap a b).finite (blocks V) g) =
      E.stable.family.orbitalAt (blocks V) j ((m.rightMap a c).finite (blocks V) g') := by
  have ht : IsTransferAt E V f ((m.leftMap a b).finite (blocks V) g) :=
    m.left.atPlaces b a hV t
  have ht' : IsTransferAt E V f ((m.rightMap a c).finite (blocks V) g') :=
    m.right.atPlaces c a hV t'
  exact (E.uniqueAt a ht' _).mp ht

set_option maxHeartbeats 1200000 in
/-- The two transformed adelic tests are stably equivalent whenever the
reindexed sources are ordinarily equivalent. -/
theorem stable {f : (Y.setup s).source.Test E₁.exceptional}
    {f' : (W.setup s).source.Test E₂.exceptional}
    {g : (Y.setup s).target.Test E₁.exceptional} {g' : (W.setup s).target.Test E₂.exceptional}
    (t : IsTransfer E₁ f g) (t' : IsTransfer E₂ f' g')
    (hs : E.ordinary.family.Equivalent (m.leftSource.adelic E₁.indices E.indices f)
      (m.rightSource.adelic E₂.indices E.indices f')) :
    E.stable.family.Equivalent ((m.leftMap a b).adelic E₁.indices E.indices g)
      ((m.rightMap a c).adelic E₂.indices E.indices g') := by
  have ml : E₁.matrix.family.Transports E.matrix.family m.leftSource (m.leftMap a b) :=
    m.left.transports b a
  have mr : E₂.matrix.family.Transports E.matrix.family m.rightSource (m.rightMap a c) :=
    m.right.transports c a
  have ht := ml.adelic (E₁.inputs b) (E.inputs a) (x := f) (y := g) t
  have ht' := mr.adelic (E₂.inputs c) (E.inputs a) (x := f') (y := g') t'
  exact (E.unique a ht' _).mp ((E.congr_source a hs _).mp ht)

end Comparison
end Refinement

end Realization.QuasiSplitAuxiliary.Attached
end Langlands.Endoscopy.Global
