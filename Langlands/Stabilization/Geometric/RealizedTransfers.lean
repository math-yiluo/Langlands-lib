import Langlands.Stabilization.Geometric.ProperTransfers
import Langlands.Stabilization.Geometric.TransferRows
import Langlands.Endoscopy.Global.Principal
import Langlands.Endoscopy.Global.AuxiliaryForget
import Langlands.Endoscopy.Global.Coefficient
import Langlands.Stabilization.Ordinary.ProjectedTransfer

/-! # Realized proper transfers in the geometric recursion -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.ProjectedTransfer

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F]

/-- Proper classes in the sum of §7. For a source that is not quasi-split
this includes the class of the quasi-split inner form when present. -/
abbrev ProperClass (S : Setting F) (V : Finset (Place F)) :=
  { c : S.EellOutside V // S.G.toMultipleGroup.IsQuasiSplit →
    ∀ (d : S.Datum) (h : S.IsEllipticRelevant d),
      Setting.ClassesWith.mk d h = c.toEell → ¬ d.IsPrincipal }

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
  {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- One realized representative, its normalized local transfer data and the
restriction maps from the finite stages to the geometric tests. -/
structure RealizedTransfer (D : DistributionBasis ζ V T) (c : ProperClass S V) where
  rep : S.RealizedRepresentative c.val.toEell
  setup : TransferSetup rep.realization ζ
  qs : IsQuasiSplit (setup.aux.H.component setup.aux.index).G
  data : TransferData setup
  good : data.exceptional ⊆ V
  tests : GeometricTests setup.targetCharacter V
  basis : DistributionBasis setup.targetCharacter V tests
  image : ↥basis.Δ → Option D.ΔE
  src : setup.source.At V →ₗ[ℂ] T.space
  tgt : setup.target.At V →ₗ[ℂ] tests.space
  rows : Set (Row data V)
  compatible : Compatible rows src (basis.stablyNull.mkQ.comp tgt)

namespace RealizedTransfer

variable {c : ProperClass S V} (A : RealizedTransfer D c)

/-- Matching on restrictions, saturated by the stable kernel upstairs. -/
def Match (f : T.space) (g : A.tests.space) : Prop :=
  ∃ a b, A.src a = f ∧ IsTransferAt A.data V a b ∧ g - A.tgt b ∈ A.basis.stablyNull

/-- The extended local transfer identity in invariant coordinates on
products over the finite places and the single joint infinite block. -/
def ProductRows : Prop :=
  ∀ (x : ∀ i : ↥(blocks V), A.setup.source.Local i)
    (y : ∀ i : ↥(blocks V), A.setup.target.Local i),
    (∀ i : ↥(blocks V), A.data.matrix.family.MatchesLocal i (x i) (y i)) → ∀ d : ↥A.basis.Δ,
    A.basis.endoscopic d.val (A.tgt (PiTensorProduct.tprod ℂ y)) =
      match A.image d with
      | none => 0
      | some δ => ∑ γ ∈ (D.transfer δ).support,
          D.transfer δ γ * D.invariant γ (A.src (PiTensorProduct.tprod ℂ x))

/-- Admissible source tests lift to tests whose transfer classes have
admissible representatives. -/
def AdmissibleLift (H : A.data.Hypotheses) : Prop :=
  T.adm ≤ ((A.tests.adm.map A.basis.stablyNull.mkQ).comap (A.compatible.pull H)).map A.src

/-- The external local hypotheses and the two lifting properties. -/
def Inputs : Prop :=
  Function.Surjective A.src ∧ A.ProductRows ∧ ∃ H : A.data.Hypotheses, A.AdmissibleLift H

/-- Forget to the geometric auxiliary data, using the principal-datum
criterion only for a quasi-split source. -/
def auxiliary (hR : Realization.DerivedDimensionStatement (F := F))
    (hA : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F)) : AuxiliaryTransfer D :=
  let Q := A.setup.aux.toQuasiSplit A.qs
  { base := Q.base
    quasiSplitBase := Q.base_isQuasiSplit
    H := Q.H
    quasiSplit := Q.isQuasiSplit
    extension := Q.extension
    smaller := Q.smaller hR hA fun hq => A.rep.realization.isEmpty_iso_of_not_isPrincipal hP
      (c.property hq A.rep.datum A.rep.property A.rep.class_eq)
    innerAtEquality := Q.innerAtEquality hR hA
    center := A.setup.central.torus
    character := A.setup.targetCharacter
    tests := A.tests
    basis := A.basis
    weight := A.rep.coefficient
    image := A.image
    Match := A.Match }

end RealizedTransfer

/-- Simultaneous choices on the full proper part of `E_ell(G,V)`. -/
structure RealizedTransfers (D : DistributionBasis ζ V T) where
  finite : Finite (S.EellOutside V)
  dimension : Realization.DerivedDimensionStatement (F := F)
  auxiliaryDimension : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F)
  principal : Realization.PrincipalStatement (F := F)
  entry : ∀ c : ProperClass S V, RealizedTransfer D c

namespace RealizedTransfers

variable (R : RealizedTransfers (S := S) D)

/-- The elliptic list retains the actual Weil groups and their localization maps. -/
def representatives : EllipticRepresentatives.{0,0,0,0} F where
  W := S.W
  localW := S.Wv
  localization := S.localization
  L := S.L
  Index := ProperClass S V
  finite := by
    let _ := R.finite
    infer_instance
  datum c := (R.entry c).rep.datum
  elliptic c := (R.entry c).rep.property.2
  distinct c c' h := by
    apply Subtype.ext
    apply Setting.EellOutside.toEell_injective
    rw [← (R.entry c).rep.class_eq, ← (R.entry c').rep.class_eq]
    exact Quotient.sound h

/-- The family used as proper terms of the coefficient construction. -/
def proper : ProperTransfers.{0,0,0,0} D where
  reps := R.representatives
  aux c := (R.entry c).auxiliary R.dimension R.auxiliaryDimension R.principal

end RealizedTransfers

/-- The realized inputs suffice for simultaneous transfer, with the stated
weights, unramified choices and uniqueness modulo the stable kernel. -/
def RealizedTransfersStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {Z : GlobalCentralTorus S.G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} (R : RealizedTransfers (S := S) D),
    S.CoefficientIndependenceStatement → (∀ c, (R.entry c).Inputs) →
    R.proper.Matches ∧ ∀ c : ProperClass S V,
      (R.proper.aux c).weight = S.iota c.val.toEell ∧ (R.entry c).setup.GoodOutside V ∧
      ∀ f g g', (R.entry c).Match f g → (R.entry c).Match f g' →
        g - g' ∈ (R.entry c).basis.stablyNull

end Langlands.Stabilization.Geometric
