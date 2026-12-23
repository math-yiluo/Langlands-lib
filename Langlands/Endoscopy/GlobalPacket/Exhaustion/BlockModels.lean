import Langlands.Endoscopy.GlobalPacket.Exhaustion.GlobalAssembly
import Langlands.Endoscopy.GlobalPacket.Unitary

/-! # Component maps and copy counts for localized blocks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL Langlands.Endoscopy.GlobalPacket.Localization

universe v p r w y

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G}

/-- The multiplicity interpretation with arbitrary grouping of occurrence labels. -/
def OccurrenceModel.Counts (O : OccurrenceModel.{v,p,r,0,0,w} X σ)
    (L : RestrictedOccurrences (P := O.P) O.U → Prop) (m : ℕ) : Prop :=
  (∀ π, π.val.pairing O.loc = O.ε ↔ L π) ∧
  Fintype.card O.C = m ∧
  ∀ {Y : Type y} (label : RestrictedOccurrences (P := O.P) O.U → Y) (a : Y),
    Nonempty ({i : O.Index // label i.2.val = a} ≃
      Fin m × {π : RestrictedOccurrences (P := O.P) O.U // L π ∧ label π = a})

/-- Local components, pair factors and integrated occurrence actions at one block sum. -/
structure BlockPacket (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (σ : HeckeData.Symmetries F X.G) {E : Type} [Field E] [NumberField E]
    [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} (s : Blocks c) where
  K : Place F → Type v
  [finite : ∀ v, Fintype (K v)]
  D : ∀ v, Localization s (K v)
  Irr : Place F → Type p
  P : ∀ v, PairedPacket.{p,v,r} (Irr v) (D v).family.Full
  U : ∀ v, Set (P v).Occ
  R : PairFactors s
  h : R.Signs
  π : RestrictedOccurrences (P := P) U → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ)

attribute [instance] BlockPacket.finite

namespace BlockPacket
variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (B : BlockPacket.{v,p,r,w} X σ s)

def model {Γ : Type} [AddCommGroup Γ] [Finite Γ] (j : Γ →+ s.family.Full)
    (ε : AddChar Γ ℂ) (m : ℕ) : OccurrenceModel.{v,p,r,0,0,w} X σ where
  L v := (B.D v).family.Full
  Irr := B.Irr
  P := B.P
  U := B.U
  Γ := Γ
  finiteGroup := Fintype.ofFinite _
  loc v := (B.D v).full.toAddMonoidHom.comp j
  ε := ε
  C := Fin m
  π := B.π

abbrev full := B.model (AddMonoidHom.id _) B.h.epsilon 1
abbrev sp := B.model s.family.spMap.toAddMonoidHom B.h.epsilonSp 1
abbrev even (hz : s.family.det (z s.Index) = 0) :=
  B.model (s.family.evenMap hz).toAddMonoidHom (B.h.epsilonEven hz) s.evenOrbitCount

end BlockPacket

/-- Selection by the row tests, with the connected component restriction in even
orthogonal type and the full embedding character at split unitary places. -/
def BlockModelsStatement : Prop :=
  SelectionTestStatement.{0,v,0,p,r} → EvenOrbitStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G},
  (∀ [CompactSpace (AdeleQuotient F)] {s : Blocks (RingEquiv.refl F)}
    (B : BlockPacket.{v,p,r,w} X σ s),
    B.full.Counts.{v,p,r,w,y} (fun π => RowTest (R := B.R) B.D π.val 0) 1 ∧
    (∀ hd : ∀ v, (B.D v).PairedRemainder, s.family.det (z s.Index) = 1 →
      B.sp.Counts.{v,p,r,w,y} (fun π => RowTest (R := B.R) B.D π.val 0) 1 ∧
      ∀ π : RestrictedOccurrences (P := B.P) B.U, ∀ x,
        π.val.pairing B.sp.loc x = ∏ᶠ v, π.val.localChar v
          ((B.D v).family.spMap (diagonalSp B.D hd x v))) ∧
    (∀ hd : ∀ v, (B.D v).PairedRemainder, ∀ hz : s.family.det (z s.Index) = 0,
      Even (degree s.sum) →
      (B.even hz).Counts.{v,p,r,w,y} (fun π => ∃ a, RowTest (R := B.R) B.D π.val a)
        (if ∀ i : s.Index, Even i.val.degree then 2 else 1) ∧
      ∀ π : RestrictedOccurrences (P := B.P) B.U, ∀ x,
        π.val.pairing (B.even hz).loc x = ∏ᶠ v, π.val.localChar v
          ((B.D v).family.evenMap ((B.D v).even_z (hd v) hz) (diagonalEven B.D hd hz x v)))) ∧
  (∀ {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)]
    (d : Unitary.Datum F E) {s : Blocks d.conj.toRingEquiv}
    (B : BlockPacket.{v,p,r,w} X σ s), d.SplitFibers B.K →
    B.full.Counts.{v,p,r,w,y} (fun π => RowTest (R := B.R) B.D π.val 0) 1 ∧
    ∀ (p : FinitePlace F) (w : FinitePlace E), d.Split p w →
      (∀ x, (d.splitSeed w x).swap = (d.splitSeed w x)⁻¹) ∧
      ∀ π : RestrictedOccurrences (P := B.P) B.U, Sum.inr p ∉ π.val.finite.toFinset)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
