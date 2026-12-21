import Langlands.Endoscopy.TwistedAubert.StableCut
import Langlands.Endoscopy.TwistedAubert.SupportCells
import Langlands.Endoscopy.TwistedAubert.CellPartners
import Langlands.Endoscopy.Classification.LocalAubertWeyl
import Langlands.Representation.Filtration.IsoTransport

/-! # Geometric support filtration for a standard induction of columns -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric CuspidalSupport CategoryTheory
open Aubert.ActualCutComplex

universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
  {n r : ℕ} {Y : GLComplex.{u,v} D n} (L : Y.Columns) {s : Cuts n}

/-- The actual inducing representation of the ordered columns. -/
def source : letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (L.shape.Levi E.Carrier) :=
  letI := D.topology
  FiniteTensor.externalSmoothObject (fun i => (L.A i).obj)

theorem source_quasicuspidal (hn : 0 < n) : letI := D.topology
    IsLeviQuasicuspidal L.shape L.source.representation :=
  letI := D.topology
  (glCuspidalTensor.{max u v,u} p E D n hn L.shape L.A).2.2

/-- The identification of Jacquet modules induced by the column chart. -/
def jacquetIso (s : Cuts n) : letI := D.topology
    (jacquetInductionFunctor D L.shape (Aubert.ActualCutComplex.shape s)).obj L.source ≅
      Y.leviRep s :=
  letI := D.topology
  (D.normalizedJacquetFunctor (Aubert.ActualCutComplex.shape s) ⋙ SmoothRep.toRep).mapIso
    (SmoothRep.mkIso L.equiv).symm

variable (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))

/-- The support filtration transferred to the Jacquet module of the middle term. -/
def support : ObjectRepFiltration (Y.leviRep s) O.length :=
  letI := D.topology
  (O.jacquet L.source).isoTransport
    ((Functor.const (Discrete PUnit.{1})).mapIso (L.jacquetIso s))

def supportGradedIso (i : Fin O.length) : letI := D.topology
    (O.jacquet L.source).gradedRepresentation i ≅ (L.support O).gradedRepresentation i :=
  letI := D.topology
  ((O.jacquet L.source).isoTransportGradedIso
    ((Functor.const (Discrete PUnit.{1})).mapIso (L.jacquetIso s)) i).app (Discrete.mk PUnit.unit)

theorem support_vanish (hn : 0 < n) (i : Fin O.length) (hi : ¬ whole (O.index i)) :
    Subsingleton ((L.support O).gradedRepresentation i) := by
  let := D.topology
  have hz := O.jacquet_vanish hn L.source (L.source_quasicuspidal hn) i hi
  exact ⟨fun x y => (Representation.equivOfIso (L.supportGradedIso O i).symm).toLinearEquiv.injective
    (hz.elim _ _)⟩

variable {P : PairSizes n r} {σ : Equiv.Perm (Fin L.shape.length)}
  (pairs : ColumnOrbits L.shape σ P)

/-- Evaluation and fixed-piece comparison for the concrete support filtration. -/
structure Evaluations (hs : reflect s = s) where
  domains : QuotientDomains (L.support O) (Y.stableValue hs)
  partner : domains.partner = pairs.partner O.index hs
  fixed : FixedPieces domains O.index

theorem flags_of_evaluations (hn : 0 < n)
    (h : ∀ (s : Cuts n) (hs : reflect s = s), ∃ O : SupportOrder D L.shape
      (Aubert.ActualCutComplex.shape s), Nonempty (L.Evaluations O pairs hs)) :
    Y.WeylFlags L.shape pairs.coordinates := by
  intro s hs
  obtain ⟨O,⟨R⟩⟩ := h s hs
  refine weylFlag_of_domains R.domains O.index pairs.coordinates ?_ (L.support_vanish O hn) R.fixed
  intro i
  rw [R.partner]
  exact pairs.partner_coset O.index hs i

/-- The Weyl data used by the terminal comparison. -/
def weylData (hn : 0 < n)
    (h : ∀ (s : Cuts n) (hs : reflect s = s), ∃ O : SupportOrder D L.shape
      (Aubert.ActualCutComplex.shape s), Nonempty (L.Evaluations O pairs hs)) :
    L.WeylData r where
  sizes := P
  σ := σ
  pairs := pairs
  u₀ := pairs.coordinates
  blocks := pairs.coordinates_block
  flags := L.flags_of_evaluations pairs hn h

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
