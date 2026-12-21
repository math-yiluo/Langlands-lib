import Langlands.Endoscopy.CoTempered.RationalAubertAction
import Langlands.Endoscopy.CoTempered.PacketDual
import Langlands.Endoscopy.CoTempered.AubertComparisonStatement
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.CanonicalRationalComplexTargetBridgesProof
import Langlands.Representation.Aubert.General.CanonicalRationalSharpClassFormulaProof

/-! # From the rational dual relation to an isomorphism of finite-length objects -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v g

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
open SmoothRep.FiniteLengthGrothendieckGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
  (D : RationalRealization F G)

/-- The signed class relation identifies the second object, since the sharp
object for the given cuspidal series is irreducible. -/
theorem iso_of_isAubertDual {π σ : SmoothRep.{0,u,max (u+1) v} ℂ G} (h : D.IsAubertDual π σ) :
    Nonempty (D.aubertFunctor.obj π ≅ σ) := by
  obtain ⟨I, hI, hπ, hσ, e⟩ := h
  let sharp := canonicalRationalSharpFunctor.{u,v} D.chart.reductive D.chart.i D.chart.ν
    D.chart.maximal D.chart.generic
  have hs := rationalAubertSeries_support.{u,v} D.chart.reductive D.chart.i D.chart.ν
    D.chart.maximal D.chart.generic I (X := D.rep π) hI
  have hirr : ((sharp I).obj (D.rep π)).IsIrreducible :=
    canonicalRationalSharpIrreducible_of_rational.{u,v} rationalSharpIrreducible F D.chart.G
      D.chart.reductive D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic I (D.rep π) hI
  have hl := SmoothRep.hasFiniteLength_of_isIrreducible hirr
  have hπ' : (D.rep π).HasFiniteLength := SmoothRep.pullbackFunctor_preservesFiniteLength D.equiv π hπ
  have hσ' : (D.rep σ).HasFiniteLength := SmoothRep.pullbackFunctor_preservesFiniteLength D.equiv σ hσ
  have hc : D.op (ofRepresentation (D.rep π) hπ') = (-1 : ℤ) ^ I.card •
      ofRepresentation ((sharp I).obj (D.rep π)) hl :=
    canonicalRationalSharpClassFormula.{u,v} F D.chart.G D.chart.reductive D.chart.T D.chart.i
      D.chart.maximal D.chart.ν D.chart.generic
      (canonicalStandardParabolicFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
        D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength)
      I (D.rep π) hs hπ' hl
  unfold classMap at e
  rw [pullback_ofRepresentation D.equiv π hπ hπ', pullback_ofRepresentation D.equiv σ hσ hσ'] at e
  have he : ofRepresentation (D.rep σ) hσ' = ofRepresentation ((sharp I).obj (D.rep π)) hl := by
    have he' := e.symm.trans hc
    rcases neg_one_pow_eq_or ℤ I.card with hn | hn <;> simpa [hn] using he'
  obtain ⟨j⟩ := (SmoothRep.ofRepresentation_eq_irreducible_iff _ _ hσ' hirr hl).mp he
  let a := rationalAubertIsoSharp.{u,v} D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
    D.chart.generic I hs
  exact ⟨(SmoothRep.pullbackFunctor D.equiv.symm).mapIso (a ≪≫ (SmoothRep.mkIso j).symm) ≪≫
    SmoothRep.pullbackSymmIso D.equiv σ⟩

/-- The comparison on the full subcategory used for the connected action. -/
def aubertActionIso {π σ : (SmoothRep.finiteLengthProperty.{u,max (u+1) v} G).FullSubcategory}
    (h : D.IsAubertDual π.obj σ.obj) : D.aubertAction.obj π ≅ σ :=
  ObjectProperty.isoMk _ (D.iso_of_isAubertDual h).some

/-- The comparison with the packet label dual in a connected chart. -/
def packetModelIso {L : LocalGroup.{u}} (R : RationalRealization F L.X)
    (hc : ∀ x, x ∈ L.identity) (π : L.Irr.{u,max (u+1) v}) :
    R.aubertFunctor.obj (L.model π) ≅ L.model ((R.packetModels hc).dual π) :=
  (R.iso_of_isAubertDual (R.isAubertDual_model hc π)).some

/-- The isomorphism in the `AubertModel.ι` convention for a rational dual pair
on the restricting group. -/
def restrictObjIso {A : Type g} [Group A] (j : G →* A)
    {V W : Type (max (u+1) v)} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ A W) (σ : Representation ℂ A V)
    (hp : IsSmooth (π.comp j)) (hs : IsSmooth (σ.comp j))
    (lp : (SmoothRep.of _ hp).HasFiniteLength) (ls : (SmoothRep.of _ hs).HasFiniteLength)
    (h : D.IsAubertDual (SmoothRep.of _ hp) (SmoothRep.of _ hs)) :
    D.aubertAction.obj (restrictObj (SmoothRep.finiteLengthProperty G) j π hp lp) ≅
      restrictObj (SmoothRep.finiteLengthProperty G) j σ hs ls :=
  D.aubertActionIso h

end Langlands.Endoscopy.CoTempered.RationalRealization
