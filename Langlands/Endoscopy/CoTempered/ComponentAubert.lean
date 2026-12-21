import Langlands.Endoscopy.CoTempered.ComponentTransferStatement
import Langlands.Endoscopy.CoTempered.RationalAubertDualIso

/-! # Obtaining constituent compatibility from an isomorphism on the whole restriction -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

/-- On a simple representation the rational functor realizes the signed class
formula, with sign read from a cuspidal support of the representation. -/
private theorem simple_of_comparison (D : RationalRealization F G)
    (π σ : SmoothRep.{0,u,max (u+1) v} ℂ G) (hi : π.IsIrreducible) (hσ : σ.HasFiniteLength)
    (b : D.rep σ ≅ D.chart.aubertFunctor.obj (D.rep π)) :
    σ.IsIrreducible ∧ D.IsAubertDual π σ := by
  obtain ⟨I, hI⟩ := D.exists_inSeries π hi
  have hπ := SmoothRep.hasFiniteLength_of_isIrreducible hi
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
  let a := rationalAubertIsoSharp.{u,v} D.chart.reductive D.chart.i D.chart.ν D.chart.maximal
    D.chart.generic I hs
  let e : D.rep σ ≅ (sharp I).obj (D.rep π) := b ≪≫ a
  constructor
  · exact (isIrreducible_comp_continuousMulEquiv_iff σ.representation D.equiv).mp
      (SmoothRep.isIrreducible_of_iso e.symm hirr)
  · refine ⟨I, hI, hπ, hσ, ?_⟩
    unfold classMap
    rw [pullback_ofRepresentation D.equiv π hπ hπ', pullback_ofRepresentation D.equiv σ hσ hσ',
      ofRepresentation_eq_of_equiv hσ' hl (SmoothRep.equivOfIso e)]
    exact hc

private theorem simple_of_transport (D : RationalRealization F G)
    (Φ : SmoothRep.{0,u,max (u+1) v} ℂ G ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G)
    (hf : SmoothRep.PreservesFiniteLength Φ)
    (e : Φ ⋙ SmoothRep.pullbackFunctor D.equiv ≅ SmoothRep.pullbackFunctor D.equiv ⋙ D.chart.aubertFunctor.{u,v})
    (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (hi : π.IsIrreducible) :
    (Φ.obj π).IsIrreducible ∧ D.IsAubertDual π (Φ.obj π) :=
  simple_of_comparison.{u,v} D π (Φ.obj π) hi
    (hf π (SmoothRep.hasFiniteLength_of_isIrreducible hi)) (e.app π)

/-- The rational functor carries an irreducible to an irreducible rational Aubert dual. -/
theorem aubertFunctor_simple (D : RationalRealization F G)
    (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (hi : π.IsIrreducible) :
    (D.aubertFunctor.obj π).IsIrreducible ∧ D.IsAubertDual π (D.aubertFunctor.obj π) :=
  simple_of_transport.{u,v} D D.aubertFunctor.{u,v} D.aubertFunctor_preservesFiniteLength.{u,v}
    D.aubertFunctorIso.{u,v} π hi

private theorem retract {A X : SmoothRep.{0,u,v} ℂ G}
    [IsSemisimpleModule (MonoidAlgebra ℂ G) A.representation.asModule]
    (h : SmoothRep.IsSubquotient X A) : ∃ (j : X ⟶ A) (p : A ⟶ X), j ≫ p = 𝟙 X := by
  obtain ⟨B, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  let im := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom i)
  let qm := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom q)
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) B.representation.asModule :=
    IsSemisimpleModule.of_injective im hi
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property im hi qm
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property qm hq
    (LinearMap.id : X.representation.asModule →ₗ[MonoidAlgebra ℂ G] X.representation.asModule)
  let s' : X ⟶ B := SmoothRep.ofHom ((Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm s)
  let p' : A ⟶ X := SmoothRep.ofHom ((Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm p)
  refine ⟨s' ≫ i, p', ?_⟩
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  exact DFunLike.ext _ _ fun v => (LinearMap.congr_fun hp (s v)).trans (LinearMap.congr_fun hs v)

variable {H : Subgroup G} (D : RationalRealization F H)

/-- Compatibility of the full model with the connected Aubert functor on the
whole restriction. This allows either one or two irreducible constituents. -/
def RestrictsToAubertFunctor (π π' : SmoothRep.{0,u,max (u+1) v} ℂ G) : Prop :=
  Nonempty (D.aubertFunctor.obj (SmoothRep.restrictSubgroup H π) ≅ SmoothRep.restrictSubgroup H π')

/-- Functoriality on split summands supplies the constituent-wise comparison. -/
theorem aubertRestriction_of_functor (d : Aubert.Twisted.IndexTwo H)
    (π π' : SmoothRep.{0,u,max (u+1) v} ℂ G) (hi : π.IsIrreducible)
    (h : D.RestrictsToAubertFunctor π π') : D.AubertRestriction π π' := by
  let := d.normal
  let := d.finiteIndex
  let A := SmoothRep.restrictSubgroup H π
  let A' := SmoothRep.restrictSubgroup H π'
  let : IsSemisimpleModule (MonoidAlgebra ℂ H) A.representation.asModule :=
    FiniteIndexRestriction.isSemisimpleModule_asModule π.representation H hi
  obtain ⟨e⟩ := h
  intro X hx hX
  obtain ⟨j, p, hp⟩ := retract (A := A) hX
  let Φ := D.aubertFunctor.{u,v}
  let Y := Φ.obj X
  obtain ⟨hy, hdual⟩ := D.aubertFunctor_simple X hx
  refine ⟨Y, hy, SmoothRep.isSubquotient_iff_exists.mpr ?_, hdual⟩
  let i : Y ⟶ A' := Φ.map j ≫ e.hom
  let q : A' ⟶ Y := e.inv ≫ Φ.map p
  have hiq : i ≫ q = 𝟙 Y := by
    dsimp only [i, q]
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Φ.map_comp, hp, Φ.map_id]
  have left : Function.LeftInverse (SmoothRep.hom q) (SmoothRep.hom i) := fun y =>
    congrArg (fun f : Y ⟶ Y => SmoothRep.hom f y) hiq
  exact ⟨Y, i, 𝟙 Y, left.injective, fun y => ⟨y, rfl⟩⟩

end Langlands.Endoscopy.CoTempered.RationalRealization
