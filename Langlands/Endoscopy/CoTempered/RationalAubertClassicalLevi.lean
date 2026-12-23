import Langlands.Endoscopy.CoTempered.RationalAubertLeviModels
import Langlands.Endoscopy.CoTempered.RationalAubertConjugation
import Langlands.Representation.Aubert.General.RationalFiniteLengthDuality

/-! # The connected induction comparison in classical Levi coordinates -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

namespace RationalRealization
variable (D : RationalRealization F G)

/-- Form the opposite by the inverse cocharacter in the chart. Keep the given
subgroups and the given decomposition on the original side. -/
def withOpposite {P M U : Subgroup G} (d : IsSemidirectDecomposition P M U)
    (c : IsClosed (U : Set G)) (K : Finset D.chart.Roots)
    (hp : ∀ y, y ∈ parabolic D.chart.i D.chart.ν K ↔ D.equiv y ∈ P)
    (hm : ∀ y, y ∈ levi D.chart.i D.chart.ν K ↔ D.equiv y ∈ M)
    (hu : ∀ y, y ∈ unipotent D.chart.i D.chart.ν K ↔ D.equiv y ∈ U) :
    D.OppositeParabolicData :=
  let z := standardCocharacterForDuality D.chart.i D.chart.ν standardCocharacter
    D.chart.reductive D.chart.maximal D.chart.generic K
  { K := K
    ζ := z.val
    standard := z.property
    P := P
    M := M
    U := U
    oppositeP := (oppositeParabolic D.chart.i z.val).comap D.equiv.symm.toMonoidHom
    oppositeU := (oppositeUnipotent D.chart.i z.val).comap D.equiv.symm.toMonoidHom
    decomp := d
    closed := c
    oppositeDecomp := by
      have hM : M = D.standardM K := by
        ext x
        obtain ⟨y, rfl⟩ := D.equiv.surjective x
        exact (hm y).symm.trans (D.mem_standard (levi D.chart.i D.chart.ν K) y)
      rw [hM]
      exact comap_decomposition (opposite_isSemidirectDecomposition D.chart.i D.chart.ν
        standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic K
        z.val z.property) D.equiv.symm
    oppositeClosed := (isClosed_oppositeUnipotent_localField D.chart.i z.val).preimage
      D.equiv.symm.continuous
    pointP := hp
    pointM := hm
    pointU := hu
    pointOppositeP := D.mem_standard _
    pointOppositeU := D.mem_standard _ }

private def actionIso {A B : SmoothRep.{0,u,v} ℂ G ⥤ SmoothRep.{0,u,v} ℂ G}
    (a : A ≅ B) (hA : PreservesFiniteLength A) (hB : PreservesFiniteLength B) :
    finiteLengthAction A hA ≅ finiteLengthAction B hB :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (a.app X.obj))
    (fun f => ObjectProperty.hom_ext _ (a.hom.naturality f.hom))

/-- The change of chart on the full finite-length category. -/
def aubertActionConjugateIso (x : D.chart.X) :
    (D.conjugate x).aubertAction.{u,v} ≅ D.aubertAction.{u,v} :=
  actionIso (D.aubertFunctorConjugateIso.{u,v} x)
    (D.conjugate x).aubertFunctor_preservesFiniteLength D.aubertFunctor_preservesFiniteLength

namespace OppositeParabolicData
variable {D} {x : D.chart.X} (P : OppositeParabolicData (D.conjugate x))
    {Z : Type u} [Group Z] [TopologicalSpace Z] (e : P.M ≃ₜ* Z)
    [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Use the original ambient chart and a separate model of the Levi. -/
def conjugateRealizedOppositeIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    P.realizedInductionAction.{u,v} e ⋙ D.aubertAction.{u,v} ≅
      (P.realizeLevi e).aubertAction.{u,v} ⋙ P.realizedOppositeInductionAction.{u,v} e :=
  Functor.isoWhiskerLeft (P.realizedInductionAction.{u,v} e)
    (D.aubertActionConjugateIso x).symm ≪≫ P.realizedOppositeInductionIso e h

end OppositeParabolicData
end RationalRealization

namespace ClassicalLevi.RationalData
variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E] {P : Subgroup G}
    {L : ClassicalLevi E P} {D : RationalRealization F G} (R : L.RationalData D)

/-- The opposite pair determined by the standardization of the classical Levi. -/
def oppositeData : (D.conjugate R.x).OppositeParabolicData :=
  (D.conjugate R.x).withOpposite L.decomp L.closed R.J R.standardP R.standardM R.standardU

/-- The connected Levi realized on the product used for inducing coefficients. -/
abbrev productLevi := R.oppositeData.realizeLevi L.equiv

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- Compare induction from the given classical parabolic to induction from its
opposite, using the original Aubert action of `D` and coefficients on `GL × H`. -/
def productOppositeInductionIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    R.oppositeData.realizedInductionAction.{u,v} L.equiv ⋙ D.aubertAction.{u,v} ≅
      R.productLevi.aubertAction.{u,v} ⋙
        R.oppositeData.realizedOppositeInductionAction.{u,v} L.equiv :=
  R.oppositeData.conjugateRealizedOppositeIso L.equiv h

end ClassicalLevi.RationalData
end Langlands.Endoscopy.CoTempered
