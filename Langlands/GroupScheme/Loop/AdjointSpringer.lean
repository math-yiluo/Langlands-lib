import Langlands.GroupScheme.Loop.ConjugatePicard
import Langlands.GroupScheme.Loop.LieSection
import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.GroupScheme.Loop.TautologicalLie

/-! # Lie integrality and conjugate stabilizers for affine Springer fibres -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor

variable {k : CommRingCat.{u}}
  {G J H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D E : SpringerDatum G}

/-- Lie coordinates on the given space, including the infinitesimal
stabilizer property needed to recover the reference section. -/
structure Adjoint (D : SpringerDatum G) where
  chart : LieChart G D.V
  centralizes : chart.SelfCentralizing

namespace Adjoint

section
variable {K : Type u} [Field K] {L : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom L.X.hom] [LocallyOfFiniteType L.X.hom]
    {b : SchemeAction L (Lie.vectorScheme L)} (hb : Lie.RepresentsAdjoint L b)
    (r : Spec (CommRingCat.of (PowerSeries k)) ⟶ Spec (CommRingCat.of K))
    (σ : Over.mk r ⟶ Lie.vectorScheme L) (U : (Lie.vectorScheme L).left.Opens)

/-- Lie coordinates on any disc specialization of the adjoint action. -/
def ofSpecialize : (specialize b r σ U).Adjoint := by
  letI := b
  let h := LieChart.exists_selfCentralizing hb
  exact ⟨h.choose.pullback r, LieChart.SelfCentralizing.pullback h.choose_spec r⟩

end

variable (d : D.Adjoint) {θ : J ⟶ G}

include d in
theorem detectedBy (ht : IsOrbitStabilizer θ D.gamma) : D.DetectedBy θ := by
  obtain ⟨j, hj⟩ := LieChart.SelfCentralizing.lift d.centralizes ht
  exact detectedBy_of_lie d.chart j hj

variable {C C' : Over (Spec (CommRingCat.of (PowerSeries k)))}
  {χ : D.V ⟶ C} {χ' : E.V ⟶ C'} [IsSeparated C.hom] [IsSeparated C'.hom]
  (F : D.CentralizerFamily J χ) (F' : E.CentralizerFamily H χ')

/-- Integrality on the full Lie algebra detects fibre membership for every
test algebra and every framed torsor. -/
theorem mem_fibre_iff (ht : IsOrbitStabilizer F.hom D.gamma)
    {A : CommAlgCat.{u} k} (x : Framed G A) :
    Quotient.mk _ x ∈ D.fibre.obj A ↔ LieIntegral d.chart F.hom x := by
  obtain ⟨j, hj⟩ := LieChart.SelfCentralizing.lift d.centralizes ht
  exact (D.mem_fibre_iff x).trans (sections_iff_lieIntegral d.chart F.hom_extends j hj)

variable [IsCommMonObj J.X] [IsCommMonObj H.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [IsSeparated D.V.hom] [IsSeparated E.V.hom]
  {e : J ≅ H} {r : 𝟙_ _ ⟶ G.X}

/-- For Lie spaces, conjugacy of the stabilizers identifies the actions
even when the two reference sections are not conjugate. -/
def actionIso (d' : E.Adjoint) (ht : IsOrbitStabilizer F.hom D.gamma)
    (ht' : IsOrbitStabilizer F'.hom E.gamma) (c : Conjugates F.hom F'.hom e r) :
    Picard.ActionIso (F.functorAction Set.univ) (F'.functorAction Set.univ) :=
  Conjugates.actionIso F F' c (d.detectedBy ht) (d'.detectedBy ht')

end Adjoint

end Langlands.GroupScheme.Loop.SpringerDatum
