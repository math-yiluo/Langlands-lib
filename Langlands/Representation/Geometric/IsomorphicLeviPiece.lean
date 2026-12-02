import Langlands.Representation.Geometric.SelfIntersectionPiece
import Langlands.Representation.Geometric.FullIntersectionIrreducible
import Langlands.Representation.Exponents.FullPieceConjugatedInduction
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Full geometric-lemma pieces for isomorphic Levis -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic.GeometricLemmaIntersectionDatum

open GroupScheme

variable {k : Type u} [Field k] [TopologicalSpace k] [T2Space k]
  {G P M N Q L U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)
  (leviIso : L ≅ M)

/-- In a full piece with isomorphic source and target Levis, the conjugation
from the target Levi to the source Levi is an isomorphism. -/
def fullPieceLeviIso [IsIso D.p'] : L ≅ M :=
  haveI := D.isIso_l'_of_isIso_p'
  haveI := D.isIso_lQ'_comp_q'_of_isIso_p'_of_iso leviIso.symm
  (asIso (D.lQ' ≫ D.q')).symm ≪≫ D.φ ≪≫ asIso (D.l' ≫ D.p')

omit [T2Space k] [IsAffineHom G.X.hom]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- The isomorphism `fullPieceLeviIso` is conjugation by the double-coset
representative, as seen inside the ambient group. -/
theorem fullPieceLeviIso_comp [IsIso D.p'] :
    (D.fullPieceLeviIso leviIso).hom ≫ l ≫ p = lQ ≫ q ≫ (G.innerIso z).hom := by
  have := D.isIso_l'_of_isIso_p'
  have := D.isIso_lQ'_comp_q'_of_isIso_p'_of_iso leviIso.symm
  dsimp only [fullPieceLeviIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  simp only [Category.assoc]
  rw [D.φ_comp, ← Category.assoc D.lQ' D.q', IsIso.inv_hom_id_assoc]

/-- The full piece of the geometric lemma is the inducing representation
pulled back along conjugation if the two original Levis are isomorphic. -/
def fullPieceRepEquiv [IsIso D.p']
    (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M)) :
    letI := leviPointTopology l hl
    (D.pieceFunctor.obj ρ).ρ.Equiv
      (ρ.representation.comp (rationalPoints.map (D.fullPieceLeviIso leviIso).hom)) := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  have := D.isIso_l'_of_isIso_p'
  have := D.isIso_lQ'_comp_q'_of_isIso_p'_of_iso leviIso.symm
  have : IsIso D.q' := D.hq'.isClosedSubgroup.isIso_of_isIso_comp D.lQ'
  have : IsIso D.lQ' := IsIso.of_isIso_comp_right D.lQ' D.q'
  let E := isoParabolicInductionEquiv D.q' D.lQ' D.rQ' D.hq' D.hrQ' D.hlQ' D.hmulQ'
    ((SmoothRep.pullbackFunctor D.e).obj
      ((leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj ρ))
  let J := fullLeviJacquetEquiv D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul' ρ
  refine Representation.Equiv.mk (E.trans J) ?_
  intro m
  obtain ⟨a, rfl⟩ :=
    (rationalPoints.mapEquiv (asIso (D.lQ' ≫ D.q'))).surjective m
  have ha : rationalPoints.map (D.fullPieceLeviIso leviIso).hom
      (rationalPoints.map (D.lQ' ≫ D.q') a) =
        rationalPoints.map (D.l' ≫ D.p') (D.e a) := by
    rw [D.e_apply, ← pointMap_comp_apply, ← pointMap_comp_apply]
    simp only [fullPieceLeviIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
      IsIso.hom_inv_id_assoc]
  ext x
  change J (E ((D.pieceFunctor.obj ρ).ρ (rationalPoints.map (D.lQ' ≫ D.q') a) x)) =
    ρ.representation (rationalPoints.map (D.fullPieceLeviIso leviIso).hom
      (rationalPoints.map (D.lQ' ≫ D.q') a)) (J (E x))
  rw [ha]
  exact (congrArg J
    (isoParabolicInductionEquiv_map D.q' D.lQ' D.rQ' D.hq' D.hrQ' D.hlQ' D.hmulQ'
      _ a x)).trans
      (fullLeviJacquetEquiv_representation D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul'
        ρ (D.e a) _)

include leviIso in
/-- Every full piece has length one for irreducible inducing data and
isomorphic original Levis. -/
theorem repLength_fullPiece_eq_one [IsIso D.p']
    (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M))
    (hρ : letI := leviPointTopology l hl; ρ.representation.IsIrreducible) :
    repLength (D.pieceFunctor.obj ρ).ρ = 1 := by
  let := leviPointTopology l hl
  rw [repLength_congr (D.fullPieceRepEquiv leviIso ρ)]
  exact (FiniteLengthAssembly.length_comp_surjective _ _
    (rationalPoints.mapEquiv (D.fullPieceLeviIso leviIso)).surjective).symm.trans
      (repLength_eq_one_iff.mpr hρ)

end Langlands.Aubert.General.RepresentedParabolic.GeometricLemmaIntersectionDatum
