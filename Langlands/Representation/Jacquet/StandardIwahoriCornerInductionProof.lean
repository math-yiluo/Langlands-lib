import Langlands.Representation.Jacquet.StandardIwahoriCornerInductionStatement
import Langlands.Representation.Jacquet.StandardIwahoriSubquotientGenerationProof
import Langlands.Representation.Hecke.FixedVectorCornerEquivalence
import Langlands.Representation.Hecke.FixedVectorSubquotientClosure

/-! # The standard Iwahori fixed-vector equivalence and its inverse -/

noncomputable section

universe uF uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Jacquet

/-- The VI.9.4 subquotient-generation corollary gives the fixed-vector equivalence
and the tensor-induction inverse in VI.10.6, Proposition (ii). -/
theorem standardIwahoriCornerInductionEquivalence :
    StandardIwahoriCornerInductionEquivalenceStatement.{uF, uV} := by
  intro F _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : T2Space F := BruhatTits.localField_t2Space F
  let : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let : NonarchimedeanGroup (rationalPoints G) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  intro S i hi ν hν hstandard K₀ hK₀ hIwasawa K hK hKK₀ hnormal hIwahori _ _ haar _
  let : (Hecke.fixedVectorGeneratedProperty.{uF, max uF uV} K).IsClosedUnderSubobjects :=
    Hecke.fixedVectorGenerated_closedUnderSubobjects_of_subquotients K
      (standardIwahoriFixedVectorSubquotientGeneration.{uF, max uF uV}
        F G hG S i hi ν hν hstandard K₀ hK₀ hIwasawa K hK hKK₀ hnormal hIwahori)
  exact ⟨Hecke.fixedVectorCornerEquivalence.{uF, uV} haar K hK,
    Hecke.fixedVectorCornerEquivalence_functor.{uF, uV} haar K hK,
    ⟨Hecke.fixedVectorCornerEquivalence_inverseIso.{uF, uV} haar K hK⟩⟩

end Langlands.Jacquet
