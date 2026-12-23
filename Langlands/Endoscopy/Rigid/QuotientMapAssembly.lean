import Langlands.Endoscopy.Rigid.QuotientMapSurjective
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof

/-! # Kaletha's Proposition 3.6 from Proposition 3.2 and the surjective level projections -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.QuotientMap

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- `QuotientMapStatement` (Kaletha, Proposition 3.6, with the errata's proof of surjectivity)
follows from `ClassMapStatement` (Proposition 3.2; only its surjectivity clause is used) and
`LevelProjSurjectiveStatement` (the projections `u(K) → u_{E/F,n}(K)` are surjective). -/
theorem quotientMapStatement_of_classMap (hCM : ClassMapStatement.{u})
    (hL : LevelProjSurjectiveStatement.{u}) : QuotientMapStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW G Z Q _ _ z _ hz hfin q hqs hker
  refine ⟨quotientMap_surjective_of_classMap ?_ F K inv hinv W hW G Z Q z hz hfin q hqs hker,
    fun x => fibre_of_levelProjSurjective hL hinv W z hz q hqs hker x⟩
  intro F K _ _ _ _ inv hinv W hW s ξ hs hps hξ A _ _ _ hA c hc
  exact (hCM F K inv hinv W hW s ξ hs hps hξ A hA).1 c hc

/-- `QuotientMapStatement` follows from `ClassMapStatement` alone, with the surjectivity of the
level projections supplied by `levelProjSurjective`. -/
theorem quotientMapStatement_of_classMap' (hCM : ClassMapStatement.{u}) :
    QuotientMapStatement.{u} :=
  quotientMapStatement_of_classMap hCM levelProjSurjective

end Langlands.Endoscopy.Rigid.QuotientMap
