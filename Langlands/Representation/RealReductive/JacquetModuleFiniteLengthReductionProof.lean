import Langlands.Algebra.HarishChandra.VermaCentralFibre
import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.JacquetModuleFiniteLengthReductionStatement
import Langlands.Representation.RealReductive.JacquetModuleLieStable
import Langlands.Representation.RealReductive.JacquetModuleSplitCartan
import Langlands.Representation.RealReductive.LieAlgebraCentralRadical

/-! # The finite length of the Jacquet module from its inputs: proof -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra

universe u v w

/-- Two weights of a split Cartan subalgebra with the same values on the root-reflection-invariant
polynomials lie in one orbit of the root reflection group, granted that this group is finite and
that invariant polynomials separate the orbits of finite groups. -/
theorem exists_rootReflection_eq_of_invariantEvaluation
    (hinv : Langlands.Algebra.InvariantEvaluationStatement.{0, u, u})
    {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [Finite (rootReflectionGroup H)] (Λ Λ' : H →ₗ[ℂ] ℂ)
    (h : ∀ q ∈ reflectionInvariantSubalgebra H,
      SymmetricAlgebra.lift Λ q = SymmetricAlgebra.lift Λ' q) :
    ∃ s : rootReflectionGroup H, s.1 Λ = Λ' :=
  (hinv ℂ H (rootReflectionGroup H) (rootReflectionGroup H).subtype Λ Λ').1
    fun q hq => h q hq

/-- Casselman's theorem, the splitness of Cartan subalgebras, the Harish-Chandra isomorphism, the
finiteness of the root reflection group and the separation of orbits by invariant polynomials
imply the finite length of the Jacquet module. -/
theorem jacquetModuleFiniteLengthReduction :
    JacquetModuleFiniteLengthReductionStatement.{u, v, w} := by
  intro hcas hsplit hhc hW hinv 𝔸 _ _ _ _ _ G _ _ _ R hinner P hP X hadm hfg
  refine ⟨GKModule.isLieStableDual_jacquetModule P X, ?_⟩
  have hfd : FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1) := by
    rcases subsingleton_or_nontrivial X.Space with h | h
    · infer_instance
    · exact (hcas 𝔸 G R hinner P hP X hadm hfg h).1
  have : LieAlgebra.HasCentralRadical ℝ R.lieAlgebra := R.hasCentralRadical_lieAlgebra
  have hrad : LieAlgebra.HasCentralRadical ℂ R.complexLieAlgebra :=
    Langlands.Algebra.LieCentralRadical.hasCentralRadical_baseChange_restrictScalars
      (k := ℝ) (F := ℝ) (K := ℂ) (L := R.lieAlgebra)
  exact GKModule.wellFounded_jacquetSubmodules_of_cartan P X hfg
    (isEnvelopingCenterFinite_of_admissible R X.compatible hadm
      fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hinner (k : G) z hz)
    (fun H hH => hsplit _ H hH)
    (fun H hC Y hY χ => by
      obtain ⟨hc, hhcH⟩ := hhc _ H hC
      obtain ⟨B⟩ := hC.nonempty_weightBasis
      have := hW ℂ R.complexLieAlgebra H hC.isLieAbelian hC.iSup_weightSpace_eq_top
      exact finite_vermaCentralFibre hC B hY hc (hhcH B Y hY)
        (exists_rootReflection_eq_of_invariantEvaluation hinv H) χ)

end Langlands.RealReductive
