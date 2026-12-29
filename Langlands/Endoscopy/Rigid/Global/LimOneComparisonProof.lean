import Langlands.ClassFieldTheory.Global.LatticeNormExtensionProof
import Langlands.Endoscopy.Rigid.Global.GeometricNormExtensionProof
import Langlands.Endoscopy.Rigid.Global.CharacterObstructionReduction
import Langlands.Endoscopy.Rigid.Global.CokernelCompactnessProof
import Langlands.Endoscopy.Rigid.Global.CanonicalClassUniqueness

/-!
The degree-one comparison of derived inverse limits and the uniqueness
assertion in Kaletha, *Global rigid inner forms*, Proposition 3.5.2.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

namespace LevelFirst

/-- Vanishing of all the character evaluations forces equivariant extension. -/
theorem characterObstruction : CharacterObstructionStatement.{u} :=
  characterObstruction_of_extension Langlands.ClassFieldTheory.Global.latticeNormExtension
    GeometricAdeles.geometricNormExtension

/-- Every nontrivial cokernel class is detected by a character cocycle. -/
theorem cokernelDetection : CokernelDetectionStatement.{u} :=
  cokernelDetection_of_obstruction characterObstruction

/-- The two arithmetic properties of the degree-one cokernels. -/
theorem cokernelArithmetic : CokernelArithmeticStatement.{u} :=
  ⟨cokernelCompactness, cokernelDetection⟩

end LevelFirst

/-- Injectivity of the degree-one derived-limit comparison. -/
theorem limOneInjectivity : LimOneInjectivityStatement.{u} :=
  LevelFirst.injectivity_of_detection LevelFirst.cokernelDetection

/-- Both directions of the degree-one comparison, in cocycle form. -/
theorem limOneComparison : LimOneComparisonStatement.{u} :=
  ⟨limOneInjectivity, limOneSurjectivity⟩

/-- The prescribed finite and adelic images determine at most one global class. -/
theorem BandH2.IsCanonical.unique {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F} (hS : S.Admissible ι)
    {ξ η : BandH2 ι} (hξ : ξ.IsCanonical S) (hη : η.IsCanonical S) : ξ = η :=
  hξ.unique_of_limOneInjectivity limOneInjectivity hS hη

end Langlands.Endoscopy.Rigid.Global
