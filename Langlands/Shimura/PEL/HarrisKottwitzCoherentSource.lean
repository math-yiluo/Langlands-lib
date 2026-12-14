import Langlands.Geometry.FormalGroup.CartierCoherentPairing
import Langlands.Geometry.FormalGroup.DieudonneCoherentDual
import Langlands.Geometry.FormalGroup.FiniteDieudonneProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod

/-! # A finite source with duality compatible with Cartier evaluation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

open AlgebraicGeometry CategoryTheory
universe u
namespace Langlands.FiniteDieudonneModule
open DieudonneCovectors DieudonneCovectors.CartierDual FiniteDieudonneRealization
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual
open private inverse_twist from Langlands.Geometry.FormalGroup.CartierPairingReductionProof
attribute [local instance] coordinateCharP

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (h : PrimitiveAffinePointReconstructionStatement p k) [IsAlgClosed k]
local notation "H[" T "]" => coherentPairing p k h T
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "F[" T "]" => DieudonneCovectors.frobenius p k A[T]
local notation "V[" T "]" => DieudonneCovectors.verschiebung p k A[T]

/-- The primitive finite realization admits a natural duality respecting evaluation. -/
theorem realization_coherentDual : Nonempty (realization h).CoherentDual := by
  obtain ⟨e, _, he⟩ := WittCovector.perfectFieldCovector p k
  refine ⟨⟨fun T => (H[T]).trans e.congrRight, ?_, ?_, ?_⟩⟩
  · intro T y x z
    change (e (H[T] y (V[T] x)) = fractionClass z → e (H[T] (F[T.dual] y) x) = _) ∧
      (e (H[T] y (F[T] x)) = fractionClass z → e (H[T] (V[T.dual] y) x) = _)
    rw [coherentPairing_F,coherentPairing_V,dualF_apply,dualV_apply]
    exact ⟨fun hz => (he _ z hz).1,fun hz => inverse_twist p k e (fun a w ha => (he a w ha).1) _ z hz⟩
  · intro T U f y
    apply LinearMap.ext
    intro x
    change e (H[U] (pullbackCovector p k (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) y) x) =
      e (H[T] y (pullbackCovector p k f x))
    rw [coherentPairing_natural p k h T U f, LinearMap.comp_apply]
  · intro T
    refine ⟨schemeEvaluation T,schemeEvaluation_pairing T,?_⟩
    intro z y
    change e (H[T.dual] z y) = e (H[T] y
      (pullbackCovector p k (G := T.G) (H := T.dual.dual.G) (schemeEvaluation T) z))
    rw [pullback_schemeEvaluation,coherentPairing_bidual]

end Langlands.FiniteDieudonneModule

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
open DieudonneCovectors FiniteDieudonneModule

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- Finite data for the period construction, using the primitive realization. -/
def primitiveSource : FiniteSource p k :=
  let h := primitiveAffinePointReconstruction p k
  ⟨FiniteDieudonneModule.realization h, realization_frobenius h, realization_dual h,
    (realization_cotangent h).1, (realization_cotangent h).2⟩

theorem primitiveSource_coherentDual [IsAlgClosed k] : Nonempty (primitiveSource p k).D.CoherentDual :=
  realization_coherentDual (primitiveAffinePointReconstruction p k)

theorem exists_coherentSource [IsAlgClosed k] : ∃ d : FiniteSource p k, Nonempty d.D.CoherentDual :=
  ⟨primitiveSource p k, primitiveSource_coherentDual p k⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
