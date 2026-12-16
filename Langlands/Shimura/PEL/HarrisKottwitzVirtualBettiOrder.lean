import Langlands.Shimura.PEL.HarrisKottwitzVirtualLatticeOrder
import Langlands.Shimura.PEL.HarrisKottwitzVirtualQuadraticEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMPeriod

/-! # The rational change of basis for a CM period frame -/

noncomputable section
open Module NumberField Langlands.AbelianScheme
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzDual

namespace CrystalPeriod

variable {L : Type} [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℚ L]
    {M : Type} [Field M] [NumberField M] [Algebra L M]
    {I : Type} (b : Basis I L M)
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {τ : L →+* ℂ} {C : WittClosure p k} {θ : ℂ →+* PadicAlgCl p} (Q : WittQuadratic C θ τ)

omit [PerfectRing k p] [Algebra.IsQuadraticExtension ℚ L] in
private theorem irrational_x (q : ℚ) : algebraMap ℚ L q ≠ (Q.x : L) := by
  intro hq
  have h : τ Q.x = ComplexEmbedding.conjugate τ Q.x := by rw [← hq]; simp
  apply Q.unit.ne_zero
  apply IsFractionRing.injective (WittVector p k) (FractionRing (WittVector p k))
  apply (algebraMap _ (AlgebraicClosure (FractionRing (WittVector p k)))).injective
  rw [map_zero, map_zero, map_sub, map_sub, ← Q.first, ← Q.second, h, sub_self]

/-- The rational basis underlying the two blocks of the quadratic evaluation matrix. -/
def jointFieldBasis : Basis (I ⊕ I) ℚ M :=
  quadraticBasis b (Q.x : L) (irrational_x Q)

omit [PerfectRing k p] in
theorem jointFieldBasis_apply (i : I ⊕ I) : jointFieldBasis b Q i = jointFamily b Q i :=
  quadraticBasis_apply b (Q.x : L) (irrational_x Q) i

end CrystalPeriod

namespace WittQuadratic

private local instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] :
    CharZero (FractionRing (WittVector p k)) := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

/-- At a prime interchanging the two quadratic embeddings, the change from the
field basis to integral period coordinates has even order in the Witt field. -/
def BettiOrderStatement
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra L M]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {τ : L →+* ℂ} {θ : ℂ ≃+* PadicAlgCl p} {C : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic C θ.toRingHom τ) (T : VirtualCMModel θ r g)
    (u : ComplexExponentialSystem) (f : u.RegularPeriodFrame T.complexAction)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I L M)
    (w : Basis (I ⊕ I) ℤ (u.obj T.complexFibre).periodLattice) : Prop :=
  letI := u.periodModule T.complexAction
  letI := u.periodModule_isScalarTower T.complexAction
  let D := (LinearMap.toMatrix (CrystalPeriod.jointFieldBasis b Q) (w.baseChange ℚ)
    (f.restrictScalars ℚ).toLinearMap).det
  frobeniusPerm L p θ.toRingHom τ ≠ τ → D ≠ 0 ∧
    Even (wittOrder p k (algebraMap ℚ (FractionRing (WittVector p k)) D))

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
