import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.ScalarExtensionRegular

/-! # The lattice stabilizer and prime Weil-compatible frames -/

open scoped NumberField TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Shimura.PEL

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime]

local notation "PrimePoints" =>
  D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p))

/-- Local Harris points act by similitudes of the prime scalar extension
of the regular reference space. -/
def primeFrameSimilitudeEquiv :
    PrimePointsᵐᵒᵖ ≃* ScalarExtensionSimilitudePoints A A ℚ_[p] (D.harrisHodgePELForm C) :=
  ((D.rationalInvolution.pointsEquiv (rationalPlaceCompletionEquiv p).toAlgEquiv).op).trans
    (D.harrisScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
      (D.harrisHodgePELUnit_skew C) ℚ_[p]).toMulEquiv

omit [IsCMField K] [IsScalarTower ℚ K A] in
@[simp] theorem primeFrameSimilitudeEquiv_apply (g : PrimePointsᵐᵒᵖ) (x : ℚ_[p] ⊗[ℚ] A) :
    (primeFrameSimilitudeEquiv D C p g).val.1 x = x * localPointAtPadic D p g.unop := rfl

variable {M : Type u} [AddCommGroup M] [Module ℚ_[p] M] [Module (A ⊗[ℚ] ℚ_[p]) M]
  {J : Type v} [AddCommGroup J] [Module ℚ_[p] J]
  {φ : M →ₗ[ℚ_[p]] M →ₗ[ℚ_[p]] J}

set_option quotPrecheck false in
local notation "Frame" =>
  letI := scalarExtensionAlgebraModule A A ℚ_[p]
  FormIso (A ⊗[ℚ] ℚ_[p]) (D.harrisHodgePELFormBaseChange C ℚ_[p]) φ

/-- Precompose a prime frame by the right multiplication of a local point. -/
def primeFramePrecomp (f : Frame) (g : PrimePoints) : Frame :=
  letI := scalarExtensionAlgebraModule A A ℚ_[p]
  FormIso.precomp f (primeFrameSimilitudeEquiv D C p (MulOpposite.op g))

omit [IsCMField K] [IsScalarTower ℚ K A] in
@[simp] theorem primeFramePrecomp_apply (f : Frame) (g : PrimePoints) (x : ℚ_[p] ⊗[ℚ] A) :
    (primeFramePrecomp D C p f g).1 x = f.1 (x * localPointAtPadic D p g) := rfl

omit [IsCMField K] in
/-- Two prime frames carry the reference lattice onto the same lattice
exactly when one is obtained from the other by precomposition by a point
in its stabilizer. -/
theorem primeFrames_same_latticeImage_iff {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (f f' : Frame) :
    (fun x => f.1 x) '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)) =
      (fun x => f'.1 x) '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)) ↔
      ∃ g ∈ Kp.level.subgroup, f' = primeFramePrecomp D C p f g := by
  let := scalarExtensionAlgebraModule A A ℚ_[p]
  have hi (g : PrimePoints) :
      (fun x => (primeFramePrecomp D C p f g).1 x) '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)) =
        (fun x => f.1 x) '' ((fun x => x * localPointAtPadic D p g) '' (Dat.lattice : Set _)) := by
    rw [Set.image_image]
    rfl
  constructor
  · intro h
    obtain ⟨s, hs⟩ := FormIso.exists_precomp_eq f f'
    obtain ⟨g, hg⟩ := (primeFrameSimilitudeEquiv D C p).surjective s
    have he : primeFramePrecomp D C p f g.unop = f' := by
      change FormIso.precomp f (primeFrameSimilitudeEquiv D C p (MulOpposite.op g.unop)) = f'
      rwa [MulOpposite.op_unop, hg]
    refine ⟨g.unop, (Kp.stabilizer g.unop).mpr ?_, he.symm⟩
    apply f.1.injective.image_injective
    rw [← hi, he]
    exact h.symm
  · rintro ⟨g, hg, rfl⟩
    rw [hi, (Kp.stabilizer g).mp hg]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
