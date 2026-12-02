import Langlands.Cohomology.Weights.PowerSums
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange
import Mathlib.LinearAlgebra.Trace

/-! # The trace of Kottwitz's local spherical test function -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU uL uV uΩ

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual LevelHecke Langlands.Cohomology.Weights

section HeckeTrace

variable {G : Type*} [Group G] {J : Subgroup G}
variable {L : Type uL} [Field L] [CharZero L]

/-- Read the rational function in the coefficient field of the representation. -/
def rationalHeckeCoefficients (f : LevelHeckeAlgebra ℚ J) : HeckeSpace L J J := by
  refine ⟨f.1.mapRange (algebraMap ℚ L) (map_zero _), ?_⟩
  intro k
  apply Finsupp.ext
  intro q
  change Induction.permutation L G (G ⧸ J) L (k : G)
      (f.1.mapRange (algebraMap ℚ L) (map_zero _)) q = _
  rw [Induction.permutation_apply]
  simp only [Finsupp.mapRange_apply]
  apply congrArg (algebraMap ℚ L)
  have hf := DFunLike.congr_fun (f.property k) q
  change Induction.permutation ℚ G (G ⧸ J) ℚ (k : G) f.1 q = f.1 q at hf
  rwa [Induction.permutation_apply] at hf

variable {V : Type uV} [AddCommGroup V] [Module L V] (ρ : Representation L G V)

/-- The actual Hecke action on the fixed vectors for the level of the function. -/
def sphericalHeckeAction (f : LevelHeckeAlgebra ℚ J) : Module.End L (fixedVectors ρ J) :=
  heckeAct ρ J J (rationalHeckeCoefficients f)

/-- The trace of the spherical Hecke action, in the coefficient field. -/
def sphericalHeckeTrace (f : LevelHeckeAlgebra ℚ J) : L :=
  LinearMap.trace L (fixedVectors ρ J) (sphericalHeckeAction ρ f)

/-- Applying the coefficient embedding to the trace gives the trace of the
same operator on the scalar-extended spherical component. -/
theorem sphericalHeckeTrace_baseChange (f : LevelHeckeAlgebra ℚ J)
    (Ω : Type uΩ) [Field Ω] [Algebra L Ω] [Module.Finite L (fixedVectors ρ J)] :
    LinearMap.trace Ω (Ω ⊗[L] fixedVectors ρ J) ((sphericalHeckeAction ρ f).baseChange Ω) =
      algebraMap L Ω (sphericalHeckeTrace ρ f) :=
  LinearMap.trace_baseChange _ Ω

end HeckeTrace

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

/-- Kottwitz's local spherical trace in the ordinary Hecke convention. The
trace of `f_j` over the coefficient field has the prescribed root power sum
in every splitting field and in every complex realization. -/
def SphericalTraceIdentity (B : SphericalBaseChange hΦ D)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n) : Prop :=
  IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
  ∀ (L : Type uL) [Field L] [CharZero L]
    (π : SmoothRep.{uL, w, uV} L (LocalPoints σ (rationalPrimePlace p))),
    π.IsAdmissible →
    ∀ (s : SqrtPrime (rationalPrimePlace p) (AlgebraicClosure L)) (P : Polynomial L),
      IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P →
      let tr := sphericalHeckeTrace π.representation B.fj
      (∀ (Ω : Type uΩ) [Field Ω] [Algebra L Ω], (P.map (algebraMap L Ω)).Splits →
        algebraMap L Ω tr = rootPowerSum (P.map (algebraMap L Ω)) j) ∧
      ∀ ι : L →+* ℂ, ι tr = rootPowerSum (P.map ι) j

end Langlands.Shimura.KottwitzLocal
