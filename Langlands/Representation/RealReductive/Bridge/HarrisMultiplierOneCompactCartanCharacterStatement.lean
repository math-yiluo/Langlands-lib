import Langlands.Shimura.PEL.HarrisEllipticWeylDenominator
import Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction
import Langlands.Shimura.PEL.HarrisUnitaryShiftedParameter

/-! # Harish-Chandra's discrete-series character on the compact Cartan subgroup of the
multiplier-one Harris group, in Harish-Chandra's normalization

Harish-Chandra's formula for the character of a discrete series on the regular elements of a
compact Cartan subgroup (Harish-Chandra, *Discrete series II*, 1966, §41, Theorem 16, p. 96;
Knapp 1986, Theorem 12.7, p. 436), for the irreducible summands of the restriction of a Harris
discrete series to the multiplier-one subgroup `H = ker ν`, written with the Harish-Chandra
parameter `λ`, the roots positive on `λ`, their half-sum `δ` and the characters `ξ_{wλ - δ}`
of the diagonal torus. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {I : Type*} [Fintype I] {n : ℕ}

/-- The half-sum `δ` of the roots `e_a - e_b` (`a ≠ b`) of the diagonal torus of
`∏_τ GL_n` that are positive on the weight `lam`, that is with `lam τ a > lam τ b`, in
every block `τ`. Its coordinate `(τ, c)` is half the number of positive roots `e_c - e_b`
minus half the number of positive roots `e_a - e_c`. -/
def harrisPositiveHalfSum (lam : I → Fin n → ℝ) : I → Fin n → ℝ :=
  fun τ c => (∑ a, ∑ b, if lam τ b < lam τ a then
      ((if c = a then 1 else 0) - (if c = b then 1 else 0) : ℝ) else 0) / 2

/-- The product `∏_{α > 0} (1 - ξ_{-α})` over the roots `α = e_a - e_b` positive on `lam`,
at the point of the diagonal torus with diagonal entries `x`: the character `ξ_{-α}` takes
the value `x τ b / x τ a` there. -/
def harrisPositiveRootProduct (lam : I → Fin n → ℝ) (x : I → Fin n → ℂ) : ℂ :=
  ∏ τ, ∏ a, ∏ b, if lam τ b < lam τ a then 1 - x τ b / x τ a else 1

/-- The complex-power monomial `∏_{τ, c} x_{τ, c} ^ {m τ c}` in the diagonal entries `x`, for
a real coordinate weight `m`. For an integral weight `m` the powers are integral powers, and
at a point of the diagonal torus the monomial is the value `ξ_m(x)` of the torus character
of weight `m`; for a nonintegral weight it is not a character of the torus. -/
def harrisTorusCharacter (m : I → Fin n → ℝ) (x : I → Fin n → ℂ) : ℂ :=
  ∏ τ, ∏ c, x τ c ^ ((m τ c : ℝ) : ℂ)

end Weights

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "I" => (E →+* ℝ)
local notation "ε" => (-1 : ℂ) ^ (n - 1)
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

/-- Harish-Chandra's character formula, in his normalization, for an irreducible summand of
the restriction to the multiplier-one group `H` of a discrete series of the Harris
similitude group.

Let `P` be a discrete series with central character `χ⁻¹` and `S` an irreducible
`(𝔤, K)`-submodule of its compact-finite vectors, on whose Hilbert closure `H` acts by
`harrisSummandAction`, and suppose that in every matrix block `τ` the Gelfand central
elements act on `S` by the lower Verma central character of the weight `ν τ`. Then there
is a Harish-Chandra parameter `lam`: in every block `lam τ` has distinct entries, differs
from `ρ = ((n - 1)/2 - c)_c` by an integral weight, and is a permutation of
`(ν τ c + c - (n - 1)/2)_c`; and every regular character function `Ψ` of the action takes,
at every element of `H` whose matrices are diagonal with distinct entries `d`, the value
`(-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{w lam - δ}(d) / ∏_{α > 0} (1 - ξ_{-α}(d))`, where the
positive roots are those positive on `lam`, `δ` is their half-sum, `W_K` is the signature
subgroup `harrisSignatureWeylSubgroup` acting by `(w lam)_c = lam_{w⁻¹ c}`, and
`det(w)` is `harrisWeylSign`. -/
def HarrisMultiplierOneCompactCartanCharacterStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite I
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsDiscreteSeries μ)
      (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
      (S : Submodule ℂ P.finitePart.toSubmodule)
      (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
      IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
        (restrictLieAction P.lie S hL) →
      ∀ ν : I → Fin n → ℂ,
        (∀ (τ : I) (k : ℕ), lift ((restrictLieAction P.lie S hL).comp j)
            (harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k)) =
          VermaShifted.character n (ν τ)
            ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1) →
        let R₀ := harrisSummandAction P hP.1 hχ S hK hL
        letI : CompleteSpace (harrisSummandClosure P S) :=
          (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
        ∃ lam : I → Fin n → ℝ,
          (∀ τ, Function.Injective (lam τ)) ∧
          (∀ τ c, ∃ m : ℤ, lam τ c = (m : ℝ) + (((n : ℝ) - 1) / 2 - (c.val : ℝ))) ∧
          (∀ τ, ∃ s : Equiv.Perm (Fin n), ∀ c,
            ((lam τ (s c) : ℝ) : ℂ) = ν τ c + (c.val : ℂ) - ((n : ℂ) - 1) / 2) ∧
          ∀ Ψ : H → ℂ, IsMultiplierOneRegularCharacter D C (fun g => R₀ g) μ χ Ψ →
            ∀ (g : H) (d : I → Fin n → ℂˣ), (∀ τ, Function.Injective (d τ)) →
              (∀ τ, pointMatrices D C g.val τ = Matrix.diagonal (fun i => (d τ i : ℂ))) →
              Ψ g = ε * (∑ k : harrisSignatureWeylSubgroup C.distinguished (hn),
                  harrisWeylSign ℂ k.val *
                    harrisTorusCharacter
                      (fun τ c => lam τ ((k.val τ).symm c) - harrisPositiveHalfSum lam τ c)
                      (fun τ c => (d τ c : ℂ))) /
                harrisPositiveRootProduct lam (fun τ c => (d τ c : ℂ))

end Langlands.RealReductive.Bridge
