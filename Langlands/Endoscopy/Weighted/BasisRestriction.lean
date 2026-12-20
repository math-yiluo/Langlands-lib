import Langlands.Endoscopy.Weighted.LeviRegrouping
import Langlands.Endoscopy.Weighted.WeightedShift
import Langlands.LinearAlgebra.GMFamilyDescentVolume
import Mathlib.Basic.Real.Sign

/-! # Restricting the signed root basis formula to an intermediate center -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm Unramified
universe u v r

namespace BasisRestriction

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω Ω' I : Type} [Fintype Ω] [Fintype Ω'] [Fintype I]
  {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Ordered tuples with the multiplicity of orderings divided out. -/
def moment (n : ℕ) (x : Ω → E) (z : Ω → ℂ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ f : Fin n → Ω, (gramVolume (x ∘ f) : ℂ) * ∏ j, z (f j)

/-- Restrict the ambient root list to the subspace `U`. -/
def onFlat (U : Submodule ℝ E) (x : Ω → E) (z : Ω → ℂ) : ℂ :=
  moment (finrank ℝ U) x (fun i => if x i ∈ U then z i else 0)

/-- Unordered independent subsets of cardinality `n` in `U`. -/
abbrev Index (U : Submodule ℝ E) (n : ℕ) (x : Ω → E) :=
  {s : Finset Ω // s.card = n ∧ (∀ i ∈ s, x i ∈ U) ∧ LinearIndependent ℝ (fun i : s => x i)}

variable {U : Submodule ℝ E} {n : ℕ} {x : Ω → E}

def enumerate (s : Index U n x) : Fin n → Ω :=
  fun j => ((Fintype.equivFinOfCardEq (α := ↥s.val) (by simpa using s.prop.1)).symm j).val

/-- Product of the signed covolume and the logarithmic monomial, summed
once per basis. Each `ρ i` is a real multiple of the root vector `x i`
in the application. -/
def basisSum (U : Submodule ℝ E) (x ρ : Ω → E) (χ : Ω → I → ℤ) (S : Finset (I → ℤ))
    (h : ∀ s : Index U (finrank ℝ U) x, Permitted S (χ ∘ enumerate s)) : BasisSum S where
  rank := finrank ℝ U
  Family := Index U (finrank ℝ U) x
  roots s := χ ∘ enumerate s
  permitted := h
  scalar s := gramVolume (ρ ∘ enumerate s) *
    ∏ j, Real.sign ⟪x (enumerate s j), ρ (enumerate s j)⟫

def weight (χ : Ω → I → ℤ) (c : Ω → ℝ) (a : Torus F I) (i : Ω) : ℂ :=
  (c i : ℂ) * monomial (fun _ : Fin 1 => χ i) a

/-- The ordered moment computes the signed coefficient including the case
of vanishing `ρ` and the rank zero convention. -/
def SignedBasisStatement : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω I : Type) [Fintype Ω] [Fintype I] (U : Submodule ℝ E) (x : Ω → E) (c : Ω → ℝ)
    (χ : Ω → I → ℤ) (S : Finset (I → ℤ))
    (h : ∀ s : Index U (finrank ℝ U) x, Permitted S (χ ∘ enumerate s))
    (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (a : Torus F I),
    (basisSum U x (fun i => c i • x i) χ S h).value a = onFlat U x (weight χ c a)

/-- Group roots with identical images. -/
def GroupStatement : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (q : Ω → Ω') (n : ℕ) (y : Ω' → E) (z : Ω → ℂ),
    moment n (y ∘ q) z = moment n y (fun j => ∑ i with q i = j, z i)

variable {ι : Type u} [SemilatticeSup ι] [OrderBot ι] [FiniteDimensional ℝ E]

def degree (D : LeviSpaces ι E) (L R : ι) : ℕ :=
  finrank ℝ (D.relative R) - finrank ℝ (D.relative L)

/-- Only spans of independent tuples of the relevant length are required. -/
def HasFlats (D : LeviSpaces ι E) (L R : ι) (x : Ω → E) : Prop :=
  (∀ i, x i ∈ D.relative R) ∧ ∀ f : Fin (degree D L R) → Ω, LinearIndependent ℝ (x ∘ f) →
    ∃ B, B ≤ R ∧ Submodule.span ℝ (Set.range (x ∘ f)) = D.relative B

/-- The determinant of addition converts the volume of each basis into
the volume of its projection to the smaller center. -/
def ProjectionStatement : Prop :=
  ∀ (ι : Type u) [SemilatticeSup ι] [OrderBot ι] [Fintype ι]
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E) (L R : ι), L ≤ R → ∀ (Ω : Type) [Fintype Ω] (x : Ω → E),
    HasFlats D L R x → ∀ z : Ω → ℂ,
    D.inducedCoefficient L R (fun B => onFlat (D.relative B) x z) =
      moment (degree D L R) (fun i => (D.relative L)ᗮ.starProjection (x i)) z

/-- The induced `ρ` vectors are sums of projections. A vanishing restriction
can be indexed by a dummy zero vector, with no character condition there. -/
def RestrictionStatement : Prop :=
  ∀ (ι : Type u) [SemilatticeSup ι] [OrderBot ι] [Fintype ι]
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E) (L R : ι), L ≤ R →
    ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (q : Ω → Ω') (x : Ω → E) (y : Ω' → E)
      (c : Ω → ℝ) (d : Ω' → ℝ), HasFlats D L R x →
    (∀ i, (D.relative L)ᗮ.starProjection (x i) = y (q i)) →
    (∀ j, d j • y j = ∑ i with q i = j, (D.relative L)ᗮ.starProjection (c i • x i)) →
    ∀ (I K : Type) [Fintype I] [Fintype K] (χ : Ω → I → ℤ) (ψ : Ω' → K → ℤ)
      (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (a : Torus F I) (b : Torus F K), (∀ i, y (q i) ≠ 0 → eval (χ i) a = eval (ψ (q i)) b) →
    D.inducedCoefficient L R (fun B => onFlat (D.relative B) x (weight χ c a)) =
      onFlat (D.relative R ⊓ (D.relative L)ᗮ) y (weight ψ d b)

end BasisRestriction

open BasisRestriction in
def BasisRestrictionStatement : Prop :=
  SignedBasisStatement.{v,r} ∧ GroupStatement.{v} ∧ ProjectionStatement.{u,v} ∧
    RestrictionStatement.{u,v,r}

end Langlands.Endoscopy.Weighted
