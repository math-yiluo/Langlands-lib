import Langlands.Stabilization.Global.HeckeDiscrete
import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.TraceFormula.NormOneLeviInduction
import Langlands.Global.AdelicFunctoriality.Norm

/-! # The pair of spectral labels attached to a global linear parameter -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u

/-- The ambient parameters. The involution in `A` is duality over the base
field and conjugate duality over a quadratic extension. -/
abbrev LinearParameters (A : CuspidalData.{u}) (N : ℕ) :=
  {ψ : OfDegree A N // SelfDual A ψ.val}

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ}

namespace LinearParameters

/-- Cuspidal parameters on the unramified Weil quotient, used only at
places where the given cuspidal class is unramified. -/
abbrev Localizations (A : CuspidalData.{u}) :=
  ∀ m, A.Class m → LRep .nonarchimedean UnramifiedWeil m

/-- Characteristic polynomial of the Frobenius matrix with the shifts of
the Arthur factor, using geometric Frobenius of norm `q⁻¹`. -/
def polynomial (φ : Localizations A) (q : ℕ) (ψ : LinearParameters A N) : Polynomial ℂ :=
  (ψ.val.val.map fun b =>
    ((exponents b.n).map fun e =>
      Matrix.charpoly (((Real.rpow q (-(e : ℝ)) : ℝ) : ℂ) •
        (lWeil (φ b.m b.label).val frobenius).val)).prod).prod

/-- Add the half-sum of positive roots to a highest weight. -/
def shifted {n : ℕ} (weight : Fin n → ℂ) (i : Fin n) : ℂ :=
  weight i + (((n : ℂ) - 1) / 2 - i.val)

/-- At a complex embedding, take the multiset union over all shifted
cuspidal coordinates and all exponents of each Arthur factor. -/
def coordinates (μ : ∀ m, A.Class m → Fin m → ℂ) (ψ : LinearParameters A N) : Multiset ℂ :=
  ψ.val.val.bind fun b =>
    (↑(exponents b.n) : Multiset ℚ).bind fun e =>
      Finset.univ.val.map fun i : Fin b.m => shifted (μ b.m b.label) i + (e : ℂ)

end LinearParameters

/-- In the matrix realization of the ambient L-group, specify the standard
summand at each place above `v`. A Frobenius power stabilizes that summand. -/
structure StandardCoordinates (Z : HeckeStage F) (K : Type) [Field K] [NumberField K]
    [Algebra F K] (N : ℕ) where
  index : ∀ v, v ∉ Z.U.bad → FinitePlacesAbove K v → Fin N ↪ Fin (Z.U.L v).n
  stable : ∀ v hv (w : FinitePlacesAbove K v)
    (x : FrobeniusLift (Z.U.L v).toMatrixLGroup) (i : Fin (Z.U.L v).n),
    i ∉ Set.range (index v hv w) → ∀ j,
    (x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)) i (index v hv w j) = 0

/-- Spectral data for the ambient general linear group. The finite labels
are checked in the standard coordinates and the archimedean labels on
the center of the enveloping algebra. -/
structure HeckeParameter (Z : HeckeStage F) (K : Type) [Field K] [NumberField K]
    [Algebra F K] (A : CuspidalData.{u}) (N : ℕ) where
  positive : 0 < N
  degree : Module.finrank F K = 1 ∨ Module.finrank F K = 2
  std : StandardCoordinates Z K N
  unramified : FinitePlace K → ∀ m, Set (A.Class m)
  finite : FinitePlace K → LinearParameters.Localizations A
  deligne : ∀ w m (π : A.Class m), π ∈ unramified w m → ∀ d,
    (finite w m π).val (deligneIn .nonarchimedean UnramifiedWeil d) = 1
  bad : LinearParameters A N → Finset (FinitePlace F)
  family : ∀ ψ, Z.U.CAAt Z.D (bad ψ)
  good : ∀ ψ v, v ∉ bad ψ → ∀ w : FinitePlacesAbove K v, ∀ b ∈ ψ.val.val,
    b.label ∈ unramified w.val b.m
  satake : ∀ ψ v (hv : v ∉ bad ψ) (w : FinitePlacesAbove K v)
    (x : FrobeniusLift (Z.U.L v).toMatrixLGroup),
    Quotient.mk _ x = (family ψ).val.value v hv →
    let j := std.index v (fun h => hv ((family ψ).val.good h)) w
    Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
      LinearParameters.polynomial (finite w.val) (Ideal.absNorm w.val.asIdeal) ψ
  cuspidal : ∀ m, A.Class m → EmbeddingIndex K → Fin m → ℂ
  cuspidalCharacter : ∀ m (π : A.Class m),
    ∃ χ, IsHighestWeightCharacter K m (cuspidal m π) χ
  weight : LinearParameters A N → EmbeddingIndex K → Fin N → ℂ
  infinitesimal : ∀ ψ, ∃ χ, IsHighestWeightCharacter K N (weight ψ) χ
  shifts : ∀ ψ j, Finset.univ.val.map (LinearParameters.shifted (weight ψ j)) =
    LinearParameters.coordinates (fun m π => cuspidal m π j) ψ

namespace HeckeParameter
variable {Z : HeckeStage F} (P : HeckeParameter Z K A N)

/-- The compatible class `c(ψ)` on the ambient group. -/
def c (ψ : LinearParameters A N) : Z.U.CA Z.D := classOf (P.family ψ)

/-- The archimedean radius `t(ψ)` in the split-centre convention. -/
def t (ψ : LinearParameters A N) : ℝ := imaginaryInfinitesimalNorm K N (P.weight ψ)

/-- The general linear classification inputs, restricted to the automorphic
families when asserting injectivity before passage to global classes. -/
def Classifies (M : AutomorphicModel Z.D) : Prop :=
  Function.Injective P.c ∧
  (∀ a : Z.U.CA Z.D, a.val ∈ Z.U.CAut M ↔ ∃ ψ, P.c ψ = a) ∧
  ∀ S (a b : Z.U.CAAt Z.D S), a.val ∈ Z.U.CAutAt M S → b.val ∈ Z.U.CAutAt M S →
    classOf a = classOf b → a = b

/-- Evaluate the invariant or stable expansion, with a specified map into
ambient classes, at the radius and class of `ψ`. -/
def form {X : HeckeStage F} (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (C : ℝ → X.U.ClassParts X.D) (ψ : LinearParameters A N) : X.D.space →ₗ[ℂ] ℂ :=
  X.component q (C (P.t ψ)) (P.c ψ)

end HeckeParameter
end Langlands.Stabilization.Global
