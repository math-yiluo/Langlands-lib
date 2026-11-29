import Langlands.BaseChange.EllipticSupport
import Langlands.HarmonicAnalysis.Basic
import Langlands.JacquetLanglands.DivisionMatching
import Langlands.JacquetLanglands.Relation
import Langlands.Representation.Character.Basic
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.MatrixCoefficient.ModuloCenter
import Langlands.Representation.Whittaker.GeneralLinear
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The two-place trace identity from the global comparison

`DivisionTwoPlaceTraceIdentityStatement` is the identity of Deligne–Kazhdan–Vignéras
(§B.1.a–e) between distribution characters at two places where a global division algebra
of degree `r + 1 > 1` ramifies. It is stated for an irreducible admissible representation `B`
of `Dˣ` whose scalar character has finite order and for fields and representation carriers
in `Type`.

The split side is a sum `∑ j, tr π₁ⱼ(f₁) tr π₂ⱼ(f₂)` over a finite index type with at most
one element, of products of generic irreducible representations with unitary central
characters; globally it is the contribution of the at most one cuspidal automorphic
representation of `GL_(r+1)` with the prescribed component outside the two places. The
division side is a finite sum `∑ i, tr τᵢ(f₁') · mᵢ tr σᵢ(f₂')` with positive multiplicities,
and it contains the term `B ⊗ 1`. The identity holds for all pairs of matching tests with
regular supports at both places, for one choice of Haar measures on the four local groups.
-/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (IsEllipticSupported)
open Classification HarmonicAnalysis MeasureTheory

/-- The two-place trace identity (Deligne–Kazhdan–Vignéras, §B.1.a–e, characteristic zero).
Let `F` be a nonarchimedean local field of characteristic zero, `D` a central division algebra
over `F` of dimension `(r + 1) ^ 2` with `0 < r`, carrying its module topology, and `B` an
irreducible admissible smooth representation of `Dˣ` on which `Fˣ` acts by a character of
finite order. Everything is in `Type`.

Then there are a second nonarchimedean local field `F₂` of characteristic zero with a central
division algebra `D₂` of dimension `(r + 1) ^ 2` and:

* a finite type `J` with at most one element and, for each `j ∈ J`, smooth representations
  `π₁ j` of `GL_(r+1)(F)` and `π₂ j` of `GL_(r+1)(F₂)`, generic for fixed unitary additive
  characters `ψ₁` and `ψ₂` (this includes irreducibility and admissibility), each with a
  unitary central character;
* a finite family of pairs `(τ i, σ i)` of irreducible admissible representations of `Dˣ`
  and `D₂ˣ`, with multiplicities `m i ≥ 1`, and an index `i₀` with `τ i₀` equivalent to `B`
  and `σ i₀` equivalent to the trivial representation of `D₂ˣ` on `ℂ`;
* Haar measures `μ₁, μ₁', μ₂, μ₂'` on `GL_(r+1)(F)`, `Dˣ`, `GL_(r+1)(F₂)` and `D₂ˣ`;

such that for all locally constant compactly supported `f₁, f₁', f₂, f₂'` with `f₁` and `f₂`
supported on the regular elliptic set, `f₁'` and `f₂'` supported on the regular set, and
`(f₁, f₁')` and `(f₂, f₂')` matching for these measures, the distribution characters satisfy
`∑ j, tr π₁ⱼ(f₁) tr π₂ⱼ(f₂) = ∑ i, tr τᵢ(f₁') · (mᵢ tr σᵢ(f₂'))`. -/
def DivisionTwoPlaceTraceIdentityStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F]
    (D : Type) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    [TopologicalSpace D] [IsModuleTopology F D] (r : ℕ), 0 < r →
    Module.finrank F D = (r + 1) ^ 2 →
    ∀ B : SmoothRep.{0, 0, 0} ℂ Dˣ, B.representation.IsIrreducible →
      IsAdmissible B.representation →
      (∃ ω : Fˣ →* ℂˣ,
        HasScalarCharacter B.representation (Units.map (algebraMap F D : F →* D)) ω ∧
          ∃ k : ℕ, 0 < k ∧ ω ^ k = 1) →
      ∃ (F₂ : Type) (_ : Field F₂) (_ : ValuativeRel F₂) (_ : TopologicalSpace F₂)
        (_ : IsNonarchimedeanLocalField F₂) (_ : CharZero F₂)
        (D₂ : Type) (_ : DivisionRing D₂) (_ : Algebra F₂ D₂) (_ : FiniteDimensional F₂ D₂)
        (_ : Algebra.IsCentral F₂ D₂) (_ : TopologicalSpace D₂) (_ : IsModuleTopology F₂ D₂),
        Module.finrank F₂ D₂ = (r + 1) ^ 2 ∧
        letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
        haveI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
        letI : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
        haveI : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
        letI : MeasurableSpace Dˣ := borel _
        haveI : BorelSpace Dˣ := ⟨rfl⟩
        letI : MeasurableSpace D₂ˣ := borel _
        haveI : BorelSpace D₂ˣ := ⟨rfl⟩
        haveI := JacquetLanglands.isTopologicalRing F D
        haveI := JacquetLanglands.isTopologicalRing F₂ D₂
        haveI := generalLinear_t2Space F (r + 1)
        haveI := generalLinear_locallyCompactSpace F (r + 1)
        haveI := generalLinear_totallyDisconnectedSpace F (r + 1)
        haveI := units_isTopologicalGroup F D
        haveI := units_t2Space F D
        haveI := units_locallyCompactSpace F D
        haveI := units_totallyDisconnectedSpace F D
        haveI := generalLinear_t2Space F₂ (r + 1)
        haveI := generalLinear_locallyCompactSpace F₂ (r + 1)
        haveI := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
        haveI := units_isTopologicalGroup F₂ D₂
        haveI := units_t2Space F₂ D₂
        haveI := units_locallyCompactSpace F₂ D₂
        haveI := units_totallyDisconnectedSpace F₂ D₂
        ∃ (J : Type) (_ : Fintype J) (_ : Subsingleton J)
          (π₁ : J → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F))
          (π₂ : J → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F₂))
          (ψ₁ : UnitaryAdditiveCharacter F) (ψ₂ : UnitaryAdditiveCharacter F₂)
          (hπ₁ : ∀ j, Whittaker.IsGeneric ψ₁ r (π₁ j).representation)
          (hπ₂ : ∀ j, Whittaker.IsGeneric ψ₂ r (π₂ j).representation)
          (I : Type) (_ : Fintype I)
          (τ : I → SmoothRep.{0, 0, 0} ℂ Dˣ) (σ : I → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
          (hτ : ∀ i, IsAdmissible (τ i).representation)
          (hσ : ∀ i, IsAdmissible (σ i).representation)
          (m : I → ℕ) (i₀ : I)
          (μ₁ : Measure (GeneralLinear (r + 1) F)) (_ : μ₁.IsHaarMeasure)
          (μ₁' : Measure Dˣ) (_ : μ₁'.IsHaarMeasure)
          (μ₂ : Measure (GeneralLinear (r + 1) F₂)) (_ : μ₂.IsHaarMeasure)
          (μ₂' : Measure D₂ˣ) (_ : μ₂'.IsHaarMeasure),
          (∀ j, Nonempty (UnitaryCentralCharacter (π₁ j).representation)) ∧
          (∀ j, Nonempty (UnitaryCentralCharacter (π₂ j).representation)) ∧
          (∀ i, (τ i).representation.IsIrreducible) ∧
          (∀ i, (σ i).representation.IsIrreducible) ∧
          (∀ i, 0 < m i) ∧
          Nonempty ((τ i₀).representation.Equiv B.representation) ∧
          Nonempty ((σ i₀).representation.Equiv (Representation.trivial ℂ D₂ˣ ℂ)) ∧
          ∀ (f₁ : SchwartzBruhat (GeneralLinear (r + 1) F)) (f₁' : SchwartzBruhat Dˣ)
            (f₂ : SchwartzBruhat (GeneralLinear (r + 1) F₂)) (f₂' : SchwartzBruhat D₂ˣ),
            IsEllipticSupported (f₁ : GeneralLinear (r + 1) F → ℂ) →
            IsDivisionRegularSupported F D (f₁' : Dˣ → ℂ) →
            AreMatching μ₁ μ₁' (f₁ : GeneralLinear (r + 1) F → ℂ) (f₁' : Dˣ → ℂ) →
            IsEllipticSupported (f₂ : GeneralLinear (r + 1) F₂ → ℂ) →
            IsDivisionRegularSupported F₂ D₂ (f₂' : D₂ˣ → ℂ) →
            AreMatching μ₂ μ₂' (f₂ : GeneralLinear (r + 1) F₂ → ℂ) (f₂' : D₂ˣ → ℂ) →
            ∑ j, Character.distribution μ₁ (π₁ j).representation (hπ₁ j).2.1 f₁ *
                Character.distribution μ₂ (π₂ j).representation (hπ₂ j).2.1 f₂ =
              ∑ i, Character.distribution μ₁' (τ i).representation (hτ i) f₁' *
                ((m i : ℂ) * Character.distribution μ₂' (σ i).representation (hσ i) f₂')

end Langlands.JacquetLanglands
