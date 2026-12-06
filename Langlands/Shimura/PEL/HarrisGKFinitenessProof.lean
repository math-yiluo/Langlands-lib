import Langlands.Algebra.EnvelopingNoetherian
import Langlands.Algebra.EnvelopingSimpleTypeCover
import Langlands.Shimura.PEL.HarrisGKFinitenessMatrixReduction
import Langlands.Shimura.Unitary.HarrisCompactPolynomialLift
import Langlands.Shimura.Unitary.HarrisWittInducingTypes

/-! # Harish-Chandra finiteness for the Harris real pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean UniversalEnvelopingAlgebra
open NumberField _root_.Algebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

section MatrixPair

variable {I : Type u} [DecidableEq I] [Fintype I] (d : I) (r : ℕ)

local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "K" => harrisKInfinity (r + 2) I d
local notation "M" => Matrix.unitaryGroup (Fin r) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ

private def HasMiddleCompactAction (T : HarrisWittLeviType.{h, u} d r) : Prop :=
  ∃ τ : Representation ℂ M T.Space,
    (∀ (v : T.Space) (ℓ : T.Space →ₗ[ℂ] ℂ), Continuous fun k => ℓ (τ k v)) ∧
    ∀ (γ : ℝ → M) (X : Matrix (Fin r) (Fin r) ℂ), γ 0 = 1 →
      (∀ i j, HasDerivAt (fun t => (γ t : Matrix (Fin r) (Fin r) ℂ) i j) (X i j) 0) →
      ∀ (v : T.Space) (ℓ : T.Space →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (τ (γ t) v)) (ℓ (T.action (harrisMiddleLie d r X) v)) 0

private theorem finite_cover_for_levi_type
    (T : HarrisWittLeviType.{h, u} d r) (ht : HasMiddleCompactAction d r T) :
    ∃ (m : ℕ) (W : Fin m → Type h) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℂ (W i))
      (πW : ∀ i, 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (W i)),
      ∀ (V : Type h) [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ K V) (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V),
        (harrisPair (r + 2) I d).IsGKModule ρ π → IsIrreducibleLieRepresentation π →
        ∀ q : V →ₗ[ℂ] T.Space, Function.Surjective q →
          (∀ X : 𝔩, ∀ v, q (π (X : 𝔤) v) = T.action X (q v)) →
          (∀ Y : N, ∀ v, q (π (Y : 𝔤) v) = 0) →
          ∃ (i : Fin m) (e : V ≃ₗ[ℂ] W i), ∀ X v, e (π X v) = πW i X (e v) := by
  obtain ⟨τ, hτc, hτd⟩ := ht
  have hd : HasUnitaryMatrixDifferential τ (T.action.comp (harrisMiddleLie d r)).toLinearMap :=
    fun γ X _ => hτd γ X
  obtain ⟨C⟩ := exists_harrisPolynomialCoefficient d r T.action T.irreducible τ hτc hd
  let δ := parabolicCoinductionLie (𝔩).incl N T.action
  let := representationModule δ
  let := representationModule C.polynomialLie
  let f := representationIntertwiner C.polynomialLie δ C.polynomialCoinduction
    (toParabolicCoinduction_intertwines (𝔩).incl N T.action C.polynomialLie C.polynomialProject
      C.polynomialProject_levi C.polynomialProject_positive)
  let : FiniteDimensional ℂ 𝔤 :=
    (inferInstance : FiniteDimensional ℂ (ℂ × (I → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ)))
  let : IsNoetherianRing (U 𝔤) := envelopingNoetherian ℂ 𝔤
  let : Module.Finite (U 𝔤) (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℂ ⊗[ℂ] C.Space) :=
    C.polynomial_moduleFinite
  let : Module.Finite (U 𝔤) f.range := Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  obtain ⟨m, B, hB⟩ := SimpleLieEmbedding.exists_finite_cover.{h} (g := 𝔤) (A := f.range)
  refine ⟨m, fun i => (B i).Space, fun i => (B i).addCommGroup, fun i => (B i).module,
    fun i => (B i).lie, ?_⟩
  intro V _ _ ρ π hgk hπ q hqsurj hq hN
  let : Nontrivial T.Space := T.irreducible.1
  have hqne : q ≠ 0 := by
    intro hq0
    obtain ⟨w, hw⟩ := exists_ne (0 : T.Space)
    obtain ⟨v, rfl⟩ := hqsurj w
    exact hw (by rw [hq0, LinearMap.zero_apply])
  have hM := harrisMiddleCompact_intertwines d r hgk q hq τ hτd
  let := representationModule π
  let ψ := toParabolicCoinduction (𝔩).incl N T.action π q hq hN
  let j := representationIntertwiner π δ ψ
    (toParabolicCoinduction_intertwines (𝔩).incl N T.action π q hq hN)
  have hj : Function.Injective j :=
    toParabolicCoinduction_injective (𝔩).incl N T.action π q hq hN hπ hqne
  have hjf (v : V) : j v ∈ f.range :=
    C.range_coinduction_le_polynomialCoinduction ρ q π hgk hq hN hM ⟨v, rfl⟩
  let J : SimpleLieEmbedding.{h} 𝔤 f.range :=
    ⟨V, π, hπ, j.codRestrict f.range hjf,
      fun _ _ he => hj (congrArg Subtype.val he)⟩
  exact hB J

omit [DecidableEq I] in
/-- Fixed infinitesimal character gives a finite Lie cover for the matrix
Harris pair in every supported rank. -/
theorem harrisMatrixLieFiniteCover : HarrisMatrixLieFiniteCover.{u,h} (r + 2) I d := by
  classical
  intro κ
  obtain ⟨S, hS⟩ := exists_harrisWittLeviTypeCover d r κ
  let T := {t : HarrisWittLeviType.{h, u} d r // t ∈ S ∧ HasMiddleCompactAction d r t}
  let : Finite T := Finite.of_injective (fun t : T => (⟨t.1, t.2.1⟩ : ↥S))
    (fun _ _ he => Subtype.ext (congrArg (fun t : ↥S => t.val) he))
  let : Fintype T := Fintype.ofFinite T
  choose m W hWa hWm πW hW using fun t : T => finite_cover_for_levi_type d r t.1 t.2.2
  let L := Σ t : T, Fin (m t)
  let label := (Fintype.equivFin L).symm
  refine ⟨Fintype.card L, fun i => W (label i).1 (label i).2,
    fun i => hWa (label i).1 (label i).2, fun i => hWm (label i).1 (label i).2,
    fun i => πW (label i).1 (label i).2, ?_⟩
  intro V _ _ ρ π hgk hπ _ hκ
  obtain ⟨t, ht, q, hqs, hq, hN⟩ := hS V ρ π hgk hπ hκ
  let t' : T := ⟨t, ht, harrisMiddleQuotient d r hgk q hq hqs,
    continuous_coefficient_harrisMiddleQuotient d r hgk q hq hqs,
    hasDerivAt_coefficient_harrisMiddleQuotient d r hgk q hq hqs⟩
  obtain ⟨j, e, he⟩ := hW t' V ρ π hgk hπ q hqs hq hN
  let j' : L := ⟨t', j⟩
  let i := label.symm j'
  refine ⟨i, ?_⟩
  have hi : label i = j' := label.apply_symm_apply j'
  let MatchesAt (l : L) : Prop :=
    ∃ e : V ≃ₗ[ℂ] W l.1 l.2, ∀ X v, e (π X v) = πW l.1 l.2 X (e v)
  change MatchesAt (label i)
  rw [hi]
  exact ⟨e, he⟩

end MatrixPair

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Harish-Chandra finiteness for the Harris real pair. -/
theorem KottwitzReal.harrisGKFiniteness : HarrisGKFinitenessStatement.{u,v,w,h} D C := by
  classical
  let : Fintype (E →+* ℝ) := Fintype.ofFinite _
  have hn : n - 2 + 2 = n := by have := C.rank_gt_one; omega
  apply KottwitzReal.harrisGKFiniteness_of_matrixLieFiniteCover D C
  let d : E →+* ℝ := C.distinguished
  have hr := congrArg (fun r : ℕ => HarrisMatrixLieFiniteCover.{u,h} r (E →+* ℝ) d) hn
  exact hr.mp (harrisMatrixLieFiniteCover.{u,h} d (n - 2))

end Langlands.Shimura
