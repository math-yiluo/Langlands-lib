import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Algebra.RankOneMatrixCasimir
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.HarrisWittBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite generation over the positive Lie algebra of the Harris pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔨" => harrisKAlgebra (r + 2) I d
local notation "U" => UniversalEnvelopingAlgebra ℂ

theorem harrisWitt_indices_ne (r : ℕ) : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

private abbrev harrisWittEquiv (r : ℕ) := wittConjugation (harrisWitt_indices_ne r)

/-- Place a complex matrix at the distinguished place after conjugating to signature
coordinates. The similitude coordinate and other places are zero. -/
def harrisWittLie : Mat →ₗ⁅ℂ⁆ 𝔤 where
  toFun X := HarrisLieAlgebra.mk 0 (Pi.single d (harrisWittEquiv r X))
  map_add' X Y := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 + 0
      simp
    · change Pi.single (M := fun _ : I => Mat) d (harrisWittEquiv r (X + Y)) =
        Pi.single d (harrisWittEquiv r X) + Pi.single d (harrisWittEquiv r Y)
      rw [map_add, Pi.single_add]
  map_smul' c X := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = c • 0
      simp
    · change Pi.single (M := fun _ : I => Mat) d (harrisWittEquiv r (c • X)) =
        c • Pi.single d (harrisWittEquiv r X)
      rw [map_smul, Pi.single_smul']
  map_lie' {X Y} := by
    apply HarrisLieAlgebra.ext
    · change (0 : ℂ) = 0 * 0 - 0 * 0
      simp
    · funext i
      simp only [HarrisLieAlgebra.matrices_lie, HarrisLieAlgebra.matrices_mk,
        Pi.mul_apply, Pi.sub_apply]
      by_cases hi : i = d
      · subst i
        simp [Ring.lie_def, map_sub, map_mul]
      · simp [Pi.single_eq_of_ne hi]

@[simp] theorem harrisWittLie_matrices (X : Mat) :
    (harrisWittLie d r X).matrices = Pi.single d (harrisWittEquiv r X) := rfl

theorem harrisWittLie_injective : Function.Injective (harrisWittLie d r) := by
  intro X Y h
  apply (harrisWittEquiv r).injective
  simpa using congrArg (fun Z : 𝔤 => Z.matrices d) h

theorem harrisWittLie_mem_kAlgebra (X : Mat) :
    harrisWittLie d r X ∈ 𝔨 ↔ X ∈ compact a b := by
  rw [mem_compact_iff_commute_wittConjugation (harrisWitt_indices_ne r),
    signatureAt_last_eq_harrisSignature]
  change Commute ((harrisWittLie d r X).matrices d) (signatureMatrix (r + 2) (r + 1)) ↔ _
  simp

/-- The positive Lie algebra in the Harris matrix model. -/
def harrisWittPositive : LieSubalgebra ℂ 𝔤 := (positive a b).map (harrisWittLie d r)

private abbrev harrisWittSplit : 𝔤 := harrisWittLie d r (splitElement a b)

private theorem harrisWitt_decomposition (X : 𝔤) :
    ∃ (Y : harrisWittPositive d r) (c : ℂ) (Z : 𝔨),
      X = (Y : 𝔤) + c • harrisWittSplit d r + (Z : 𝔤) := by
  let W := (harrisWittEquiv r).symm (X.matrices d)
  let f := harrisWittLie d r
  obtain ⟨P, c, Q, hW⟩ :=
    exists_positive_smul_splitElement_add_compact (harrisWitt_indices_ne r) W
  have hP : f P ∈ harrisWittPositive d r := ⟨P, P.2, rfl⟩
  have hQ : f Q ∈ 𝔨 := (harrisWittLie_mem_kAlgebra d r Q).mpr Q.2
  have hK : X - f W ∈ 𝔨 := by
    change Commute ((X - f W).matrices d) (signatureMatrix (r + 2) ((r + 2) - 1))
    have he : (X - f W).matrices d = 0 := by simp [f, W]
    rw [he]
    exact Commute.zero_left _
  refine ⟨⟨f P, hP⟩, c, ⟨f Q + (X - f W), (harrisKAlgebra (r + 2) I d).add_mem hQ hK⟩, ?_⟩
  change X = f P + c • f (splitElement a b) + (f Q + (X - f W))
  conv_rhs => rw [hW, map_add, map_add, map_smul]
  abel

private theorem harrisWitt_lie_mem_positive (X : harrisWittPositive d r) :
    ⁅harrisWittSplit d r, (X : 𝔤)⁆ ∈ harrisWittPositive d r := by
  obtain ⟨Y, hY, heq⟩ := X.2
  rw [← heq]
  change ⁅harrisWittLie d r (splitElement a b), harrisWittLie d r Y⁆ ∈ harrisWittPositive d r
  rw [← LieHom.map_lie]
  exact ⟨_, lie_splitElement_mem_positive ⟨Y, hY⟩, rfl⟩

abbrev harrisWittEnveloping : U Mat →ₐ[ℂ] U 𝔤 :=
  Langlands.Algebra.LieEnvelopingEquiv.map (harrisWittLie d r)

private theorem lie_harrisWittLie_of_matrices_eq_zero {X : 𝔤} (hX : X.matrices d = 0)
    (Y : Mat) : ⁅X, harrisWittLie d r Y⁆ = 0 := by
  apply HarrisLieAlgebra.ext
  · change X.factor * 0 - 0 * X.factor = 0
    simp
  · funext i
    rw [HarrisLieAlgebra.matrices_lie, harrisWittLie_matrices, Pi.sub_apply,
      Pi.mul_apply, Pi.mul_apply]
    change _ = (0 : Mat)
    by_cases hi : i = d
    · subst i
      simp [hX]
    · simp [Pi.single_eq_of_ne hi]

/-- The distinguished trace Casimir is central in the full Harris enveloping algebra. -/
def harrisWittCasimir : Subalgebra.center ℂ (U 𝔤) :=
  ⟨harrisWittEnveloping d r (traceSquare (r + 2)), by
    rw [Subalgebra.mem_center_iff]
    intro u
    let f := harrisWittLie d r
    let A := harrisWittEnveloping d r
    let C := traceSquare (r + 2)
    change Commute u (A C)
    induction u using envInduction with
    | algebraMap c => exact Algebra.commutes c _
    | ι X =>
      let Y := (harrisWittEquiv r).symm (X.matrices d)
      let Z := X - f Y
      have hZ : Z.matrices d = 0 := by simp [Z, f, Y]
      have hc (v : U Mat) : Commute (ι ℂ Z) (A v) := by
        induction v using envInduction with
        | algebraMap c => rw [AlgHom.commutes]; exact (Algebra.commutes c _).symm
        | ι W =>
          change Commute (ι ℂ Z) (harrisWittEnveloping d r (ι ℂ W))
          rw [Langlands.Algebra.LieEnvelopingEquiv.map_generator, commute_iff_eq,
            ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie,
            lie_harrisWittLie_of_matrices_eq_zero d r hZ, map_zero]
        | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
        | add u v hu hv => rw [map_add]; exact hu.add_right hv
      have hC : Commute (ι ℂ Y) C := (Subalgebra.mem_center_iff.mp
        (traceSquare_mem_center (r + 2))) _
      have hfC : Commute (ι ℂ (f Y)) (A C) := by
        change Commute (ι ℂ (harrisWittLie d r Y)) (A C)
        rw [← Langlands.Algebra.LieEnvelopingEquiv.map_generator (harrisWittLie d r)]
        exact hC.map A
      have hX : X = Z + f Y := (sub_add_cancel X (f Y)).symm
      conv_lhs => rw [hX, map_add]
      exact (hc C).add_left hfC
    | mul u v hu hv => exact hu.mul_left hv
    | add u v hu hv => exact hu.add_left hv⟩

private theorem harrisWittCasimir_relation :
    (harrisWittCasimir d r : U 𝔤) - (1 / 2 : ℂ) •
        (ι ℂ (harrisWittSplit d r) * ι ℂ (harrisWittSplit d r)) ∈
      rankOneQuadraticRemainder (harrisWittPositive d r) 𝔨 := by
  let A := harrisWittEnveloping d r
  let R := rankOneQuadraticRemainder (harrisWittPositive d r) 𝔨
  have hA (Y : Mat) : A (ι ℂ Y) = ι ℂ (harrisWittLie d r Y) :=
    Langlands.Algebra.LieEnvelopingEquiv.map_generator (harrisWittLie d r) Y
  have hmap : rankOneQuadraticRemainder (positive a b) (compact a b) ≤ R.comap A.toLinearMap := by
    rw [rankOneQuadraticRemainder, Submodule.span_le]
    rintro _ ((⟨X, rfl⟩ | ⟨⟨X, Y⟩, rfl⟩) | ⟨⟨X, Y⟩, rfl⟩)
    · change A (ι ℂ X) ∈ R
      rw [hA]
      exact generator_mem_rankOneQuadraticRemainder (harrisWittPositive d r) 𝔨
        (harrisWittLie d r X)
    · change A (ι ℂ (X : Mat) * ι ℂ Y) ∈ R
      rw [map_mul, hA, hA]
      exact positive_mul_mem_rankOneQuadraticRemainder (harrisWittPositive d r) 𝔨
        ⟨harrisWittLie d r X, ⟨X, X.2, rfl⟩⟩ (harrisWittLie d r Y)
    · change A (ι ℂ X * ι ℂ (Y : Mat)) ∈ R
      rw [map_mul, hA, hA]
      exact mul_compact_mem_rankOneQuadraticRemainder (harrisWittPositive d r) 𝔨
        (harrisWittLie d r X)
        ⟨harrisWittLie d r Y, (harrisWittLie_mem_kAlgebra d r Y).mpr Y.2⟩
  have hh := hmap (traceSquare_sub_splitSquare_mem (harrisWitt_indices_ne r))
  change harrisWittEnveloping d r _ ∈ R at hh
  change harrisWittEnveloping d r (traceSquare (r + 2)) - (1 / 2 : ℂ) • _ ∈ R
  simpa only [map_sub, map_smul, map_mul, harrisWittEnveloping,
    Langlands.Algebra.LieEnvelopingEquiv.map_generator] using hh

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
  {ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V}
  {π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V}

private theorem kAlgebra_mem_subrepresentation (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (S : Subrepresentation ρ) (X : 𝔨) (v : V) (hv : v ∈ S) : π X v ∈ S := by
  let T := S.toSubmodule.comap ((LinearMap.applyₗ (R := ℂ) v).comp π.toLinearMap)
  have hk : (harrisPair (r + 2) I d).kAlgebra.toSubmodule ≤ T := by
    rw [← (harrisPair_isCompatible (n := r + 2) (I := I) (d := d)).span_tangent, Submodule.span_le]
    rintro Y ⟨γ, hγ⟩
    change π Y v ∈ S.toSubmodule
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ℓ hℓ
    have hd := hgk.2.2.1 γ Y hγ v ℓ
    have hzero : (fun t => ℓ (ρ (γ t) v)) = fun _ => 0 :=
      funext fun t => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _
        (S.apply_mem_toSubmodule (γ t) hv)
    rw [hzero] at hd
    exact hd.unique (hasDerivAt_const 0 0)
  exact hk X.2

/-- A module of the Harris matrix pair with irreducible Lie action and scalar distinguished
Casimir action is finite over the positive enveloping algebra. -/
theorem harrisWitt_moduleFinite (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hirr : IsIrreducibleLieRepresentation π) (c : ℂ)
    (hC : lift ℂ π (harrisWittCasimir d r) = c • 1) :
    letI := representationModule (π.comp (harrisWittPositive d r).incl)
    Module.Finite (U (harrisWittPositive d r)) V := by
  let _ := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S := FiniteVectors.orbitSubrepresentation ρ v
  let F := S.toSubmodule
  let _ : FiniteDimensional ℂ F := hgk.1 v
  have hvF : v ∈ F := FiniteVectors.self_mem_orbitSpan ρ v
  refine moduleFinite_of_rankOne_decomposition _ _ π _ F
    (fun X y hy => kAlgebra_mem_subrepresentation d r hgk S X y hy) ?_
    (harrisWitt_decomposition d r) (harrisWitt_lie_mem_positive d r)
    (harrisWittCasimir d r) (1 / 2) c (by norm_num) (harrisWittCasimir_relation d r) hC
  intro T hFT hT
  rcases hirr.2 T hT with hb | ht
  · exact (hv ((Submodule.mem_bot ℂ).mp (hb ▸ hFT hvF))).elim
  · exact ht

end Langlands.Shimura
