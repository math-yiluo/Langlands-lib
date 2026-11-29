import Langlands.Global.AdelicAutomorphicExponentDecompositionStatement
import Langlands.Global.AdelicSquareIntegrableInducedExponentSignsStatement
import Langlands.Global.AdelicStandardRegularExponentLabels

/-! # Regular exponent labels from the inducing sign criterion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  [Fintype (relativeWeylGroup fam.i)]
  [∀ Q : StandardIndex F G fam.i fam.ν, Mono (CommGroupScheme.groupHom (fam.f Q)).hom.hom.left]

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Points" => AdelicGroupPoints F G
local notation "Param[" j "]" => ComplexCharacterParameter F (fam.P j)

/-- Exponent decomposition and the inducing sign criterion supply regular affine
labels for a square-integrable inducing form in a fixed standard family. -/
def SquareIntegrableStandardRegularLabelsReductionStatement : Prop :=
  AutomorphicExponentDecompositionStatement.{0} →
  SquareIntegrableInducedExponentSignsStatement →
  ∀ (K : Subgroup Points) (h₀ : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ Q : Idx, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
      ∀ (I : Idx) (φ : Points → ℂ),
        IsSquareIntegrableInducedForm K h₀.isCompact rho hsmooth
          (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
        ∃ b n : ℕ, ∀ J : Idx, ∃ (R : ℝ) (k : ℕ)
          (L : Fin k → Param[I] →ₗ[ℂ] Param[J]) (c : Fin k → Param[J]),
            k ≤ b ∧ fam.HasRegularConstantTermExponentLabels I J
              (fam.isIwasawaCompact_of_minimal h₀ I) φ n R k L c

set_option maxHeartbeats 2400000 in
theorem squareIntegrableStandardRegularLabelsReduction :
    fam.SquareIntegrableStandardRegularLabelsReductionStatement := by
  classical
  intro hDecomp hSign K h₀ hKmax hKlevi N d rho hsmooth hrho I φ hφ
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Sources := {Q : Idx // Q ≤ I}
  let : Finite Idx := fam.finite_standardIndex
  let : Fintype Sources := Fintype.ofFinite _
  have hdata (Q : Sources) : ∃ (k : ℕ) (s : Finset Param[Q.val]) (f : Param[Q.val] → Points → ℂ),
      fam.constantTerm Q.val φ = ∑ ν ∈ s, f ν ∧
      ∀ ν ∈ s, fam.IsAutomorphicOn hsmooth Kinf rho Q.val (f ν) ∧
        fam.HasPolynomialOrbit Q.val ν k (f ν) ∧ fam.HasInducingExponentRootBound I Q.val ν := by
    have hC := constantTermAutomorphy F G fam Kinf rho hsmooth hrho I Q.val Q.property φ hφ.1
    obtain ⟨s, f, hEq, hf⟩ := hDecomp F G fam K hKmax h₀ hKlevi rho hsmooth hrho Q.val
      (fam.constantTerm Q.val φ) hC
    let t := s.filter fun ν => f ν ≠ 0
    have hEq' : fam.constantTerm Q.val φ = ∑ ν ∈ t, f ν := by
      rw [hEq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ν _
      by_cases h : f ν = 0 <;> simp [h]
    have hterm (ν : t) : ∃ k, fam.HasPolynomialOrbit Q.val ν.val k (f ν.val) :=
      (hf ν.val (Finset.mem_filter.mp ν.property).1).2.1
    choose k hOrb using hterm
    refine ⟨Finset.univ.sup k, t, f, hEq', fun ν hν => ?_⟩
    obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hν
    have hmem : f ν ∈ fam.translateSpan Q.val (fam.constantTerm Q.val φ) := by
      rw [hEq]
      exact fam.mem_translateSpan_of_sum Q.val s f (fun param hparam => (hf param hparam).2.1) ν hs
    have hroot : fam.HasInducingExponentRootBound I Q.val ν :=
      hSign F G fam K h₀ hKmax hKlevi rho hsmooth hrho I φ hφ Q.val Q.property ν (f ν)
        hmem hne (hf ν hs).2.1
    exact ⟨(hf ν hs).1, (hOrb ⟨ν, hν⟩).mono (Finset.le_sup (f := k) (Finset.mem_univ _)), hroot⟩
  choose k s f hEq hComp using hdata
  let n := Finset.univ.sup k
  obtain ⟨b, hb⟩ := fam.standardRegularExponentLabels K h₀ hKmax rho hsmooth hrho I φ n hφ.1
    (fun Q hQI => by
      let q : Sources := ⟨Q, hQI⟩
      have hk : k q ≤ n := Finset.le_sup (f := k) (Finset.mem_univ q)
      refine ⟨s q, f q, hEq q, fun ν hν => ?_⟩
      obtain ⟨ha, hp, hr⟩ := hComp q ν hν
      exact ⟨ha, hp.mono hk, hr⟩)
  exact ⟨b, n, hb⟩

end Langlands.Global.StandardParabolicFamily
