import Langlands.Representation.RealReductive.LanglandsClassification.ZeroLeviCoinvariantModule
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.Archimedean.GKModulePi
import Mathlib.Data.List.Induction

/-! # Finite generation of scalar parabolic coinvariants over the zero Levi -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean
open Langlands.Algebra.LieCentralRadical (baseChangeHom baseChangeHom_tmul)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.GKModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R) (P : ParabolicPair R)

private theorem eq_top_of_orbitSpan_le_of_compactComplement_stable
    (hX : X.IsIrreducible) {a : X.Space} (ha : a ≠ 0) (M : Submodule ℂ X.Space)
    (hE : FiniteVectors.orbitSpan X.compactAction a ≤ M)
    (hM : ∀ Z : R.lieAlgebra, (Z : 𝔸) ∈ P.compactComplement → ∀ ⦃x⦄, x ∈ M →
      X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x ∈ M) : M = ⊤ := by
  let A (Z : R.lieAlgebra) := X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z)
  let K := {Z : R.lieAlgebra // (Z : 𝔸) ∈ R.compactLieAlgebra}
  let word (s : List K) : Module.End ℂ X.Space := (s.map fun Z => A Z.val).prod
  let S := ⨅ s : List K, M.comap (word s)
  have hS (x : X.Space) : x ∈ S ↔ ∀ s, word s x ∈ M := by
    rw [Submodule.mem_iInf]
    rfl
  have hAppend (s : List K) (k : K) (x : X.Space) :
      word (s ++ [k]) x = word s (A k.val x) := by
    simp [word, Module.End.mul_apply]
  have hCompact (k : K) {x : X.Space} (hx : x ∈ S) : A k.val x ∈ S := by
    refine (hS _).mpr fun s => ?_
    rw [← hAppend]
    exact (hS _).mp hx (s ++ [k])
  have hCompactComplement (Z : R.lieAlgebra) {x : X.Space} (hx : x ∈ S) : A Z x ∈ M := by
    obtain ⟨B, hB, k, hk, hEq⟩ := Submodule.mem_sup.mp (P.coe_mem_compactComplement_sup Z)
    let b : R.lieAlgebra := ⟨B, P.compactComplement_le_lieAlgebra hB⟩
    let k₀ : K := ⟨⟨k, R.compactLieAlgebra_le_lieAlgebra hk⟩, hk⟩
    have hZ : b + k₀.val = Z := Subtype.ext hEq
    have hxM : x ∈ M := (hS _).mp hx []
    have hkM : A k₀.val x ∈ M := (hS _).mp (hCompact k₀ hx) []
    rw [← hZ]
    change X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (b + k₀.val)) x ∈ M
    rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    exact M.add_mem (hM b hB hxM) hkM
  have hComm (k Z : R.lieAlgebra) (x : X.Space) :
      A k (A Z x) = A ⁅k, Z⁆ x + A Z (A k x) := by
    have hBracket : ⁅(1 : ℂ) ⊗ₜ[ℝ] k, (1 : ℂ) ⊗ₜ[ℝ] Z⁆ =
        (1 : ℂ) ⊗ₜ[ℝ] ⁅k, Z⁆ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    have h := X.lieAction.map_lie ((1 : ℂ) ⊗ₜ[ℝ] k) ((1 : ℂ) ⊗ₜ[ℝ] Z)
    rw [hBracket, Ring.lie_def] at h
    change A ⁅k, Z⁆ = A k * A Z - A Z * A k at h
    rw [h, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_add_cancel]
  have hWord (s : List K) : ∀ x ∈ S, ∀ Z, word s (A Z x) ∈ M := by
    refine List.reverseRecOn s ?_ ?_
    · exact fun x hx Z => hCompactComplement Z hx
    · intro s k ih x hx Z
      rw [hAppend, hComm, map_add]
      exact M.add_mem (ih x hx ⁅k.val, Z⁆) (ih _ (hCompact k hx) Z)
  have hSLie (Z : R.complexLieAlgebra) {x : X.Space} (hx : x ∈ S) :
      X.lieAction Z x ∈ S := by
    induction Z using TensorProduct.inductionOn with
    | tmul c Z =>
      have h : c ⊗ₜ[ℝ] Z = c • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, LinearMap.smul_apply]
      exact S.smul_mem c ((hS _).mpr fun s => hWord s x hx Z)
    | add Z W hz hw =>
      rw [map_add, LinearMap.add_apply]
      exact S.add_mem hz hw
  let E := FiniteVectors.orbitSpan X.compactAction a
  have hEK (k : R.maximalCompact) {x : X.Space} (hx : x ∈ E) :
      X.compactAction k x ∈ E :=
    (FiniteVectors.orbitSubrepresentation X.compactAction a).apply_mem_toSubmodule k hx
  have hELie (k : K) {x : X.Space} (hx : x ∈ E) : A k.val x ∈ E := by
    have hk : k.val ∈ R.realKAlgebra :=
      (R.mem_realKAlgebra).mpr (R.dagger_eq_neg_of_mem_compactLieAlgebra k.prop)
    have htan := R.isPairTangent_maximalCompactOneParameter hk
    have hkC := R.harishChandraPair_isCompatible.tangent_mem_kAlgebra _ _ htan
    have hLe : FiniteVectors.orbitSpan X.compactAction x ≤ E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact hEK g hx
    exact hLe (X.compatible.lie_mem_orbitSpan R.harishChandraPair_isCompatible hkC x)
  have hES : E ≤ S := by
    intro x hx
    refine (hS _).mpr fun s => hE ?_
    induction s with
    | nil => exact hx
    | cons k s ih =>
      change A k.val (word s x) ∈ E
      exact hELie k ih
  let T := ⨅ k : R.maximalCompact, S.comap (X.compactAction k)
  have hT (x : X.Space) : x ∈ T ↔ ∀ k, X.compactAction k x ∈ S := by
    rw [Submodule.mem_iInf]
    rfl
  have haT : a ∈ T :=
    (hT a).mpr fun k => hES (FiniteVectors.action_mem_orbitSpan X.compactAction k a)
  rcases hX.2 T (fun k x hx => (hT _).mpr fun k' => by
      rw [← Module.End.mul_apply, ← map_mul]
      exact (hT _).mp hx (k' * k))
    (fun Z x hx => (hT _).mpr fun k => by
      rw [X.compatible.2.2.2]
      exact hSLie _ ((hT _).mp hx k)) with h | h
  · exact (ha ((Submodule.mem_bot ℂ).mp (h ▸ haT))).elim
  · refine Submodule.eq_top_iff'.mpr fun x => ?_
    have hx : x ∈ T := h ▸ Submodule.mem_top
    have hxS : x ∈ S := by simpa using (hT _).mp hx 1
    exact (hS _).mp hxS []

/-- Scalar split-character coinvariants of an irreducible Harish-Chandra module are
finitely generated over the universal enveloping algebra of the complex zero Levi. -/
def SplitCharacterCoinvariantFiniteGenerationStatement : Prop :=
  X.IsIrreducible → ∀ ν : P.ComplexDual,
    (X.splitCharacterCoinvariantModule P ν).IsFinitelyGenerated

set_option maxHeartbeats 600000 in
theorem splitCharacterCoinvariantFiniteGeneration :
    X.SplitCharacterCoinvariantFiniteGenerationStatement P := by
  classical
  intro hX ν
  have : Nontrivial X.Space := hX.1
  obtain ⟨a, ha⟩ := exists_ne (0 : X.Space)
  let E := FiniteVectors.orbitSpan X.compactAction a
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional E).mpr (X.compatible.1 a)
  let Y := X.splitCharacterCoinvariantModule P ν
  let U := UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra
  let ρ := UniversalEnvelopingAlgebra.lift ℂ Y.lieAction
  let _ : Module U Y.Space := Module.compHom Y.Space ρ.toRingHom
  have hScalar (c : ℂ) (y : Y.Space) : (algebraMap ℂ U c) • y = c • y := by
    change ρ (algebraMap ℂ U c) y = c • y
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  let _ : IsScalarTower ℂ U Y.Space := ⟨fun c u y => by
    rw [Algebra.smul_def, mul_smul, hScalar]⟩
  let q := (X.nilradicalPower P 1).mkQ
  let p := (X.splitCharacterRelations P ν).mkQ
  let f : X.Space →ₗ[ℂ] Y.Space := p.comp q
  let N := Submodule.span U ((s.image f : Finset Y.Space) : Set Y.Space)
  let M := (N.restrictScalars ℂ).comap f
  have hE : E ≤ M := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (Finset.mem_image_of_mem f hx)
  have hL (Z : P.zeroLevi.lieAlgebra) (x : X.Space) :
      (X.zeroLeviCoinvariantModule P).lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) (q x) =
        q (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ]
          P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra Z) x) := by
    change X.nilradicalQuotientLevi P (baseChangeHom (K := ℂ)
      (P.zeroLeviToLevi Langlands.RealReductive.zeroLeviLieAlgebra) ((1 : ℂ) ⊗ₜ[ℝ] Z))
      (Submodule.Quotient.mk x) = _
    rw [baseChangeHom_tmul, nilradicalQuotientLevi_mk]
    rfl
  have hM : ∀ Z : R.lieAlgebra, (Z : 𝔸) ∈ P.compactComplement → ∀ ⦃x⦄, x ∈ M →
      X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x ∈ M := by
    intro Z hZ x hx
    obtain ⟨B, hB, L, hLevi, hEq⟩ := Submodule.mem_sup.mp hZ
    let b : R.lieAlgebra := ⟨B, hB.1⟩
    let l : P.leviLieSubalgebra := ⟨L, hLevi.1⟩
    let H := P.leviSplitProjection l
    let Z₀ := P.leviZeroProjection Langlands.RealReductive.zeroLeviLieAlgebra l
    have hSum : b + P.leviInclusion l = Z := Subtype.ext hEq
    have hL₀ : P.leviInclusion l =
        P.splitLieMap H + P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra Z₀ :=
      P.leviInclusion_eq_split_add_zero Langlands.RealReductive.zeroLeviLieAlgebra l
    have hb : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] b) x ∈ M := by
      have hNil := X.lieAction_mem_nilradicalPower_one P
        (P.one_tmul_mem_complexNilradical (Y := b) (P.contractLie_le_nilradical hB)) x
      change p (q _) ∈ N
      rw [show q _ = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hNil, map_zero]
      exact N.zero_mem
    have hH : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) x ∈ M := by
      change p (X.nilradicalQuotientSplit P H (q x)) ∈ N
      rw [X.splitCharacterQuotient_scalar P ν]
      exact (N.restrictScalars ℂ).smul_mem _ hx
    have hZ₀ : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ]
        P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra Z₀) x ∈ M := by
      change p (q _) ∈ N
      have hInter : p ((X.zeroLeviCoinvariantModule P).lieAction
          ((1 : ℂ) ⊗ₜ[ℝ] Z₀) (q x)) = Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z₀) (p (q x)) :=
        (X.isIntertwiner_splitCharacterCoinvariantModule_mkQ P ν).2 _ _
      rw [← hL Z₀ x, hInter]
      have hι (y : Y.Space) :
          (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Z₀) : U) • y =
            Y.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z₀) y := by
        change ρ (UniversalEnvelopingAlgebra.ι ℂ _) y = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      have hMem := N.smul_mem (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Z₀))
        (show f x ∈ N from hx)
      exact hι (f x) ▸ hMem
    rw [← hSum, hL₀]
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    exact M.add_mem hb (M.add_mem hH hZ₀)
  have hTop := X.eq_top_of_orbitSpan_le_of_compactComplement_stable P hX ha M hE hM
  change Module.Finite U Y.Space
  refine ⟨⟨s.image f, Submodule.eq_top_iff'.mpr fun y => ?_⟩⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (X.splitCharacterRelations P ν) y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (X.nilradicalPower P 1) z
  exact (hTop ▸ Submodule.mem_top : x ∈ M)

end Langlands.RealReductive.GKModule
