import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatsushimaTrace
import Langlands.Shimura.LevelHeckeScalarExtension
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Hecke and Galois operators on the level cohomology after scalar extension -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open _root_.CategoryTheory CompactOpenLevel LevelHecke ScalarExtensionFixedVectors
open Langlands.Global Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct

section Operators

variable {k M G Γ : Type} [Field k] [Field M] [Algebra k M] [Group G]
  [TopologicalSpace G] [Group Γ]
  (X : Action (SmoothRep k G) Γ) (H : Subgroup G)

/-- The action of the Hecke algebra on fixed vectors, as an algebra homomorphism. -/
abbrev fixedHeckeAction : LevelHeckeAlgebra k H →ₐ[k] Module.End k
    (fixedVectors X.V.representation H) :=
  Algebra.lsmul k k _

/-- The action of a commuting group element on the fixed vectors. -/
abbrev fixedGroupOperator (g : Γ) : Module.End k (fixedVectors X.V.representation H) :=
  (((fixedVectorsActionFunctor k Γ H).obj X).ρ g).asHom.hom

theorem fixedHeckeAction_commute (a : LevelHeckeAlgebra k H) (g : Γ) :
    Commute (fixedHeckeAction X H a) (fixedGroupOperator X H g) := by
  apply LinearMap.ext
  intro v
  exact (fixedVectorsMap_heckeAct (X.ρ g).asHom.hom.hom H H a v).symm

local notation "Xₘ" => (extendScalarsActionFunctor M Γ).obj X
local notation "e" => ScalarExtensionFixedVectors.fixedVectorsBaseChangeEquiv M Γ X H

theorem fixedHeckeAction_baseChange (a : LevelHeckeAlgebra k H) :
    (e).conj ((fixedHeckeAction X H a).baseChange M) =
      fixedHeckeAction Xₘ H (changeCoefficientRing H (algebraMap k M) a) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨t, rfl⟩ := (e).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact fixedVectorsBaseChangeEquiv_hecke (M := M) H X.V.representation X.V.isSmooth a t

theorem fixedGroupOperator_baseChange (g : Γ) :
    (e).conj ((fixedGroupOperator X H g).baseChange M) = fixedGroupOperator Xₘ H g := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨t, rfl⟩ := (e).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact fixedVectorsBaseChange_comm M Γ X H g t

variable [Module.Finite k (fixedVectors X.V.representation H)]

theorem trace_fixedHeckeGroupOperator_baseChange (a : LevelHeckeAlgebra k H) (g : Γ) :
    LinearMap.trace M _ (fixedHeckeAction Xₘ H (changeCoefficientRing H (algebraMap k M) a) *
        fixedGroupOperator Xₘ H g) =
      algebraMap k M (LinearMap.trace k _ (fixedHeckeAction X H a * fixedGroupOperator X H g)) := by
  rw [← fixedHeckeAction_baseChange X H a, ← fixedGroupOperator_baseChange X H g]
  change LinearMap.trace M _ ((e).conjRingEquiv (Module.End.baseChangeHom k M _ (fixedHeckeAction X H a)) *
      (e).conjRingEquiv (Module.End.baseChangeHom k M _ (fixedGroupOperator X H g))) = _
  rw [← map_mul, ← map_mul]
  exact (LinearMap.trace_conj' _ e).trans (LinearMap.trace_baseChange _ M)

theorem charpoly_fixedGroupOperator_baseChange
    [Module.Finite M (fixedVectors (Xₘ).V.representation H)] (g : Γ) :
    (fixedGroupOperator Xₘ H g).charpoly =
      (fixedGroupOperator X H g).charpoly.map (algebraMap k M) := by
  rw [← fixedGroupOperator_baseChange X H g, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]

end Operators

section Combinations

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : CompactOpenLevel G)
  {k R : Type} [Field k] [Field R]

theorem changeCoefficientRing_levelHeckeCombination (f : k →+* R)
    (s : Finset G) (c : G → k) :
    changeCoefficientRing H.subgroup f (levelHeckeCombination H k s c) =
      levelHeckeCombination H R s (f ∘ c) := by
  simp [levelHeckeCombination, map_sum]

variable [Algebra k R]

/-- Expand the trace of a Hecke combination followed by a fixed operator into
single-double-coset traces. -/
theorem trace_levelHeckeCombination (s : Finset G) (c : G → k)
    {V : Type*} [AddCommGroup V] [Module R V]
    [Module (LevelHeckeAlgebra R H.subgroup) V]
    [IsScalarTower R (LevelHeckeAlgebra R H.subgroup) V] (L : Module.End R V) :
    LinearMap.trace R V (Algebra.lsmul R R V (levelHeckeCombination H R s c) * L) =
      ∑ g ∈ s, algebraMap k R (c g) * LinearMap.trace R V
        (Algebra.lsmul R R V (doubleCoset H g : LevelHeckeAlgebra R H.subgroup) * L) := by
  rw [levelHeckeCombination, map_sum, Finset.sum_mul, map_sum]
  simp only [map_smul, smul_mul_assoc, smul_eq_mul]

/-- Reassemble the trace of a Hecke combination from traces with singleton support. -/
theorem trace_levelHeckeCombination_singletons (s : Finset G) (c : G → k)
    {V : Type*} [AddCommGroup V] [Module R V]
    [Module (LevelHeckeAlgebra R H.subgroup) V]
    [IsScalarTower R (LevelHeckeAlgebra R H.subgroup) V] (L : Module.End R V) :
    LinearMap.trace R V (DistribSMul.toLinearMap R V (levelHeckeCombination H R s c) ∘ₗ L) =
      ∑ g ∈ s, algebraMap k R (c g) * LinearMap.trace R V
        (DistribSMul.toLinearMap R V
          (levelHeckeCombination H R {g} (fun _ => (1 : k))) ∘ₗ L) := by
  change LinearMap.trace R V (Algebra.lsmul R R V (levelHeckeCombination H R s c) * L) = _
  rw [trace_levelHeckeCombination H s c L]
  simp only [levelHeckeCombination, Finset.sum_singleton, map_one, one_smul]
  rfl

end Combinations

section LocalOperator

variable {p₀ : ℕ} [Fact p₀.Prime]
  {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
  {H : CompactOpenLevel τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
  {k R : Type} [Field k] [Field R] [CharZero R] [Algebra k R]

/-- In the automorphic quotient direct sum, the trace against a spherical operator is
the coefficient-weighted sum of the corresponding singleton traces. -/
theorem trace_quotientDirectSumHeckeLocalOperator_singletons
    (hsplit : H.subgroup.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (s : Finset τ.FiniteAdelicPoints) (c : τ.FiniteAdelicPoints → k)
    (f : LevelHeckeAlgebra ℚ Lp)
    {Z : Type*} {M : Z → Type*} [∀ z, AddCommGroup (M z)] [∀ z, Module R (M z)]
    {p : ∀ z, Submodule R (M z)}
    (σ : ∀ z, Representation R τ.FiniteAdelicPoints (M z ⧸ p z)) :
    LinearMap.trace R _ (quotientDirectSumHeckeLocalOperator hsplit s c f σ) =
      ∑ g ∈ s, algebraMap k R (c g) * LinearMap.trace R _
        (quotientDirectSumHeckeLocalOperator hsplit {g} (fun _ => (1 : k)) f σ) := by
  let := quotientDirectSumAddCommGroup p
  unfold quotientDirectSumHeckeLocalOperator heckeLocalOperator
  exact trace_levelHeckeCombination_singletons H s c
    (splitLocalHeckeAction (Representation.directSum σ) hsplit f)

end LocalOperator

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
