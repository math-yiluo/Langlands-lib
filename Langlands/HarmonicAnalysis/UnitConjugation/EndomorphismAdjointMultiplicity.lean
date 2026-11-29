import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Langlands.LinearAlgebra.GeneralizedEigenspaceRank
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # The generalized zero space of the commutator on an endomorphism algebra -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Module
open scoped DirectSum

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

private def piEndAlgHom (F : Type u) [Field F] {ι : Type*} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] :
    (∀ i, End F (V i)) →ₐ[F] End F (∀ i, V i) where
  toFun := LinearMap.piMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem piEndAlgHom_injective (F : Type u) [Field F] {ι : Type*} [DecidableEq ι]
    (V : ι → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] :
    Injective (piEndAlgHom F V) := by
  intro f g h
  funext i
  ext1 x
  have hx := congrArg (fun T : End F (∀ j, V j) => T (Pi.single i x) i) h
  change f i (Pi.single i x i) = g i (Pi.single i x i) at hx
  simpa only [Pi.single_eq_same] using hx

private theorem adjointEndomorphism_sub_scalar (F : Type u) [Field F] {A : Type v} [Ring A]
    [Algebra F A] (x : A) (a : F) :
    adjointEndomorphism F (x - a • 1) = adjointEndomorphism F x := by
  ext y
  simp only [adjointEndomorphism_apply, Algebra.smul_def, mul_one, sub_mul, mul_sub,
    Algebra.commutes]
  abel

/-- The diagonal generalized-eigenvalue blocks contribute the sum of their squared
dimensions to the zero multiplicity of the commutator characteristic polynomial. -/
def EndomorphismAdjointMultiplicityStatement : Prop :=
  ∀ (F : Type u) [Field F] [IsAlgClosed F] (V : Type v) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : End F V) (s : Finset F),
    (∀ a, a ∈ s ↔ T.HasEigenvalue a) →
    (∑ a : s, (finrank F (T.maxGenEigenspace (a : F))) ^ 2) ≤
      (adjointEndomorphism F T).charpoly.natTrailingDegree

theorem endomorphismAdjointMultiplicity : EndomorphismAdjointMultiplicityStatement.{u, v} := by
  classical
  intro F _ _ V _ _ _ T s hs
  let U (a : s) := T.maxGenEigenspace (a : F)
  let P := LinearEquiv.ofBijective (DirectSum.coeLinearMap U)
    (Langlands.isInternal_finset_maxGenEigenspace T s hs)
  let e : (∀ a : s, U a) ≃ₗ[F] V :=
    (DirectSum.linearEquivFunOnFintype F s (fun a => ↥(U a))).symm.trans P
  have he (a : s) (x : U a) : e (Pi.single a x) = (x : V) := by
    change P ((DirectSum.linearEquivFunOnFintype F s (fun a => ↥(U a))).symm (Pi.single a x)) = _
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    exact DirectSum.coeLinearMap_lof U a x
  let T' (a : s) : End F (U a) :=
    T.restrict (T.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) a)
  let J := (e.conjAlgEquiv F).toAlgHom.comp (piEndAlgHom F (fun a : s => ↥(U a)))
  have hJ : Injective J := (e.conjAlgEquiv F).injective.comp (piEndAlgHom_injective F _)
  have hT : J T' = T := by
    apply (LinearMap.cancel_right e.surjective).mp
    apply LinearMap.pi_ext
    intro a x
    have hSingle : LinearMap.piMap T' (Pi.single a x) = Pi.single a (T' a x) := by
      funext b
      change T' b ((Pi.single a x : ∀ b : s, U b) b) =
        (Pi.single a (T' a x) : ∀ b : s, U b) b
      by_cases hab : b = a
      · subst b
        simp only [Pi.single_eq_same]
      · simp only [Pi.single_eq_of_ne hab, map_zero]
    change (e.conjAlgEquiv F (LinearMap.piMap T')) (e (Pi.single a x)) = T (e (Pi.single a x))
    rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply, hSingle, he, he]
    rfl
  let A' (a : s) := End F (U a)
  let D : End F (End F V) := adjointEndomorphism F T
  let R : ∀ a : s, End F (A' a) := fun a => adjointEndomorphism F (T' a)
  let C := piEndAlgHom F A' R
  have hC : IsNilpotent C := by
    have hR (a : s) : IsNilpotent (R a) := by
      have hnil : IsNilpotent (T' a - (a : F) • 1) := by
        convert Langlands.isNilpotent_generalizedEigenNilpotent T (a : F) using 1
        ext1 x
        apply Subtype.ext
        rfl
      have h := LieAlgebra.ad_nilpotent_of_nilpotent (R := F) hnil
      rw [← adjointEndomorphism_eq_ad, adjointEndomorphism_sub_scalar] at h
      exact h
    choose n hn using hR
    have hnil : IsNilpotent R := by
      refine ⟨Finset.univ.sup n, ?_⟩
      funext a
      simp only [Pi.pow_apply, Pi.zero_apply]
      exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ a)) (hn a)
    exact hnil.map (piEndAlgHom F A')
  have hInter (x : ∀ a : s, A' a) : D (J x) = J (C x) := by
    change T * J x - J x * T = J (T' * x - x * T')
    rw [map_sub, map_mul, map_mul, hT]
  have hPow (n : ℕ) (x : ∀ a : s, A' a) : (D ^ n) (J x) = J ((C ^ n) x) := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hn, hInter]
  let L := J.toLinearMap.codRestrict (D.maxGenEigenspace 0) (fun x => by
    obtain ⟨n, hn⟩ := hC
    rw [Module.End.mem_maxGenEigenspace]
    use n
    rw [zero_smul, sub_zero]
    change (D ^ n) (J x) = 0
    rw [hPow, hn, LinearMap.zero_apply, map_zero])
  have hL : Injective L := fun _ _ h => hJ (congrArg Subtype.val h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_pi_fintype, LinearMap.finrank_maxGenEigenspace_zero_eq] at hdim
  simpa only [A', U, D, Module.finrank_linearMap, pow_two] using hdim

end Langlands.HarmonicAnalysis.UnitConjugation
