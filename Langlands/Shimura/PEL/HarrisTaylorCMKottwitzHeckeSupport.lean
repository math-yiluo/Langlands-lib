import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction
import Langlands.Shimura.LevelHeckeBasis
import Langlands.Shimura.Unitary.AdelicLocalLevel

/-! # Finite double-coset support for the Harris CM Hecke algebra -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Global Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section Combination

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {k : Type*} [CommRing k] (Kc : CompactOpenLevel G)

/-- Every level Hecke element is a finite linear combination of double cosets of
representatives in the group. -/
theorem exists_levelHeckeCombination (a : LevelHeckeAlgebra k Kc.subgroup) :
    ∃ (s : Finset G) (c : G → k), levelHeckeCombination Kc k s c = a := by
  classical
  let Q := DoubleCoset.Quotient (Kc.subgroup : Set G) Kc.subgroup
  let rep : Q ↪ G := ⟨Quotient.out, fun q q' hq => by
    rw [← DoubleCoset.out_eq' q, ← DoubleCoset.out_eq' q', hq]⟩
  let b := heckeAlgebraBasis k Kc
  let v := b.repr a
  refine ⟨v.support.map rep, fun g => v (DoubleCoset.mk Kc.subgroup Kc.subgroup g), ?_⟩
  rw [levelHeckeCombination, Finset.sum_map]
  calc
    _ = ∑ q ∈ v.support, v q • b q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      change algebraMap k k (v (DoubleCoset.mk Kc.subgroup Kc.subgroup q.out)) •
        (doubleCoset Kc q.out : LevelHeckeAlgebra k Kc.subgroup) = v q • b q
      rw [← heckeAlgebraBasis_mk, DoubleCoset.out_eq', Algebra.algebraMap_self_apply]
    _ = a := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr a

end Combination

variable {A : Type*} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) {k : Type*} [CommRing k]

/-- Each Hecke element of a finite adelic similitude group is a finite sum of double cosets
whose representatives lie locally in the level image outside finitely many rational primes. -/
def FiniteAdelicHeckeSupportStatement : Prop :=
  ∀ (Kc : CompactOpenLevel σ.FiniteAdelicPoints) (a : LevelHeckeAlgebra k Kc.subgroup),
    ∃ (s : Finset σ.FiniteAdelicPoints) (c : σ.FiniteAdelicPoints → k) (S : Finset ℕ),
      levelHeckeCombination Kc k s c = a ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ∀ g ∈ s,
        σ.finiteLocalMap (rationalPrimePlace p) g ∈
          Kc.subgroup.map (σ.finiteLocalMap (rationalPrimePlace p)).toMonoidHom

/-- Apply the cofinite local image assertion to the finite set of double-coset representatives. -/
theorem finiteAdelicHeckeSupport : FiniteAdelicHeckeSupportStatement (k := k) σ := by
  classical
  intro Kc a
  obtain ⟨s, c, ha⟩ := exists_levelHeckeCombination Kc a
  have h : ∀ᶠ v : FinitePlace ℚ in cofinite, ∀ g ∈ s,
      σ.finiteLocalMap v g ∈ Kc.subgroup.map (σ.finiteLocalMap v).toMonoidHom :=
    s.eventually_all.mpr fun g _ => σ.eventually_finiteLocalMap_mem_map Kc.openSubgroup g
  rw [eventually_cofinite] at h
  let residue : FinitePlace ℚ → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v).1
  refine ⟨s, c, h.toFinset.image residue, ha, ?_⟩
  intro p hp hS
  have hv : rationalPrimePlace p ∉ h.toFinset := by
    intro hv
    apply hS
    refine Finset.mem_image.mpr ⟨rationalPrimePlace p, hv, ?_⟩
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp.out⟩)
  simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
