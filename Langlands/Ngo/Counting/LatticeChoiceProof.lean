import Langlands.Ngo.Counting.LatticeChoice
import Langlands.GroupTheory.CoinvariantExtension
import Langlands.GroupTheory.ComponentLatticeProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.Ngo.Counting.DiscreteLatticeProof
import Langlands.Ngo.Counting.LatticeGroupExistenceProof
import Langlands.Ngo.Counting.LatticeRefinementProof

/-! # Realizing the kernel refinement of a component lattice -/

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory
open scoped CategoryTheory.MonObj

universe u v

private theorem twistPullback {P D : Type*} [CommGroup P] [CommGroup D]
    {σ : P ≃* P} (χ : TwistCoinvariants σ →* D) (hχ : IsOfFinOrder χ) :
    IsOfFinOrder (χ.comp (twistClass σ)) ∧
      ∀ x, χ.comp (twistClass σ) (σ x) = χ.comp (twistClass σ) x := by
  refine ⟨(MonoidHom.compHom' (twistClass σ)).isOfFinOrder hχ, ?_⟩
  intro x
  have h : twistClass σ (x * (σ x)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff (N := (twistChange σ).range) _).mpr ⟨x, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact congrArg χ h.symm

/-- Extend the torsion character and realize the kernel refinement for every
finite-order extension, with its group quotient and comparison of orbit quotients. -/
theorem latticeChoice : LatticeChoiceStatement.{u, v} := by
  intro k _ _ G _ _ L X Y _ hY hqc a π hstab hπ σ c hL D _ κ
  obtain ⟨hc, -, _, ρ, -, hρ, -⟩ := pointComponents k G
  obtain ⟨-, -, ht, hLang, -⟩ := neutralPoint k G
  let φ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  have heq : ∀ x, c (σ x) = ρ φ (c x) := hρ φ
  constructor
  · obtain ⟨-, -, -, extend⟩ := coinvariantExtension.{_, _, v}
      (geometricPoints k G) (componentGroup k G) σ (ρ φ) c hc heq hLang
    exact extend D κ
  intro χ hχ _
  obtain ⟨hfin, hinv⟩ := twistPullback (σ := σ) χ hχ
  obtain ⟨-, -, -, refineKer⟩ := (componentLattice.{_, _, v}
    (geometricPoints k G) (componentGroup k G) σ (ρ φ) c hc heq ht).2 L.points hL
  obtain ⟨hA, hidx⟩ := refineKer D (χ.comp (twistClass σ)) hfin hinv
  obtain ⟨L', hpoints⟩ := (discreteLattice k G).1 _ hA
  rw [← hpoints] at hA hidx
  have hle : L'.points ≤ L.points := hpoints.le.trans inf_le_left
  refine ⟨L', hpoints, hidx, hA, latticeGroupExistence k G L' hA, ?_⟩
  obtain ⟨⟨Y', π', hπ'⟩, compare⟩ :=
    latticeRefinement k G L' L hle hidx X Y a π hstab hπ
  obtain ⟨⟨r, hr, -⟩, props⟩ := compare Y' π' hπ'
  obtain ⟨hf, he, hs, hcompact, htype, hsep⟩ := props r hr
  exact ⟨Y', π', r, htype hY, hcompact hqc, hπ', hr, hf, he, hs, hsep⟩

end Langlands.Ngo.Counting
