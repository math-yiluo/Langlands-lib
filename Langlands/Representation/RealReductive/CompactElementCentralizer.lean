import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.ProductExpChart

/-! # Cartan coordinates of the centralizer of a compact element -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Conjugation by `t ∈ K` fixes a group element precisely when it fixes both of the
element's Cartan coordinates. -/
theorem commute_cartanMap_iff (t k : R.maximalCompact) (X : R.pSpace) :
    Commute (t : G) (R.cartanMap (k, X)) ↔
      Commute (t : G) (k : G) ∧ R.adjoint (t : G) (X : R.lieAlgebra) = X := by
  let k' := t * k * t⁻¹
  let X' : R.pSpace := ⟨_, R.adjoint_mem_pSpace' t X.property⟩
  have hconj : R.cartanMap (k', X') = (t : G) * R.cartanMap (k, X) * (t : G)⁻¹ := by
    rw [R.cartanMap_apply, R.cartanMap_apply]
    change (t : G) * (k : G) * (t : G)⁻¹ * R.exp (R.adjoint (t : G) (X : R.lieAlgebra)) =
      (t : G) * ((k : G) * R.exp (X : R.lieAlgebra)) * (t : G)⁻¹
    rw [R.exp_adjoint_eq]
    group
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  constructor
  · intro hc
    have h : R.cartanMap (k', X') = R.cartanMap (k, X) := by
      rw [hconj, hc.eq, mul_inv_cancel_right]
    have hp : (k', X') = (k, X) := e.injective (by simpa only [he] using h)
    have hk := congrArg (fun p : R.maximalCompact × R.pSpace => (p.1 : G)) hp
    have hX := congrArg (fun p : R.maximalCompact × R.pSpace => (p.2 : R.lieAlgebra)) hp
    refine ⟨?_, hX⟩
    change (t : G) * (k : G) * (t : G)⁻¹ = (k : G) at hk
    exact mul_inv_eq_iff_eq_mul.mp hk
  · rintro ⟨hk, hX⟩
    have hk' : k' = k := Subtype.ext (by
      change (t : G) * (k : G) * (t : G)⁻¹ = (k : G)
      rw [hk.eq, mul_inv_cancel_right])
    have hX' : X' = X := Subtype.ext hX
    rw [hk', hX'] at hconj
    exact (mul_inv_eq_iff_eq_mul.mp hconj.symm)

/-- The full centralizer of a compact element with trivial fixed space in `𝔭` is compact. -/
theorem isCompact_centralizer_of_fixed_pSpace_eq_zero (t : R.maximalCompact)
    (ht : ∀ X ∈ R.pSpace, R.adjoint (t : G) X = X → X = 0) :
    IsCompact (Subgroup.centralizer ({(t : G)} : Set G) : Set G) := by
  let : T2Space G := R.t2Space
  apply R.isCompact_maximalCompact.of_isClosed_subset (Set.isClosed_centralizer _)
  intro g hg
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k, X⟩, h⟩ := e.surjective g
  rw [he] at h
  have hc : Commute (t : G) (R.cartanMap (k, X)) := by
    rw [h]
    exact (Subgroup.mem_centralizer_iff.mp hg) (t : G) (Set.mem_singleton _)
  have hX := ht _ X.property ((R.commute_cartanMap_iff t k X).mp hc).2
  rw [← h, R.cartanMap_apply, hX, R.exp_zero, mul_one]
  exact k.property

end Langlands.RealReductive.RealReductiveGroup
