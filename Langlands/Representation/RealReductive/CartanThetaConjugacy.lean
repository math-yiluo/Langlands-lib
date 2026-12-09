import Langlands.Representation.RealReductive.CartanOrbitMinimum
import Langlands.Representation.RealReductive.CartanRegularLieAlgebra
import Langlands.Representation.RealReductive.LieAlgebraJordan
import Langlands.Representation.RealReductive.CartanWeylFinite

/-! # Conjugacy to a θ-stable Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open LieAlgebra

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The adjoint action of the split component is trivial on the Lie algebra. -/
theorem adjoint_eq_one_of_splitComponent {s : G} (hs : s ∈ R.splitComponent) :
    R.adjoint s = 1 := by
  obtain ⟨X, hX, rfl⟩ := R.mem_splitComponent.mp hs
  apply LinearEquiv.ext
  intro Y
  change R.adjoint (R.exp X) Y = Y
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [R.coe_toUnits_exp]
  exact (R.commute_of_mem_lieSplitComponent hX Y).exp_left

/-- In inner type, every adjoint transformation has a representative in the zero group. -/
theorem exists_adjoint_eq_of_zeroGroup (hI : R.IsInnerType) (g : G) :
    ∃ z : R.zeroGroup, R.adjoint (z : G) = R.adjoint g := by
  obtain ⟨e, he⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
  let t := e.symm g
  have hg : g = (t.1 : G) * (t.2 : G) := (e.apply_symm_apply g).symm.trans (he t)
  exact ⟨t.1, by rw [hg, map_mul, R.adjoint_eq_one_of_splitComponent t.2.property, mul_one]⟩

/-- Conjugation preserves the Cartan subalgebra property. -/
theorem isCartanSubalgebra_conjSubalgebra (g : G) {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) : R.IsCartanSubalgebra (R.conjSubalgebra g h) := by
  let e := R.adjointLie g
  let h' := R.conjSubalgebra g h
  refine ⟨?_, ?_⟩
  · exact (h.equivMapOfInjective e.toLieHom e.injective).nilpotent_iff_equiv_nilpotent.mp hh.nilpotent
  · apply le_antisymm ?_ h'.le_normalizer
    intro Y hY
    let V := e.symm Y
    have hVY : e V = Y := e.apply_symm_apply Y
    have hV : V ∈ h.normalizer := by
      apply (h.mem_normalizer_iff V).mpr
      intro T hT
      have hEt : e T ∈ h' := ⟨T, hT, rfl⟩
      obtain ⟨U, hU, hEq⟩ := (h'.mem_normalizer_iff Y).mp hY (e T) hEt
      have hresult : U = ⁅V, T⁆ := e.injective (by
        change e U = e ⁅V, T⁆
        rw [e.map_lie, hVY]
        exact hEq)
      exact hresult ▸ hU
    exact ⟨V, hh.self_normalizing ▸ hV, hVY⟩

/-- In inner type, every Cartan subalgebra is conjugate by the zero group to a θ-stable one. -/
theorem exists_thetaStableCartan_conj (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h) :
    ∃ g : R.zeroGroup, R.IsThetaStableCartan (R.conjSubalgebra (g : G) h) := by
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
  have hk := R.ker_ad_eq_of_mem_cartanRegularElements hh hX
  have hc := R.isClosed_lieAlgebraAdjointOrbit_of_isSemisimple X
    (R.isSemisimple_lmul_of_mem_cartan hh hX.1)
  obtain ⟨g, hg⟩ := R.exists_adjoint_commutes_daggerLie_of_isClosed X hc
  obtain ⟨z, hz⟩ := R.exists_adjoint_eq_of_zeroGroup hI g
  let e := R.adjointLie (z : G)
  let Y := e X
  have hY : ⁅Y, R.daggerLie Y⁆ = 0 := by
    change ⁅R.adjoint (z : G) X, R.daggerLie (R.adjoint (z : G) X)⁆ = 0
    rwa [hz]
  let h' := R.conjSubalgebra (z : G) h
  have hmem (U : R.lieAlgebra) : U ∈ h' ↔ ⁅Y, U⁆ = 0 := by
    have hker (V : R.lieAlgebra) : V ∈ h ↔ ⁅X, V⁆ = 0 := by
      change V ∈ h.toSubmodule ↔ _
      rw [← hk]
      exact LinearMap.mem_ker
    constructor
    · rintro ⟨V, hV, rfl⟩
      change ⁅e X, e V⁆ = 0
      rw [← e.map_lie, (hker _).mp hV, map_zero]
    · intro hu
      refine ⟨e.symm U, (hker _).mpr ?_, e.apply_symm_apply U⟩
      apply e.injective
      change e ⁅X, e.symm U⁆ = e 0
      rw [e.map_lie, e.apply_symm_apply, map_zero]
      exact hu
  have htheta (U : R.lieAlgebra) (hU : U ∈ h') : R.lieCartan U ∈ h' := by
    apply (hmem _).mpr
    change ⁅Y, -(R.daggerLie U)⁆ = 0
    rw [lie_neg, R.lie_daggerLie_eq_zero_of_commutes_daggerLie hY ((hmem U).mp hU), neg_zero]
  refine ⟨z, R.isCartanSubalgebra_conjSubalgebra (z : G) hh, le_antisymm ?_ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact htheta U hU
  · intro U hU
    refine ⟨R.lieCartan U, htheta U hU, ?_⟩
    apply Subtype.ext
    rw [R.coe_lieCartan, R.coe_lieCartan]
    change -(R.dagger.linear (-R.dagger (U : A))) = (U : A)
    rw [map_neg, R.dagger.apply_apply, neg_neg]

/-- Conjugation of a Cartan Lie algebra identifies its Weyl group with that of the conjugate. -/
def cartanWeylGroupConjEquiv (g : R.zeroGroup) (h : LieSubalgebra ℝ R.lieAlgebra) :
    R.cartanWeylGroup h ≃ R.cartanWeylGroup (R.conjSubalgebra (g : G) h) := by
  let f := MulAut.conj g
  let H := R.cartanSubgroup h
  let H' := R.cartanSubgroup (R.conjSubalgebra (g : G) h)
  let N := Subgroup.normalizer (H : Set R.zeroGroup)
  let N' := Subgroup.normalizer (H' : Set R.zeroGroup)
  have hH : H.map f = H' := (R.cartanSubgroup_conjSubalgebra g h).symm
  have hN : N.map f = N' := by
    change (Subgroup.normalizer (H : Set R.zeroGroup)).map f =
      Subgroup.normalizer (H' : Set R.zeroGroup)
    rw [← hH]
    exact Subgroup.map_equiv_normalizer_eq H f
  let eN := (f.subgroupMap N).trans (MulEquiv.subgroupCongr hN)
  refine Quotient.congr eN.toEquiv ?_
  intro n m
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change n⁻¹ * m ∈ H.subgroupOf N ↔ (eN n)⁻¹ * eN m ∈ H'.subgroupOf N'
  rw [← map_inv eN, ← map_mul eN]
  change ((n⁻¹ * m : N) : R.zeroGroup) ∈ H ↔ f ((n⁻¹ * m : N) : R.zeroGroup) ∈ H'
  rw [← hH, Subgroup.map_equiv_eq_comap_symm f H]
  change _ ↔ f.symm (f ((n⁻¹ * m : N) : R.zeroGroup)) ∈ H
  rw [f.symm_apply_apply]

/-- The Weyl group of every Cartan subalgebra of a group of inner type is finite. -/
theorem finite_cartanWeylGroup_of_innerType (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h) :
    Finite (R.cartanWeylGroup h) := by
  obtain ⟨g, hg⟩ := R.exists_thetaStableCartan_conj hI hh
  let : Finite (R.cartanWeylGroup (R.conjSubalgebra (g : G) h)) :=
    R.finite_cartanWeylGroup_of_thetaStable hI hg
  exact Finite.of_injective (R.cartanWeylGroupConjEquiv g h) (R.cartanWeylGroupConjEquiv g h).injective

end Langlands.RealReductive.RealReductiveGroup
