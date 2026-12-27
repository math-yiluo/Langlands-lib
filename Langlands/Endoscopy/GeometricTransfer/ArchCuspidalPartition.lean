import Langlands.Endoscopy.GeometricTransfer.ArchGermPartition

/-! # Gluing localized tests with prescribed vanishing orbital rows -/

noncomputable section
open Filter Set
open scoped Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w a b

/-- A subspace given by vanishing of a family of regular orbital evaluations. -/
def DefinedByRows (A : ArchOrbital.{u,v,w}) (C : Submodule ℂ A.Q) : Prop :=
  ∃ J : Set A.tests.Index, ∀ x, x ∈ C ↔ ∀ j ∈ J, A.tests.eval j x = 0

variable {A : ArchOrbital.{u,v,w}} {C : Submodule ℂ A.Q}
  {ι : Type a} {S : Set A.X} {U : ι → Set A.X}

namespace GermPartition
variable (P : A.GermPartition S U)

/-- Although the selectors need not preserve the subspace, their joint germs on
its elements can be realized inside the subspace. -/
theorem insert_rows (rows : DefinedByRows A C) (i : ι) {x : A.Q} (hx : x ∈ C) :
    ∃ y ∈ C, A.localize S y = P.insert i (A.localize (U i) x) := by
  obtain ⟨f, rfl⟩ := A.proj_surjective x
  let V := {j | A.tests.eval j (P.select i (A.proj f)) = A.tests.eval j (A.proj f)}
  obtain ⟨m, b, hm, hb, hmul⟩ := (P.piece i).cut V (P.keep i (A.proj f))
  obtain ⟨g, hg, he⟩ := hmul f
  have hev (j) : A.tests.eval j (A.proj g) = b j * A.tests.eval j (A.proj f) := he j
  obtain ⟨J, hJ⟩ := rows
  refine ⟨A.proj g, (hJ _).mpr fun j hj => by rw [hev, (hJ _).mp hx j hj, mul_zero], ?_⟩
  change A.localize S (A.proj g) = A.localize S (P.select i (A.proj f))
  apply P.joint.localize_eq
  apply eventually_iSup.mpr
  intro k
  by_cases hk : k = i
  · subst k
    have ha : g - f ∈ A.away (U i) := by
      apply Set.disjoint_left.mpr
      intro x hx hU
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
      filter_upwards [hm x hU] with y hy
      rw [map_sub, Pi.sub_apply, hg, hy, one_mul, sub_self]
      rfl
    filter_upwards [(P.piece i).avoids (g - f) ha, P.keep i (A.proj f)] with j hj hj'
    rw [map_sub, sub_eq_zero] at hj
    exact hj.trans hj'.symm
  · filter_upwards [P.kill i k hk (A.proj f)] with j hj
    rw [hj, hev]
    by_cases hz : b j = 0
    · rw [hz, zero_mul]
    · have hV : A.tests.eval j (P.select i (A.proj f)) = A.tests.eval j (A.proj f) := hb hz
      rw [← hV, hj, mul_zero]

variable [Finite ι]

include P in
theorem sup_germKernel (rows : DefinedByRows A C) :
    C ⊔ A.germKernel S = ⨅ i, C ⊔ A.germKernel (U i) := by
  let _ := Fintype.ofFinite ι
  refine le_antisymm (le_iInf fun i => sup_le_sup_left ?_ _) ?_
  · intro x hx
    have hz : A.localize S x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change P.restrict i (A.localize S x) = 0
    rw [hz, map_zero]
  · intro x hx
    have h : ∀ i, ∃ y ∈ C, A.localize S y = P.insert i (P.restrict i (A.localize S x)) := by
      intro i
      obtain ⟨a, ha, z, hz, hx'⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx i)
      obtain ⟨y, hy, he⟩ := P.insert_rows rows i ha
      have hz' : A.localize (U i) z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
      refine ⟨y, hy, ?_⟩
      change A.localize S y = P.insert i (A.localize (U i) x)
      rw [← hx', map_add, hz', add_zero, he]
    choose y hy he using h
    have hloc : A.localize S (∑ i, y i) = A.localize S x := by
      rw [map_sum]
      simp_rw [he]
      exact P.sum_insert _
    exact Submodule.mem_sup.mpr ⟨_, C.sum_mem fun i _ => hy i, x - ∑ i, y i,
      (Submodule.Quotient.eq _).mp hloc.symm, by rw [add_comm, sub_add_cancel]⟩

include P in
theorem germKernel_eq_iInf : A.germKernel S = ⨅ i, A.germKernel (U i) := by
  let _ := Fintype.ofFinite ι
  ext x
  rw [Submodule.mem_iInf]
  simp only [← Submodule.Quotient.mk_eq_zero]
  change A.localize S x = 0 ↔ ∀ i, P.equiv (A.localize S x) i = 0
  exact ⟨fun h i => by rw [h, map_zero]; rfl,
    fun h => P.equiv.injective (by rw [map_zero]; exact funext h)⟩

include P in
/-- Pass the local cuspidal comparison for each piece to the joint support,
allowing a separate partition for each proper restriction. -/
theorem localized_rows (rows : DefinedByRows A C) {J : Type b}
    (B : J → ArchOrbital.{u,v,w}) (R : ∀ j, A.Q →ₗ[ℂ] (B j).Q)
    {T : ∀ j, Set (B j).X} {V : ∀ j, ι → Set (B j).X}
    (Q : ∀ j, (B j).GermPartition (T j) (V j))
    (piece : ∀ i, C ⊔ A.germKernel (U i) =
      ⨅ j, ((B j).germKernel (V j i)).comap (R j)) :
    C ⊔ A.germKernel S = ⨅ j, ((B j).germKernel (T j)).comap (R j) := by
  rw [P.sup_germKernel rows]
  simp_rw [piece, fun j => (Q j).germKernel_eq_iInf, Submodule.comap_iInf]
  exact iInf_comm

end GermPartition
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
