import Langlands.Stabilization.Geometric.Descent.InvariantOrbit
import Langlands.Stabilization.Geometric.Descent.StableOrbit

/-! # Local Jordan orbits as sums of distributions -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

private theorem independent_of_one_part {I : Type u} {J : I → Type v} {A : Type w}
    {V : Type r} [AddCommGroup V] [Module ℂ V] (U : I → Submodule ℂ V)
    (B : ∀ i, Module.Basis (J i) ℂ (U i)) (l : A → Σ i, J i) (hl : Function.Injective l)
    (hp : ∀ a b, (l a).1 = (l b).1) :
    LinearIndependent ℂ (fun a => (B (l a).1 (l a).2).val) := by
  cases isEmpty_or_nonempty A with
  | inl h => exact linearIndependent_empty_type
  | inr h =>
    obtain ⟨a⟩ := h
    let i := (l a).1
    have he (b : A) : ∃ j : J i, l b = ⟨i, j⟩ := by
      have hb : (l b).1 = i := hp b a
      generalize l b = y at hb ⊢
      obtain ⟨i', j⟩ := y
      change i' = i at hb
      subst i'
      exact ⟨j, rfl⟩
    choose j hj using he
    have hinj : Function.Injective j := by
      intro b c hbc
      apply hl
      rw [hj b, hj c, hbc]
    have eq : (fun b => (B (l b).1 (l b).2).val) = (U i).subtype ∘ B i ∘ j := by
      funext b
      rw [hj b]
      rfl
    rw [eq]
    exact ((B i).linearIndependent.comp j hinj).map' _ (Submodule.ker_subtype _)

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T)

namespace DistributionBasis

theorem independent_invariantUnipAt (k : H.Indices S) :
    LinearIndependent ℂ (D.invariantUnipAt k) := by
  apply independent_of_one_part D.U D.A (fun a : ↥(D.ΓunipAt k) => a.val) Subtype.val_injective
  intro a b
  exact ((D.mem_Γunip_iff_part _).mp (D.ΓunipAt_subset k a.property)).unique
    ((D.mem_Γunip_iff_part _).mp (D.ΓunipAt_subset k b.property))

theorem independent_stableUnip : LinearIndependent ℂ D.stableUnip := by
  apply independent_of_one_part D.U D.B (fun a : ↥D.Δunip => a.val) Subtype.val_injective
  intro a b
  exact ((D.mem_ΔEunipSupport_iff_part _).mp a.property.1).unique
    ((D.mem_ΔEunipSupport_iff_part _).mp b.property.1)

end DistributionBasis

namespace Descent

/-- A nonzero common change of normalization on each side cannot alter
which basis elements occur in a finite sum. -/
theorem orbit_support_eq {A : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {E : A → V} (h : LinearIndependent ℂ E) {s t : Finset A} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (he : c • ∑ a ∈ s, E a = d • ∑ a ∈ t, E a) : s = t := by
  have hl : (∑ a ∈ s, Finsupp.single a c) = ∑ a ∈ t, Finsupp.single a d := by
    apply h.finsuppLinearCombination_injective
    simpa only [map_sum, Finsupp.linearCombination_single, ← Finset.smul_sum] using he
  ext a
  have ha := DFunLike.congr_fun hl a
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at ha
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp_all

theorem orbit_sum_ne_zero {A : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {E : A → V} (h : LinearIndependent ℂ E) {s : Finset A} (hs : s.Nonempty) :
    ∑ a ∈ s, E a ≠ 0 := by
  intro he
  apply hs.ne_empty
  exact orbit_support_eq h one_ne_zero one_ne_zero (by simp only [one_smul, Finset.sum_empty, he])

variable {D}

namespace LocalDescendant

variable (d : LocalDescendant q x k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

/-- Sum of the distinct unipotent distributions in the local rational orbit. -/
def invariantOrbitForm (a : ↥(D.ΓunipAt k)) : T.space →ₗ[ℂ] ℂ :=
  ∑ b ∈ (d.invariantOrbit_finite h a).toFinset, D.invariantUnipAt k b

theorem invariantOrbitForm_eq_iff (a b : ↥(D.ΓunipAt k)) :
    d.invariantOrbitForm h a = d.invariantOrbitForm h b ↔ a ∈ d.invariantOrbit D b := by
  rw [← d.invariantOrbit_eq_iff h a b]
  constructor
  · intro he
    have hst := orbit_support_eq (D.independent_invariantUnipAt k)
      (s := (d.invariantOrbit_finite h a).toFinset) (t := (d.invariantOrbit_finite h b).toFinset)
      one_ne_zero one_ne_zero (by rw [one_smul, one_smul]; exact he)
    exact Set.Finite.toFinset_inj.mp hst
  · intro he
    unfold invariantOrbitForm
    exact congrArg (fun s => ∑ b ∈ s, D.invariantUnipAt k b) (Set.Finite.toFinset_inj.mpr he)

theorem invariantOrbitForm_ne_zero (a : ↥(D.ΓunipAt k)) : d.invariantOrbitForm h a ≠ 0 := by
  apply orbit_sum_ne_zero (D.independent_invariantUnipAt k)
  exact (d.invariantOrbit_finite h a).toFinset_nonempty.mpr
    ⟨a, (d.invariantOrbit_eq_iff h a a).mp rfl⟩

end LocalDescendant

namespace StableCompatible

variable {d : LocalDescendant q x k} (h : StableCompatible d D)
    (hs : Function.Surjective d.stableProjection)

/-- Sum of the distinct stable unipotent distributions in the local orbit. -/
def localOrbitForm (a : ↥D.Δunip) : T.space →ₗ[ℂ] ℂ :=
  ∑ b ∈ (h.localOrbit_finite hs a).toFinset, D.stableUnip b

theorem localOrbit_eq_iff (a b : ↥D.Δunip) :
    h.localOrbit hs a = h.localOrbit hs b ↔ a ∈ h.localOrbit hs b := by
  let := MulAction.compHom ↥D.Δunip (h.action hs)
  exact MulAction.orbit_eq_iff (G := LocalStableComponents x) (a := a) (b := b)

theorem localOrbitForm_eq_iff (a b : ↥D.Δunip) :
    h.localOrbitForm hs a = h.localOrbitForm hs b ↔ a ∈ h.localOrbit hs b := by
  rw [← h.localOrbit_eq_iff hs a b]
  constructor
  · intro he
    have hst := orbit_support_eq D.independent_stableUnip
      (s := (h.localOrbit_finite hs a).toFinset) (t := (h.localOrbit_finite hs b).toFinset)
      one_ne_zero one_ne_zero (by rw [one_smul, one_smul]; exact he)
    exact Set.Finite.toFinset_inj.mp hst
  · intro he
    unfold localOrbitForm
    exact congrArg (fun s => ∑ b ∈ s, D.stableUnip b) (Set.Finite.toFinset_inj.mpr he)

theorem localOrbitForm_ne_zero (a : ↥D.Δunip) : h.localOrbitForm hs a ≠ 0 := by
  apply orbit_sum_ne_zero D.independent_stableUnip
  exact (h.localOrbit_finite hs a).toFinset_nonempty.mpr
    ⟨a, (h.localOrbit_eq_iff hs a a).mp rfl⟩

end StableCompatible
end Descent
end Langlands.Stabilization.Geometric
