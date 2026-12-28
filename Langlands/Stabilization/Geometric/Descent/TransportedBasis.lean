import Langlands.Stabilization.Geometric.Descent.JordanBasis

/-! # Linear independence and coordinates on the span of Jordan transports -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Stabilization.Geometric.Descent

section

variable {I : Type u} {V : Type v} {W : Type w}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (o : I → Set I) (B : I → V →ₗ[ℂ] ℂ)

/-- Select a single form for each distinct orbit. -/
def orbitVector (i : ↥(Set.range o)) : V →ₗ[ℂ] ℂ := B i.property.choose

theorem orbitVector_eq (he : ∀ a b, o a = o b → B a = B b) (a : I) :
    orbitVector o B ⟨o a, Set.mem_range_self _⟩ = B a :=
  he _ _ (Set.mem_range_self (f := o) a).choose_spec

theorem orbitVector_range (he : ∀ a b, o a = o b → B a = B b) :
    Set.range (orbitVector o B) = Set.range B := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.property.choose, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, orbitVector_eq o B he a⟩

/-- A relation between transported vectors would give a relation between
averages on disjoint nonempty finite subsets of a linearly independent family. -/
theorem independent_orbitVector (hf : ∀ a, (o a).Finite)
    (ho : ∀ a b, o a = o b ↔ a ∈ o b)
    (M : V → W → Prop) (hl : ∀ t, ∃ f, M f t)
    (E : I → W →ₗ[ℂ] ℂ) (hi : LinearIndependent ℂ E)
    (ha : ∀ a, AgreesOn M (B a)
      (((hf a).toFinset.card : ℂ)⁻¹ • ∑ b ∈ (hf a).toFinset, E b)) :
    LinearIndependent ℂ (orbitVector o B) := by
  let a : ↥(Set.range o) → I := fun i => i.property.choose
  let O (i : ↥(Set.range o)) := (hf (a i)).toFinset
  have mem (i j : ↥(Set.range o)) : a i ∈ O j ↔ i = j := by
    change a i ∈ (hf (a j)).toFinset ↔ _
    rw [Set.Finite.mem_toFinset, ← ho, show o (a i) = i.val from i.property.choose_spec,
      show o (a j) = j.val from j.property.choose_spec, Subtype.val_inj]
  apply linearIndependent_iff'.mpr
  intro s g h i hi'
  have hsum : ∑ j ∈ s, g j • (((O j).card : ℂ)⁻¹ • ∑ b ∈ O j, E b) = 0 := by
    apply LinearMap.ext
    intro t
    obtain ⟨f, hft⟩ := hl t
    have hx := LinearMap.congr_fun h f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hx ⊢
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hx
    have hj := ha (a j) f t hft
    rw [LinearMap.smul_apply, LinearMap.sum_apply] at hj
    exact congrArg (g j • ·) hj.symm
  have hcoef : ∑ j ∈ s, ∑ b ∈ O j,
      Finsupp.single b (g j * ((O j).card : ℂ)⁻¹) = (0 : I →₀ ℂ) := by
    apply hi.finsuppLinearCombination_injective
    simpa only [map_sum, map_zero, Finsupp.linearCombination_single, ← Finset.smul_sum,
      ← mul_smul] using hsum
  have he := DFunLike.congr_fun hcoef (a i)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    mem, Finsupp.zero_apply, Finset.sum_ite_eq, hi', ite_true] at he
  have hcard : ((O i).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨a i, (mem i i).mpr rfl⟩)
  exact (mul_eq_zero.mp he).resolve_right (inv_ne_zero hcard)

variable (hi : LinearIndependent ℂ (orbitVector o B))

/-- Coordinates for an expansion on the span of the distinct transported vectors. -/
def orbitBasis (hi : LinearIndependent ℂ (orbitVector o B)) :
    Module.Basis ↥(Set.range o) ℂ (Submodule.span ℂ (Set.range (orbitVector o B))) :=
  Module.Basis.span hi

theorem orbitBasis_apply (he : ∀ a b, o a = o b → B a = B b) (a : I) :
    (orbitBasis o B hi ⟨o a, Set.mem_range_self _⟩).val = B a :=
  (Module.Basis.coe_span_apply hi _).trans (orbitVector_eq o B he a)

theorem orbitBasis_repr (he : ∀ a b, o a = o b → B a = B b)
    (ho : ∀ a b, o a = o b ↔ a ∈ o b) (s : Finset I) (g : I → ℂ)
    (x : Submodule.span ℂ (Set.range (orbitVector o B)))
    (hx : x.val = ∑ i ∈ s, g i • B i) (b : I) :
    (orbitBasis o B hi).repr x ⟨o b, Set.mem_range_self _⟩ =
      ∑ i ∈ s with i ∈ o b, g i := by
  let e := orbitBasis o B hi
  let l : I → ↥(Set.range o) := fun i => ⟨o i, Set.mem_range_self _⟩
  have hl (i : I) : l i = l b ↔ i ∈ o b := Subtype.ext_iff.trans (ho i b)
  have h : x = ∑ i ∈ s, g i • e (l i) := by
    apply Subtype.ext
    rw [hx, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (g i • ·) (orbitBasis_apply o B hi he i).symm
  change e.repr x (l b) = _
  rw [h, map_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
  by_cases hm : i ∈ o b <;> simp [hl, hm]

end

namespace JordanSlice.GermTransport

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}

section Ordinary

variable (R : J.GermTransport A D .ordinary)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))

include h in
theorem independent_ordinary :
    LinearIndependent ℂ (orbitVector (d.invariantOrbit D) R.ordinary) :=
  independent_orbitVector _ _ (d.invariantOrbit_finite h) (d.invariantOrbit_eq_iff h)
    _ R.lift _ (D.independent_invariantUnipAt k) (R.ordinary_agrees h)

include h in
theorem ordinary_range :
    Set.range (orbitVector (d.invariantOrbit D) R.ordinary) = R.transported :=
  (orbitVector_range _ _ (fun a b he =>
    (R.ordinary_eq_iff h a b).mpr ((d.invariantOrbit_eq_iff h a b).mp he))).trans
      R.transported_ordinary.symm

theorem ordinary_repr (s : Finset ↥(D.ΓunipAt k)) (g : ↥(D.ΓunipAt k) → ℂ)
    (v : Submodule.span ℂ (Set.range (orbitVector (d.invariantOrbit D) R.ordinary)))
    (hv : v.val = ∑ i ∈ s, g i • R.ordinary i) (b : ↥(D.ΓunipAt k)) :
    (orbitBasis _ _ (R.independent_ordinary h)).repr v ⟨d.invariantOrbit D b, Set.mem_range_self _⟩ =
      ∑ i ∈ s with i ∈ d.invariantOrbit D b, g i :=
  orbitBasis_repr _ _ _ (fun a b he =>
    (R.ordinary_eq_iff h a b).mpr ((d.invariantOrbit_eq_iff h a b).mp he))
    (d.invariantOrbit_eq_iff h) s g v hv b

end Ordinary

section Stable

variable (R : J.GermTransport A D .stable) (h : StableCompatible d D)
    (hs : Function.Surjective d.stableProjection)

include h hs in
theorem independent_stable : LinearIndependent ℂ (orbitVector (h.localOrbit hs) R.stable) :=
  independent_orbitVector _ _ (h.localOrbit_finite hs) (h.localOrbit_eq_iff hs)
    _ R.lift _ D.independent_stableUnip (R.stable_agrees h hs)

theorem stable_range :
    Set.range (orbitVector (h.localOrbit hs) R.stable) = R.transported :=
  (orbitVector_range _ _ (fun a b he =>
    (R.stable_eq_iff h hs a b).mpr ((h.localOrbit_eq_iff hs a b).mp he))).trans
      R.transported_stable.symm

theorem stable_repr (s : Finset ↥D.Δunip) (g : ↥D.Δunip → ℂ)
    (v : Submodule.span ℂ (Set.range (orbitVector (h.localOrbit hs) R.stable)))
    (hv : v.val = ∑ i ∈ s, g i • R.stable i) (b : ↥D.Δunip) :
    (orbitBasis _ _ (R.independent_stable h hs)).repr v ⟨h.localOrbit hs b, Set.mem_range_self _⟩ =
      ∑ i ∈ s with i ∈ h.localOrbit hs b, g i :=
  orbitBasis_repr _ _ _ (fun a b he =>
    (R.stable_eq_iff h hs a b).mpr ((h.localOrbit_eq_iff hs a b).mp he))
    (h.localOrbit_eq_iff hs) s g v hv b

end Stable
end JordanSlice.GermTransport
end Langlands.Stabilization.Geometric.Descent
