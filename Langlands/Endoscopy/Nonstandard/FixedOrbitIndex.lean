import Langlands.Endoscopy.Nonstandard.CorootOrbit
import Langlands.Endoscopy.Nonstandard.DiagonalIndex
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Indices of the full and Levi fixed coroot lattices -/

noncomputable section

namespace Langlands.Endoscopy.Nonstandard

open Submodule
open scoped Classical

section Permutation

variable {ι Ω Γ Y : Type*} [Fintype ι] [Fintype Ω] [AddCommGroup Y]

/-- The sums on distinct nonempty fibres are independent over the integers. -/
private theorem independent_sums {v : ι → Y} (hv : LinearIndependent ℤ v)
    {p : ι → Ω} (hp : Function.Surjective p) :
    LinearIndependent ℤ (fun u : Ω => ∑ i with p i = u, v i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h u
  obtain ⟨i, rfl⟩ := hp u
  apply Fintype.linearIndependent_iff.mp hv (c ∘ p) _ i
  rw [← Finset.sum_fiberwise Finset.univ p]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [Function.comp_apply, (Finset.mem_filter.mp hi).2]

/-- In a permutation lattice, fixed elements supported on a union of orbits
are generated integrally by the corresponding orbit sums. -/
private theorem fixed_span {v : ι → Y} (hv : LinearIndependent ℤ v)
    {p : ι → Ω} (hp : Function.Surjective p) (L : Set Ω)
    (σ : Γ → Equiv.Perm ι) (f : Γ → Y ≃ₗ[ℤ] Y)
    (horb : ∀ i j, p i = p j ↔ ∃ γ, σ γ i = j)
    (hact : ∀ γ i, f γ (v i) = v (σ γ i)) :
    span ℤ (v '' (p ⁻¹' L)) ⊓ (⨅ γ, (f γ).toLinearMap.eqLocus LinearMap.id) =
      span ℤ (Set.range fun u : L => ∑ i with p i = u.val, v i) := by
  apply le_antisymm
  · rintro x ⟨hx, hfix⟩
    obtain ⟨c, hc, hcx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ).mp hx
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype c (fun i a => a • v i)
        (fun _ => zero_smul _ _)] at hcx
    have constant (i j : ι) (h : p i = p j) : c i = c j := by
      obtain ⟨γ, rfl⟩ := (horb i j).mp h
      have hγ : f γ x = x := LinearMap.mem_eqLocus.mp ((mem_iInf _).mp hfix γ)
      have eq : ∑ k, c ((σ γ).symm k) • v k = ∑ k, c k • v k := by
        rw [← Equiv.sum_comp (σ γ) (fun k => c ((σ γ).symm k) • v k), hcx, ← hγ]
        conv_rhs => rw [← hcx, map_sum]
        simp only [Equiv.symm_apply_apply, map_smul, hact]
      simpa only [Equiv.symm_apply_apply] using
        Fintype.linearIndependent_iffₛ.mp hv (fun k => c ((σ γ).symm k)) c eq (σ γ i)
    rw [← hcx, ← Finset.sum_fiberwise Finset.univ p]
    apply sum_mem
    intro u _
    obtain ⟨j, rfl⟩ := hp u
    have eq : ∑ i with p i = p j, c i • v i = c j • ∑ i with p i = p j, v i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [constant i j (Finset.mem_filter.mp hi).2]
    rw [eq]
    by_cases hj : p j ∈ L
    · exact smul_mem _ _ (subset_span ⟨⟨p j, hj⟩, rfl⟩)
    · rw [(Finsupp.mem_supported' ℤ _).mp hc j hj, zero_smul]
      exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨u, rfl⟩
    constructor
    · refine sum_mem fun i hi => subset_span ⟨i, ?_, rfl⟩
      change p i ∈ L
      exact (Finset.mem_filter.mp hi).2.symm ▸ u.property
    · refine (mem_iInf _).mpr fun γ => LinearMap.mem_eqLocus.mpr ?_
      change f γ (∑ i with p i = u.val, v i) = ∑ i with p i = u.val, v i
      rw [map_sum, Finset.sum_filter, Finset.sum_filter]
      have keep (i : ι) : p (σ γ i) = p i := ((horb _ _).mpr ⟨γ, rfl⟩).symm
      simpa only [keep, hact] using Equiv.sum_comp (σ γ) (fun i => if p i = u.val then v i else 0)

end Permutation

private theorem invariant_span (D : BasedDatum) {Γ : Type*} [Group Γ] [Finite Γ]
    (τ : Γ →* D.datum.Aut) {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (e : ι ≃ D.simple) {p : ι → Ω} (hp : Function.Surjective p)
    (σ : Γ → Equiv.Perm ι) (horb : ∀ i j, p i = p j ↔ ∃ γ, σ γ i = j)
    (he : ∀ γ i, (τ γ).indexEquiv (e i) = (e (σ γ i)).val)
    {S : Set D.I} (hS : SimpleCorootsSpan D S) (L : Set Ω)
    (hL : ∀ i, (e i).val ∈ S ↔ p i ∈ L) :
    invariantCoroots D τ S = (span ℤ (Set.range fun u : L =>
      ratMap D.Y (∑ i with p i = u.val, D.datum.coroot (e i)))).toAddSubgroup := by
  let v (i : ι) := D.datum.coroot (e i)
  have hv : LinearIndependent ℤ v :=
    D.base.linearIndepOn_coroot.linearIndependent.comp e e.injective
  have him : D.datum.coroot '' (D.simple ∩ S) = v '' (p ⁻¹' L) := by
    ext y
    constructor
    · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact ⟨i, (hL i).mp (by rw [hi]; exact hj'), by simp only [v, hi]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e i, ⟨(e i).property, (hL i).mpr hi⟩, rfl⟩
  have act (γ : Γ) (i : ι) : (τ γ).coweightEquiv.symm (v i) = v (σ γ i) := by
    unfold v
    rw [← he]
    exact (τ γ).symm.toHom.coroot_coweightMap_apply D.datum D.datum (e i)
  unfold invariantCoroots
  dsimp only
  unfold SimpleCorootsSpan at hS
  rw [← hS, him, fixed_span hv hp L σ (fun γ => (τ γ).coweightEquiv.symm) horb act,
    map_span, ← Set.range_comp]
  rfl

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {Ω : Type*} [Fintype Ω]

/-- The two lattices in the second rational space use the same orbit labels,
with the transported generators scaled by `b`. -/
private theorem index_on_orbits (m : SimpleCorootMatching M Ω) (L : Set Ω)
    {S : Set A.I} {T : Set B.I} (hS : SimpleCorootsSpan A S) (hT : SimpleCorootsSpan B T)
    (h₁ : ∀ i : A.simple, i.val ∈ S ↔ m.orbit i ∈ L)
    (h₂ : ∀ i : A.simple, (m.e i).val ∈ T ↔ m.orbit i ∈ L) :
    ρ.index S T = ∏ u : L, m.b u := by
  let := Fintype.ofFinite A.simple
  have stable (γ : Γ) (i : A.I) : i ∈ A.simple ↔ (ρ.first γ).indexEquiv i ∈ A.simple := by
    conv_rhs => rw [← (ρ.compat γ).1]
    exact ((ρ.first γ).indexEquiv.injective.mem_set_image).symm
  let σ : Γ → Equiv.Perm A.simple := fun γ =>
    (ρ.first γ).indexEquiv.subtypeEquiv (stable γ)
  have he (γ : Γ) (i : A.simple) : (ρ.first γ).indexEquiv i = (σ γ i).val := rfl
  have horb (i j : A.simple) : m.orbit i = m.orbit j ↔ ∃ γ, σ γ i = j := by
    rw [m.sameOrbit]
    exact exists_congr fun γ => by rw [he, Subtype.ext_iff]
  have first := invariant_span A ρ.first (Equiv.refl A.simple) m.onto σ horb he hS L h₁
  have second := invariant_span B ρ.second m.e m.onto σ horb
    (fun γ i => m.equivariant γ i _ (he γ i)) hT L h₂
  let v (u : L) := ratMap B.Y (∑ i with m.orbit i = u.val, B.datum.coroot (m.e i))
  have hv : LinearIndependent ℚ v := by
    have hb : LinearIndependent ℤ (fun i => B.datum.coroot (m.e i)) :=
      B.base.linearIndepOn_coroot.linearIndependent.comp m.e m.e.injective
    exact Module.Flat.linearIndependent_one_tmul (S := ℚ)
      ((independent_sums hb m.onto).comp (fun u : L => u.val) Subtype.val_injective)
  have transport : ρ.transported S =
      (span ℤ (Set.range fun u : L => m.b u • v u)).toAddSubgroup := by
    rw [CommonAction.transported, first]
    let f := ψ.push.toLinearMap.restrictScalars ℤ
    erw [← map_toAddSubgroup f, map_span, ← Set.range_comp]
    congr 3
    funext u
    change ψ.push (ratMap A.Y (∑ i with m.orbit i = u.val, A.datum.coroot i)) = m.b u • v u
    unfold v
    rw [map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [m.scale, (Finset.mem_filter.mp hi).2]
  rw [CommonAction.index, second, transport]
  exact (diagonalIndex v hv (fun u => m.b u) (fun u => m.positive u)).2

/-- Each fixed-lattice index is the product of the positive simple-coroot scales,
once per orbit in the corresponding root set. -/
theorem fixedOrbitIndex (m : SimpleCorootMatching M Ω) : FixedOrbitIndexStatement m := by
  constructor
  · refine (index_on_orbits m Set.univ m.fullSpan₁ m.fullSpan₂ (fun _ => Iff.rfl)
      (fun _ => Iff.rfl)).trans ?_
    convert (Equiv.Set.univ Ω).prod_comp m.b using 2
    · ext
      simp
    · rfl
  · exact index_on_orbits m m.L m.leviSpan₁ m.leviSpan₂ m.levi₁ m.levi₂

open AOne in
/-- The two fixed indices for the split example with scale `2/3`. -/
example : (action twoThirds).index Set.univ Set.univ = 2 / 3 ∧
    (action twoThirds).index (torus twoThirds).first (torus twoThirds).second = 1 := by
  let : IsEmpty orbitMatching.L := ⟨fun i => i.property⟩
  have h := fixedOrbitIndex orbitMatching
  exact ⟨h.1.trans (Fintype.prod_unique _), h.2.trans (Fintype.prod_empty _)⟩

end Langlands.Endoscopy.Nonstandard
