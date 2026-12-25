import Langlands.Stabilization.Geometric.OrbitalSeparation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Separation within one part, followed by variation on bounded supports. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

/-- Linearly independent functionals can be separated on a finite set of indices. -/
private theorem separate_finite {H : Type*} [AddCommGroup H] [Module ℂ H]
    {J : Type*} (v : J → Module.Dual ℂ H) (hv : LinearIndependent ℂ v)
    (s : Set J) (hs : s.Finite) (j : J) :
    ∃ f : H, ∀ i ∈ s, v i f = if i = j then 1 else 0 := by
  let W := Submodule.span ℂ (v '' (s \ {j}))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (hs.sdiff.image v)
  have hn : v j ∉ W := hv.notMem_span_image (by simp)
  have hd : v j ∉ W.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hd
  push Not at hd
  obtain ⟨f, hf, hne⟩ := hd
  refine ⟨(v j f)⁻¹ • f, fun i hi => ?_⟩
  rw [map_smul, smul_eq_mul]
  split
  · subst i
    exact inv_mul_cancel₀ hne
  · rename_i hij
    have hz := (Submodule.mem_dualCoannihilator f).mp hf (v i)
      (Submodule.subset_span (Set.mem_image_of_mem v ⟨hi, hij⟩))
    rw [hz, mul_zero]

namespace DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)
    {J : ζ.Part V → Type u} (B : ∀ p, Module.Basis (J p) ℂ (D.U p))

/-- Evaluation of a distribution of one part through its coordinates in a basis. -/
private theorem evaluate_block {p : ζ.Part V} {K : Type u}
    (C : Module.Basis K ℂ (D.U p)) (d : D.U p) (f : T.space) :
    d.val f = ∑ k ∈ (C.repr d).support, C.repr d k * (C k).val f := by
  have h := congrArg (fun x : D.U p => x.val f) (C.repr.symm_apply_apply d).symm
  simpa only [C.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h

/-- A distribution of one part vanishes on tests supported away from the locus of the part. -/
private theorem vanishes_away (p : ζ.Part V) (d : D.U p) (f : T.space)
    (h : Disjoint (T.support f) (ζ.locus V p)) : d.val f = 0 := by
  rw [D.evaluate_block (D.A p)]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  obtain ⟨C, _, hc, hv⟩ := D.supported ⟨p, i⟩
  apply hv f
  refine h.mono_right ?_
  rintro x ⟨c, hC, hx⟩
  exact ⟨_, D.liesOver ⟨p, i⟩, c, hc c hC, hx⟩

private theorem separate_part (E : Set (Σ p, J p)) (hE : T.DiscreteIndices E)
    (p : ζ.Part V) (j : J p) : ∃ f : T.space, ∀ i, (⟨p, i⟩ : Σ q, J q) ∈ E →
      (B p i).val f = if i = j then 1 else 0 := by
  let v : J p → Module.Dual ℂ T.space := fun i => (B p i).val
  have hv : LinearIndependent ℂ v :=
    (B p).linearIndependent.map' (D.U p).subtype (Submodule.ker_subtype _)
  obtain ⟨g, hg⟩ : ∃ g, v j g ≠ 0 := by
    by_contra! h
    exact hv.ne_zero j (LinearMap.ext h)
  have hm : ¬ Disjoint (T.support g) (ζ.locus V p) :=
    fun h => hg (D.vanishes_away p _ g h)
  have hf := hE (T.support g) ⟨{g}, by simp⟩
  apply separate_finite v hv ((Function.Embedding.sigmaMk p) ⁻¹' E) _ j
  exact (hf.preimage_embedding (Function.Embedding.sigmaMk p)).subset fun _ hi => ⟨hi, hm⟩

private theorem vary_basis (hv : D.LocalVariation .orbital) (p : ζ.Part V) (f : T.space) :
    ∃ X, T.Bounded X ∧ ∀ s : Finset (Σ q, J q), ∃ g : T.space, T.support g ⊆ X ∧
      ∀ y ∈ s, (B y.1 y.2).val g = if y.1 = p then (B y.1 y.2).val f else 0 := by
  obtain ⟨X, hX, h⟩ := hv p trivial f
  refine ⟨X, hX, fun s => ?_⟩
  let t (y : Σ q, J q) := ((D.A y.1).repr (B y.1 y.2)).support.map
    (Function.Embedding.sigmaMk y.1)
  obtain ⟨g, _, hg, _, he⟩ := h (s.biUnion t)
  refine ⟨g, hg, fun ⟨q, i⟩ hy => ?_⟩
  let r := (D.A q).repr (B q i)
  have he' (a) (ha : a ∈ r.support) :
      (D.A q a).val g = if q = p then (D.A q a).val f else 0 :=
    he ⟨q, a⟩ (Finset.mem_biUnion.mpr ⟨⟨q, i⟩, hy, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩)
  change (B q i).val g = if q = p then (B q i).val f else 0
  rw [D.evaluate_block (D.A q) (B q i) g, D.evaluate_block (D.A q) (B q i) f]
  split
  · rename_i hqp
    exact Finset.sum_congr rfl fun a ha => by rw [he' a ha, ite_eq_left hqp]
  · rename_i hqp
    exact Finset.sum_eq_zero fun a ha => by rw [he' a ha, ite_eq_right hqp, mul_zero]

end DistributionBasis

/-- One test takes the value one at a chosen index of a discrete set of basis
distributions and zero at every other index of the set. -/
theorem orbitalSeparation : OrbitalSeparationStatement.{u} := by
  intro F _ _ G Z ζ V T D hv J B E hE x _
  obtain ⟨p, j⟩ := x
  obtain ⟨f, hf⟩ := D.separate_part B E hE p j
  obtain ⟨X, hX, h⟩ := D.vary_basis B hv p f
  have hs := hE X hX
  obtain ⟨g, hg, he⟩ := h (insert ⟨p, j⟩ hs.toFinset)
  refine ⟨g, fun ⟨q, i⟩ hi => ?_⟩
  by_cases hy : (⟨q, i⟩ : Σ r, J r) ∈ insert ⟨p, j⟩ hs.toFinset
  · rw [he _ hy]
    by_cases hqp : q = p
    · subst q
      simp [hf i hi]
    · exact (ite_eq_right hqp).trans (ite_eq_right (fun hh => hqp (congrArg Sigma.fst hh))).symm
  · rw [Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at hy
    rw [ite_eq_right hy.1]
    exact D.vanishes_away q _ g ((of_not_not (fun hn => hy.2 ⟨hi, hn⟩)).mono_left hg)

end Langlands.Stabilization.Geometric
