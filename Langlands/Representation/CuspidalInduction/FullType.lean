import Langlands.Representation.CuspidalInduction.Induction

/-! A full point stabilizer detects the individual irreducible representation.
Here H can be any open inducing subgroup. This differs from the compact subgroup
of H, where the classification must be up to an unramified twist. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {Y : Type w} [AddCommGroup Y] [Module κ Y] {σ : Representation κ G Y}

theorem fixed_translate_equiv (e : π.Equiv σ) (H : Subgroup G) (v : V)
    (h : v ∈ fixedVectors π H) : e v ∈ fixedVectors σ H := by
  intro g
  have hg : π g.val v = v := h g
  change σ g.val (e v) = e v
  exact (Representation.IntertwiningMap.isIntertwining π σ e.toIntertwiningMap g.val v).symm.trans (congrArg e hg)

theorem occurs_of_equiv (e : π.Equiv σ) {H : Subgroup G} (h : Occurs π H) :
    Occurs σ H := by
  obtain ⟨v,hv,hfix⟩ := h
  exact ⟨e v,e.toLinearEquiv.map_ne_zero_iff.mpr hv,fixed_translate_equiv e H v hfix⟩

theorem depth_preserved (e : π.Equiv σ) {X : Type z} (K : X → ℝ≥0 → Subgroup G) :
    depth π K = depth σ K := by
  have eq : depths π K = depths σ K := by
    ext s
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,occurs_of_equiv e hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,occurs_of_equiv e.symm hx⟩
  exact congrArg sInf eq

variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem full_type (hp : π.IsIrreducible) (hs : σ.IsIrreducible)
    {H : Subgroup G} (ho : IsOpen (H : Set G))
    (W : Subrepresentation (π.comp H.subtype)) (hn : W.toSubmodule ≠ ⊥)
    (hw : IsSmooth W.toRepresentation)
    (h : Function.Bijective (inducedInclusion π H ho W)) :
    (∃ f : W.toRepresentation.IntertwiningMap (σ.comp H.subtype), f ≠ 0) ↔
      Nonempty (π.Equiv σ) := by
  let _ : π.IsIrreducible := hp
  let _ : σ.IsIrreducible := hs
  constructor
  · rintro ⟨f,hf⟩
    let e := (inducedInclusion π H ho W).ofBijective h
    let S := cosetSum H ho σ W.toRepresentation f
    let T := S.comp e.symm.toIntertwiningMap
    have ht : T ≠ 0 := by
      intro h0
      apply hf
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      let y := unitMap H ho W.toRepresentation hw v
      have he : S y = f v := cosetSum_comp_unitMap H ho σ W.toRepresentation hw f v
      have eq : T (e y) = S y := by
        change S (e.symm (e y)) = S y
        rw [e.symm_apply_apply]
      change f v = 0
      rw [← he,← eq,h0]
      rfl
    exact ⟨T.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right ht)⟩
  · rintro ⟨e⟩
    let f := (resIntertwining H σ e.toIntertwiningMap).comp (inclusion π H W)
    refine ⟨f,?_⟩
    intro hf
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have h0 : f ⟨v,hv⟩ = 0 := by rw [hf]; rfl
    exact (e.toLinearEquiv.map_ne_zero_iff.mpr hv0) h0

end CuspidalInduction
