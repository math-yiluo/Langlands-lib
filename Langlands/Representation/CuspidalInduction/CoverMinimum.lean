import Langlands.Representation.CuspidalInduction.CoverSection

/-! Closedness and attainment in the existence part of Lemma A.3. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
variable {G E T V : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [AddCommGroup V] [Module κ V] [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)

/-- Every subgroup at the limit fits in a single nearby subgroup, uniformly
in the point. This preserves multiplicativity of the restricted sections. -/
theorem rep_cover (r : ℝ≥0) : ∀ᶠ s in 𝓝 r, ∀ x, ∃ y, D.K x r ≤ D.K y s := by
  classical
  let C := (fun x => D.K x r) '' D.alcove
  let _ := (D.finite r).fintype
  let rep : C → T := fun c => c.property.choose
  have every : ∀ᶠ s in 𝓝 r, ∀ c : C, D.K (rep c) r ≤ D.K (rep c) s := by
    apply eventually_all.mpr
    intro c
    have ht : Tendsto (fun t : ℝ≥0 => (rep c,t)) (𝓝 r) (𝓝 (rep c,r)) :=
      (continuous_const.prodMk continuous_id).tendsto r
    exact (ht.eventually (D.nearby (rep c,r))).mono fun _ h => h.1
  filter_upwards [every] with s sub
  intro x
  obtain ⟨g,hg⟩ := D.meets x
  let c : C := ⟨D.K (g • x) r,g • x,hg,rfl⟩
  have he : D.K (g • x) r = D.K (rep c) r := c.property.choose_spec.2.symm
  refine ⟨g⁻¹ • rep c,?_⟩
  have h : D.K (g • x) r ≤ D.K (rep c) s := he.le.trans (sub c)
  have hm := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) h
  rwa [← D.conjugates,← D.conjugates,inv_smul_smul] at hm

def levels (q : E →* G) (π : Representation κ E V) : Set ℝ≥0 :=
  {s | ∃ x, Hit q π (fun z => D.K z s) x}

variable {D} {q : E →* G} {π : Representation κ E V}

theorem least (onto : Function.Surjective q) (hne : (levels D q π).Nonempty) :
    IsLeast (levels D q π) (sInf (levels D q π)) := by
  let _ := isCompact_iff_compactSpace.mp D.closed
  let S := {p : D.alcove × ℝ≥0 | Hit q π (fun z => D.K z p.2) p.1.val}
  have hc : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro p hp
    have ht : Tendsto (fun b : D.alcove × ℝ≥0 => (b.1.val,b.2)) (𝓝 p) (𝓝 (p.1.val,p.2)) :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto p
    filter_upwards [ht.eventually (D.nearby (p.1.val,p.2)),
      (continuous_snd.tendsto p).eventually (rep_cover D p.2)] with b sub cov
    intro hb
    exact hp (Hit.of_cover (show Hit q π (fun z => D.K z b.2) b.1.val from hb) cov sub.1)
  have e : Prod.snd '' S = levels D q π := by
    ext s
    constructor
    · rintro ⟨⟨x,t⟩,hit,rfl⟩
      exact ⟨x.val,hit⟩
    · rintro ⟨x,hx⟩
      obtain ⟨g,c,eg⟩ := D.encounters x
      obtain ⟨a,rfl⟩ := onto g
      refine ⟨(c,s),?_,rfl⟩
      change Hit q π (fun z => D.K z s) c.val
      rw [← eg]
      exact Hit.move hx a (D.conj (q a) x s)
  have closed : IsClosed (levels D q π) := e ▸ isClosedMap_snd_of_compactSpace S hc
  exact closed.isLeast_csInf hne ⟨0,fun _ _ => bot_le⟩

end CuspidalInduction.Cover
