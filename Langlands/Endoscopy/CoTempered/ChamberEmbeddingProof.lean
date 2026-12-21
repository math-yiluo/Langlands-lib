import Langlands.Endoscopy.CoTempered.ChamberEmbedding
import Langlands.Representation.Aubert.General.InductionEmbeddings

/-! # Descent of the image inclusions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Aubert.General GenericIntertwining

universe g r m n

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
  (R : Reflection O) (π : SmoothRep.{0,g,m} ℂ L) (σ : SmoothRep.{0,g,n} ℂ R.fine.M)
  (i : ((Reflection.outer O).ind π.representation).IntertwiningMap (R.inner.ind σ.representation))

private theorem injective_inside (hi : Function.Injective i)
    (j : π.representation.IntertwiningMap (R.fine.inside σ).representation)
    (hj : ∀ f x, (i f).1.1 x = (j (f.1.1 x)).1.1 1) : Function.Injective j := by
  let S := j.ker
  have hs : IsSmooth S.toRepresentation := by
    intro v
    obtain ⟨K, hK⟩ := π.isSmooth v.val
    exact ⟨K, fun k => Subtype.ext (hK k)⟩
  let B := SmoothRep.of S.toRepresentation hs
  let inc : B.representation.IntertwiningMap π.representation :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' _ := rfl }
  apply (injective_iff_map_eq_zero j).mpr
  intro v hv
  obtain ⟨f,hf⟩ := normalizedInduction_eval_surjective O.split O.closedRadical O.continuous B
    (⟨v,hv⟩ : S.toSubmodule)
  let F : (Reflection.outer O).sections π.representation :=
    normalizedInductionMap O.split O.closedRadical (A := B) (B := π) inc f
  have he : F.1.1 1 = v := congrArg Subtype.val hf
  have hz : F = 0 := by
    apply hi
    rw [map_zero]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (i F).1.1 x = 0
    rw [hj, show j (F.1.1 x) = 0 from (f.1.1 x).property]
    rfl
  rw [← he, hz]
  rfl

private theorem determine (j : π.representation.IntertwiningMap (R.fine.inside σ).representation)
    (v : π) (l : L) : (j v).1.1 l = (j (π.representation l v)).1.1 1 := by
  rw [Representation.IntertwiningMap.isIntertwining]
  change _ = (j v).1.1 (1 * l)
  rw [one_mul]

variable [SecondCountableTopology G]

set_option maxHeartbeats 1000000 in
private theorem descend (hi : Function.Injective i)
    (i' : ((Reflection.outer O).ind (R.onOuter.act π.representation)).IntertwiningMap
      (R.inner.ind (R.onInner.act σ.representation)))
    (same : ∀ f h, f.1.1 1 = h.1.1 1 → (i f).1.1 1 = (i' h).1.1 1) :
    ∃ j : π.representation.IntertwiningMap (R.fine.inside σ).representation,
      Function.Injective j ∧ (∀ f x, (i f).1.1 x = (j (f.1.1 x)).1.1 1) ∧
      (∀ h x, (i' h).1.1 x = (j (h.1.1 x)).1.1 1) := by
  let ev : (Reflection.outer O).sections π.representation →ₗ[ℂ] π :=
    ⟨⟨fun f => f.1.1 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hsur : Function.Surjective ev :=
    normalizedInduction_eval_surjective O.split O.closedRadical O.continuous π
  obtain ⟨s,hs⟩ := ev.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have hv (v : π) : (s v).1.1 1 = v := LinearMap.congr_fun hs v
  let A : π →ₗ[ℂ] σ :=
    { toFun := fun v => (i (s v)).1.1 1
      map_add' := by intros; rw [map_add, map_add]; rfl
      map_smul' := by intros; rw [map_smul, map_smul]; rfl }
  have left (f) (x : G) : (i f).1.1 x = A (f.1.1 x) := by
    have aux (u) : (i u).1.1 1 = A (u.1.1 1) := by
      have h := same (u - s (u.1.1 1)) 0 (by
        change u.1.1 1 - (s (u.1.1 1)).1.1 1 = 0
        rw [hv, sub_self])
      rw [map_sub, map_zero] at h
      exact sub_eq_zero.mp h
    have h := aux (((Reflection.outer O).ind π.representation) x f)
    rw [Representation.IntertwiningMap.isIntertwining] at h
    change (i f).1.1 (1 * x) = A (f.1.1 (1 * x)) at h
    rwa [one_mul] at h
  let J := (R.fine.slice σ 1).comp (i.toLinearMap.comp s)
  have hJ (v : π) (l : L) : (J v).1.1 l = A (π.representation l v) := by
    change (O.half l)⁻¹ • (i (s v)).1.1 ((l : G) * 1) = _
    rw [left]
    have h := normalizedInductionFunctor_covariant O.split O.closedRadical π (s v)
      ⟨l,O.split.levi_le l.property⟩ 1
    rw [O.split.projection_levi] at h
    change (s v).1.1 ((l : G) * 1) = (O.half l).val • π.representation l ((s v).1.1 1) at h
    rw [h, hv, map_smul]
    exact inv_smul_smul (O.half l) _
  let j : π.representation.IntertwiningMap (R.fine.inside σ).representation :=
    { toLinearMap := J
      isIntertwining' := by
        intro l
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        apply Subtype.ext
        funext y
        change (J (π.representation l v)).1.1 y = (J v).1.1 (y * l)
        rw [hJ, hJ, map_mul]
        rfl }
  have he (v : π) : (j v).1.1 1 = A v := by
    change (J v).1.1 1 = _
    rw [hJ, map_one]
    rfl
  have hl (f) (x : G) : (i f).1.1 x = (j (f.1.1 x)).1.1 1 := (left f x).trans (he _).symm
  refine ⟨j, injective_inside R π σ i hi j hl, hl, ?_⟩
  intro h x
  have aux (u) : (i' u).1.1 1 = A (u.1.1 1) := (same (s (u.1.1 1)) u (hv _)).symm
  have he' := aux (((Reflection.outer O).ind (R.onOuter.act π.representation)) x h)
  rw [Representation.IntertwiningMap.isIntertwining] at he'
  change (i' h).1.1 (1 * x) = A (h.1.1 (1 * x)) at he'
  rw [one_mul] at he'
  exact he'.trans (he _).symm

set_option maxHeartbeats 1500000 in
theorem chamberEmbedding : ChamberEmbeddingStatement.{g,r,m,n} := by
  intro G _ _ _ _ _ P L N O R F π σ source target source₀ target₀
  constructor
  · intro same
    let i := source₀.toIntertwiningMap.comp (F.left.includeImage.comp source.symm.toIntertwiningMap)
    let i' := target₀.toIntertwiningMap.comp (F.right.includeImage.comp target.symm.toIntertwiningMap)
    have hi : Function.Injective i :=
      source₀.toLinearEquiv.injective.comp (F.left.injective.comp source.symm.toLinearEquiv.injective)
    have eq (f) (h) (e : f.1.1 1 = h.1.1 1) : (i f).1.1 1 = (i' h).1.1 1 := by
      apply same (source.symm f) (target.symm h)
      rwa [Representation.Equiv.apply_symm_apply, Representation.Equiv.apply_symm_apply]
    obtain ⟨j, hj, hl, hr⟩ := descend R π σ i hi i' eq
    have hleft (f) (x : G) :
        (source₀ (F.left.includeImage f)).1.1 x = (j ((source f).1.1 x)).1.1 1 := by
      have h := hl (source f) x
      change (source₀ (F.left.includeImage (source.symm (source f)))).1.1 x = _ at h
      rwa [Representation.Equiv.symm_apply_apply] at h
    refine ⟨j, ⟨hj, hleft, ?_⟩, ?_⟩
    · intro f x
      have h := hr (target f) x
      change (target₀ (F.right.includeImage (target.symm (target f)))).1.1 x = _ at h
      rwa [Representation.Equiv.symm_apply_apply] at h
    · rintro j' ⟨_, hl', _⟩
      have he (v : π) : (j' v).1.1 1 = (j v).1.1 1 := by
        obtain ⟨f, hf⟩ := normalizedInduction_eval_surjective O.split O.closedRadical O.continuous π v
        have h : (source (source.symm f)).1.1 1 = v :=
          (congrArg (fun u : (Reflection.outer O).sections π.representation => u.1.1 1)
            (source.apply_symm_apply f)).trans hf
        rw [← h]
        exact (hl' (source.symm f) 1).symm.trans (hleft (source.symm f) 1)
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      apply Subtype.ext
      funext l
      exact (determine R π σ j' v l).trans ((he _).trans (determine R π σ j v l).symm)
  · rintro ⟨j, ⟨_, hl, hr⟩, _⟩ f h e
    rw [hl, hr, e]

end Langlands.Endoscopy.CoTempered.MainDiagram
