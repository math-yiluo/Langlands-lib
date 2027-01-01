import Langlands.Representation.Aubert.Connected.CellChart

/-! # Conjugation of open-cell maps -/

noncomputable section
open CategoryTheory
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
universe u v

namespace Langlands.Aubert.General.CellChart
open SmoothRep

variable {G Z Z' : Type u}
  [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [Group Z] [TopologicalSpace Z] [Group Z'] [TopologicalSpace Z']
  (D : CellChart G Z) (J : CellChart G Z') (n : G)

/-- Compact open cell levels on the source and target related by conjugation. -/
structure ConjLevel (L H : OpenSubgroup G) : Prop where
  compact : IsCompact (L : Set G)
  target_compact : IsCompact (H : Set G)
  source : IsOppositeCellLevel D.P D.U L
  target : IsOppositeCellLevel J.P J.U H
  mem : ∀ g : G, MulAut.conj n g ∈ L ↔ g ∈ H

variable (e : Z' ≃ₜ* Z)
  (α : D.ind.{u,v} ≅ pullbackFunctor e ⋙ J.ind.{u,v})
  (β : J.res.{u,v} ≅ D.res.{u,v} ⋙ pullbackFunctor e)

/-- Left translation formula for conjugation of induction. -/
def IsConjInd : Prop := ∀ (A : SmoothRep.{0,u,max u v} ℂ Z) (f : D.ind.{u,v}.obj A)
    (g : G), J.value.{u,v} (pullback e A) (SmoothRep.hom (α.hom.app A) f) g =
      D.value.{u,v} A f (n * g)

/-- Action on representatives for conjugation of Jacquet restriction. -/
def IsConjRes : Prop := ∀ (X : SmoothRep.{0,u,max u v} ℂ G) (x : X),
  SmoothRep.hom (β.hom.app X) (J.proj.{u,v} X x) =
    D.proj.{u,v} X (X.representation n x)

variable {D J n e α β}

theorem conj_section (hP : ∀ g : G, MulAut.conj n g ∈ D.P → g ∈ J.P)
    (hα : IsConjInd D J n e α) {L H : OpenSubgroup G} (h : ConjLevel D J n L H)
    (A : SmoothRep.{0,u,max u v} ℂ Z) (t : A) (f : D.ind.{u,v}.obj A)
    (hf : D.IsSection.{u,v} L A t f) :
    J.IsSection.{u,v} H (pullback e A) t
      ((J.ind.{u,v}.obj (pullback e A)).representation n⁻¹ (SmoothRep.hom (α.hom.app A) f)) := by
  let X := J.ind.{u,v}.obj (pullback e A)
  let F := SmoothRep.hom (α.hom.app A) f
  have he (g : G) : J.value.{u,v} (pullback e A) (X.representation n⁻¹ F) g =
      D.value.{u,v} A f (MulAut.conj n g) := by
    change J.value.{u,v} (pullback e A) F (g * n⁻¹) = D.value.{u,v} A f (n * g * n⁻¹)
    rw [mul_assoc]
    exact hα A f _
  constructor
  · intro g hg
    exact (he g).trans (hf.1 _ ((h.mem g).mpr hg))
  · intro g hg
    refine (he g).trans (hf.2 _ ?_)
    rintro ⟨p, k, hpk⟩
    let a := MulAut.conj n
    have hp : a.symm p ∈ J.P := hP _ (by change a (a.symm p) ∈ D.P; simp)
    have hk : a.symm k ∈ H := (h.mem _).mp (by change a (a.symm k) ∈ L; simp)
    apply hg
    refine ⟨⟨_, hp⟩, ⟨_, hk⟩, ?_⟩
    change g = a.symm p * a.symm k
    rw [← map_mul, ← hpk]
    exact (a.symm_apply_apply g).symm

private theorem conj_res_translate (hβ : IsConjRes D J n e β)
    (X : SmoothRep.{0,u,max u v} ℂ G) (x : X) :
    SmoothRep.hom (β.hom.app X) (J.proj.{u,v} X (X.representation n⁻¹ x)) =
      D.proj.{u,v} X x := by
  rw [hβ, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Comparison at a single conjugate pair of levels. The contribution from
right translation of the new section cancels against the action in `β`. -/
theorem conj_unit_apply (hP : ∀ g : G, MulAut.conj n g ∈ D.P → g ∈ J.P)
    (hα : IsConjInd D J n e α) (hβ : IsConjRes D J n e β)
    {L H : OpenSubgroup G} (h : ConjLevel D J n L H)
    (A : SmoothRep.{0,u,max u v} ℂ Z) (t : A) (f : D.ind.{u,v}.obj A)
    (hf : D.IsSection.{u,v} L A t f) :
    SmoothRep.hom (D.res.{u,v}.map (α.hom.app A)) (SmoothRep.hom (D.unit.{u,v}.app A) t) =
      (J.volume H / D.volume L) •
        SmoothRep.hom (β.hom.app (J.ind.{u,v}.obj (pullback e A)))
          (SmoothRep.hom (J.unit.{u,v}.app (pullback e A)) t) := by
  have hF := conj_section hP hα h A t f hf
  rw [D.unit_apply L h.compact h.source A t f hf, map_smul, D.proj_map]
  rw [J.unit_apply H h.target_compact h.target (pullback e A) t _ hF, map_smul, conj_res_translate hβ]
  rw [smul_smul, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (J.volume_ne_zero H h.target_compact), one_mul]
  rfl

/-- Comparison on all smooth objects for a fixed ratio of conjugate volumes. -/
theorem conj_unit (hP : ∀ g : G, MulAut.conj n g ∈ D.P → g ∈ J.P)
    (hα : IsConjInd D J n e α) (hβ : IsConjRes D J n e β) (c : ℂ)
    (levels : ∀ W : OpenSubgroup G, ∃ L H : OpenSubgroup G,
      L ≤ W ∧ ConjLevel D J n L H ∧ J.volume H / D.volume L = c)
    (A : SmoothRep.{0,u,max u v} ℂ Z) :
    (pullbackFunctor e).map (D.unit.{u,v}.app A ≫ D.res.{u,v}.map (α.hom.app A)) =
      c • (J.unit.{u,v}.app (pullback e A) ≫ β.hom.app (J.ind.{u,v}.obj (pullback e A))) := by
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro t
  obtain ⟨W, hW⟩ := D.exists_isSection.{u,v} A t
  obtain ⟨L, H, hL, h, hc⟩ := levels W
  obtain ⟨f, hf⟩ := hW L h.compact hL
  rw [← hc]
  exact conj_unit_apply hP hα hβ h A t f hf

end Langlands.Aubert.General.CellChart
