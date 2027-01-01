import Langlands.Representation.Aubert.Connected.CellChart
import Langlands.Representation.Aubert.General.StandardLeviJacquetFiniteLength

/-! # Transitivity of open-cell maps in Levi coordinates -/

noncomputable section
open CategoryTheory
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
universe u v

namespace Langlands.Aubert.General.CellChart
open SmoothRep FaceStage

variable {G B Z Z' : Type u}
  [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [Group B] [TopologicalSpace B] [LocallyCompactSpace B] [NonarchimedeanGroup B]
  [Group Z] [TopologicalSpace Z] [Group Z'] [TopologicalSpace Z']
  (D : CellChart G Z) (K : CellChart G B) (J : CellChart B Z')

/-- Compatible levels for a direct chart and the outer and inner charts. The last
condition tests the support of the direct section along the outer Levi. -/
structure StageLevel (L : OpenSubgroup G) (H : OpenSubgroup B) : Prop where
  compact : IsCompact (L : Set G)
  inner_compact : IsCompact (H : Set B)
  direct : IsOppositeCellLevel D.P D.U L
  outer : IsOppositeCellLevel K.P K.U L
  inner : IsOppositeCellLevel J.P J.U H
  incl : ∀ m ∈ H, (K.b m : G) ∈ L
  support : ∀ m : B, (∃ p : D.P, ∃ k : L, (K.b m : G) = (p : G) * (k : G)) →
    ∃ p : J.P, ∃ k : H, m = (p : B) * (k : B)

/-- The scalar in the normalized induction-in-stages formula. -/
abbrev factor (m : B) : ℂ :=
  ((HaarModulus.closedHalfCharacter K.N K.hN K.P K.d.le_normalizer
    (sectionHom K.d K.b m) : ℂˣ) : ℂ)⁻¹

omit [LocallyCompactSpace B] in
theorem factor_eq_one (H : OpenSubgroup B) (hH : IsCompact (H : Set B))
    (m : B) (hm : m ∈ H) : K.factor m = 1 := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hs : Continuous (sectionHom K.d K.b) :=
    (continuous_subtype_val.comp K.b.continuous).subtype_mk _
  have he := closedHalfCharacter_eq_one_of_compact K.N K.P K.hN K.d.le_normalizer
    ((sectionHom K.d K.b).comp H.toSubgroup.subtype) (hs.comp continuous_subtype_val) ⟨m, hm⟩
  change HaarModulus.closedHalfCharacter K.N K.hN K.P K.d.le_normalizer
    (sectionHom K.d K.b m) = 1 at he
  unfold factor
  rw [he, Units.val_one, inv_one]

variable (e : Z' ≃ₜ* Z)
  (α : D.ind.{u,v} ≅ pullbackFunctor e ⋙ J.ind.{u,v} ⋙ K.ind.{u,v})
  (β : D.res.{u,v} ⋙ pullbackFunctor e ≅ K.res.{u,v} ⋙ J.res.{u,v})

/-- Specification on the maps of induction in stages. -/
def IsStageInd : Prop := ∀ (A : SmoothRep.{0,u,max u v} ℂ Z) (f : D.ind.{u,v}.obj A)
    (g : G) (m : B),
  J.value.{u,v} (pullback e A) (K.value.{u,v} (J.ind.{u,v}.obj (pullback e A))
    (SmoothRep.hom (α.hom.app A) f) g) m = K.factor m • D.value.{u,v} A f ((K.b m : G) * g)

/-- Specification on the maps of Jacquet restriction in stages. -/
def IsStageRes : Prop := ∀ (X : SmoothRep.{0,u,max u v} ℂ G) (x : X),
  SmoothRep.hom (β.hom.app X) (D.proj.{u,v} X x) =
    J.proj.{u,v} (K.res.{u,v}.obj X) (K.proj.{u,v} X x)

variable {D K J e α β}

theorem stage_sections (hP : D.P ≤ K.P) (hα : IsStageInd D K J e α)
    {L : OpenSubgroup G} {H : OpenSubgroup B} (h : StageLevel D K J L H)
    (A : SmoothRep.{0,u,max u v} ℂ Z) (t : A) (f : D.ind.{u,v}.obj A)
    (hf : D.IsSection.{u,v} L A t f) :
    let F := SmoothRep.hom (α.hom.app A) f
    let Y := J.ind.{u,v}.obj (pullback e A)
    let s := K.value.{u,v} Y F 1
    J.IsSection.{u,v} H (pullback e A) t s ∧ K.IsSection.{u,v} L Y s F := by
  intro F Y s
  constructor
  · constructor
    · intro m hm
      dsimp only [s, Y, F]
      rw [hα, mul_one, K.factor_eq_one H h.inner_compact m hm, one_smul]
      exact hf.1 _ (h.incl m hm)
    · intro m hm
      dsimp only [s, Y, F]
      rw [hα, mul_one, hf.2 _ (fun he => hm (h.support m he)), smul_zero]
      rfl
  · constructor
    · intro x hx
      apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
      intro m
      change J.value.{u,v} (pullback e A) (K.value.{u,v} Y F x) m =
        J.value.{u,v} (pullback e A) s m
      dsimp only [s, Y, F]
      rw [hα, hα, D.value_mul L A t f hf _ _ hx, mul_one]
    · intro y hy
      apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
      intro m
      change J.value.{u,v} (pullback e A) (K.value.{u,v} Y F y) m = 0
      dsimp only [Y, F]
      rw [hα, hf.2, smul_zero]
      · rfl
      rintro ⟨p, k, he⟩
      apply hy
      refine ⟨(sectionHom K.d K.b m)⁻¹ * ⟨p, hP p.property⟩, k, ?_⟩
      change y = ((K.b m : G)⁻¹ * (p : G)) * (k : G)
      rw [mul_assoc, ← he, inv_mul_cancel_left]

private theorem stage_res_smul (hβ : IsStageRes D K J e β)
    (X : SmoothRep.{0,u,max u v} ℂ G) (x : X) (c : ℂ) :
    SmoothRep.hom (β.hom.app X) (c • D.proj.{u,v} X x) =
      c • J.proj.{u,v} (K.res.{u,v}.obj X) (K.proj.{u,v} X x) := by
  exact (map_smul (SmoothRep.hom (β.hom.app X)) c (D.proj.{u,v} X x)).trans
    (congrArg (c • ·) (hβ X x))

private theorem volume_cancel (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b / c * (b⁻¹ * a⁻¹) = c⁻¹ := by
  rw [← mul_inv_rev, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (mul_ne_zero ha hb), one_mul]

/-- Direct versus iterated unit, evaluated at a single vector and a single pair
of compatible levels on which the direct section exists. -/
theorem stage_unit_apply (hP : D.P ≤ K.P) (hα : IsStageInd D K J e α)
    (hβ : IsStageRes D K J e β) {L : OpenSubgroup G} {H : OpenSubgroup B}
    (h : StageLevel D K J L H) (A : SmoothRep.{0,u,max u v} ℂ Z)
    (t : A) (f : D.ind.{u,v}.obj A) (hf : D.IsSection.{u,v} L A t f) :
    SmoothRep.hom (J.res.{u,v}.map (K.res.{u,v}.map (α.hom.app A)))
      (SmoothRep.hom (β.hom.app (D.ind.{u,v}.obj A)) (SmoothRep.hom (D.unit.{u,v}.app A) t)) =
      (K.volume L * J.volume H / D.volume L) •
        SmoothRep.hom (J.res.{u,v}.map (K.unit.{u,v}.app (J.ind.{u,v}.obj (pullback e A))))
          (SmoothRep.hom (J.unit.{u,v}.app (pullback e A)) t) := by
  obtain ⟨hi, ho⟩ := stage_sections hP hα h A t f hf
  let F := SmoothRep.hom (α.hom.app A) f
  let Y := J.ind.{u,v}.obj (pullback e A)
  let s := K.value.{u,v} Y F 1
  rw [D.unit_apply L h.compact h.direct A t f hf, stage_res_smul hβ]
  rw [map_smul, J.proj_map, K.proj_map]
  rw [J.unit_apply H h.inner_compact h.inner _ t s hi, map_smul]
  erw [J.proj_map (K.unit.{u,v}.app Y) s]
  rw [K.unit_apply L h.compact h.outer Y s F ho, map_smul]
  rw [smul_smul (J.volume H)⁻¹, smul_smul, volume_cancel _ _ _
    (K.volume_ne_zero L h.compact) (J.volume_ne_zero H h.inner_compact)]
  rfl

/-- A common volume ratio on cofinally many compatible levels gives a morphism
identity valid on all inducing objects. -/
theorem stage_unit (hP : D.P ≤ K.P) (hα : IsStageInd D K J e α)
    (hβ : IsStageRes D K J e β) (c : ℂ)
    (levels : ∀ W : OpenSubgroup G, ∃ L : OpenSubgroup G, ∃ H : OpenSubgroup B,
      L ≤ W ∧ StageLevel D K J L H ∧ K.volume L * J.volume H / D.volume L = c)
    (A : SmoothRep.{0,u,max u v} ℂ Z) :
    (pullbackFunctor e).map (D.unit.{u,v}.app A) ≫ β.hom.app (D.ind.{u,v}.obj A) ≫
      J.res.{u,v}.map (K.res.{u,v}.map (α.hom.app A)) =
    c • (J.unit.{u,v}.app (pullback e A) ≫
      J.res.{u,v}.map (K.unit.{u,v}.app (J.ind.{u,v}.obj (pullback e A)))) := by
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro t
  obtain ⟨W, hW⟩ := D.exists_isSection.{u,v} A t
  obtain ⟨L, H, hL, h, hc⟩ := levels W
  obtain ⟨f, hf⟩ := hW L h.compact hL
  rw [← hc]
  exact stage_unit_apply hP hα hβ h A t f hf

end Langlands.Aubert.General.CellChart
