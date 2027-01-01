import Langlands.Endoscopy.Cover.Levi.Embedding
import Langlands.Endoscopy.Cover.CoveredLGroupProof

/-! # The covered Levi embedding and its transport by a central cochain -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v r s a b

variable {Γ P : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {H : Type a} {G : Type b} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  {υ : Representation ℤ Γ P} {q : W →ₜ* Γ} {S : GroupExtension D E W}

namespace CoveredLGroup

variable (A : DualExtension υ q S) (t : TwoCocycle υ)

theorem val_inl_mul_lift (d : D) (w : W) :
    (inl A t d * lift A t w).val = S.inl d * A.splitting w := by
  rw [val_mul]
  change κ A (factor q t (S.rightHom (S.inl d)) _) * _ = _
  rw [S.rightHom_inl, factor_one, map_one, one_mul]
  rfl

theorem projection_inl_mul_lift (d : D) (w : W) :
    projection A t (inl A t d * lift A t w) = w := by
  change S.rightHom (inl A t d * lift A t w).val = w
  rw [val_inl_mul_lift, map_mul, S.rightHom_inl, one_mul, A.proj_split]

/-- The kernel coordinate relative to the ordinary splitting. -/
def dualCoord (x : CoveredLGroup A t) : D :=
  Function.invFun S.inl (x.val * (A.splitting (projection A t x))⁻¹)

theorem inl_dualCoord (x : CoveredLGroup A t) :
    S.inl (dualCoord A t x) = x.val * (A.splitting (projection A t x))⁻¹ := by
  have h : x.val * (A.splitting (projection A t x))⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, A.proj_split]
    exact mul_inv_cancel _
  obtain ⟨d, hd⟩ := h
  rw [dualCoord, ← hd, Function.leftInverse_invFun S.inl_injective d]

theorem continuous_dualCoord [IsTopologicalGroup E] : Continuous (dualCoord A t) := by
  apply A.exact.isClosedEmbedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def, inl_dualCoord]
  exact (continuous_val A t).mul (A.splitting.continuous.comp (continuous_projection A t)).inv

theorem dualCoord_inl_mul_lift (d : D) (w : W) :
    dualCoord A t (inl A t d * lift A t w) = d := by
  apply S.inl_injective
  rw [inl_dualCoord, val_inl_mul_lift, projection_inl_mul_lift, mul_inv_cancel_right]

theorem exists_inl_mul_lift (x : CoveredLGroup A t) :
    ∃ d w, inl A t d * lift A t w = x := by
  refine ⟨dualCoord A t x, projection A t x, CoveredLGroup.ext ?_⟩
  rw [val_inl_mul_lift, inl_dualCoord, inv_mul_cancel_right]

/-- Multiplication by a kernel element sees the ordinary action in every twist. -/
theorem lift_mul_inl_of (w : W) (d d' : D)
    (h : A.splitting w * S.inl d = S.inl d' * A.splitting w) :
    lift A t w * inl A t d = inl A t d' * lift A t w := by
  apply CoveredLGroup.ext
  rw [val_inl_mul_lift, val_mul]
  change κ A (factor q t _ (S.rightHom (S.inl d))) * _ = _
  rw [S.rightHom_inl, one_factor, map_one, one_mul]
  exact h

end CoveredLGroup

open CoveredLGroup

variable {A : DualExtension υ q S} {t : TwoCocycle υ}
  {T : GroupExtension H G W} {j : D →ₜ* H} {n : C(W, G)}

/-- Extend a section with the prescribed action and factor set to the whole twist. -/
theorem IsLeviSection.existsUnique_embedding [IsTopologicalGroup W] [IsTopologicalGroup E]
    [IsTopologicalGroup G] (hn : IsLeviSection A t T j n)
    (hT : TopologicalGroup.IsSES T.inl T.rightHom) :
    ∃! η, IsLeviEmbedding A t T j n η := by
  obtain ⟨hj, hp, ha, hf⟩ := hn
  let F (x : CoveredLGroup A t) := T.inl (j (dualCoord A t x)) * n (projection A t x)
  have hF (d : D) (w : W) : F (inl A t d * lift A t w) = T.inl (j d) * n w := by
    simp only [F, dualCoord_inl_mul_lift, projection_inl_mul_lift]
  have hmul (x y : CoveredLGroup A t) : F (x * y) = F x * F y := by
    obtain ⟨d, w, rfl⟩ := exists_inl_mul_lift A t x
    obtain ⟨k, v, rfl⟩ := exists_inl_mul_lift A t y
    let k' := S.conjAct (A.splitting w) k
    have hk : A.splitting w * S.inl k = S.inl k' * A.splitting w := by
      rw [show S.inl k' = _ from S.inl_conjAct_comm, inv_mul_cancel_right]
    have hprod : inl A t d * lift A t w * (inl A t k * lift A t v) =
        inl A t (d * k' * A.center (factor q t w v)) * lift A t (w * v) := by
      rw [mul_assoc, ← mul_assoc (lift A t w), lift_mul_inl_of A t w k k' hk,
        mul_assoc (inl A t k'), (law A t).2.2.2.2.1 w v]
      simp only [map_mul, mul_assoc]
    rw [hprod, hF, hF, hF, mul_assoc _ (n w), ← mul_assoc (n w), ha w k k' hk,
      mul_assoc (T.inl (j k')), hf]
    simp only [map_mul, mul_assoc]
  let η : CoveredLGroup A t →ₜ* G := ⟨MonoidHom.mk' F hmul,
    (hT.isClosedEmbedding.continuous.comp (j.continuous.comp (continuous_dualCoord A t))).mul
      (n.continuous.comp (continuous_projection A t))⟩
  have hη (d : D) (w : W) : η (inl A t d * lift A t w) = T.inl (j d) * n w := hF d w
  have hproj (x : CoveredLGroup A t) : T.rightHom (η x) = projection A t x := by
    change T.rightHom (T.inl _ * n _) = _
    rw [map_mul, T.rightHom_inl, one_mul, hp]
  refine ⟨η, ⟨?_, hproj, ?_, hη⟩, ?_⟩
  · intro x y hxy
    have hw := (hproj x).symm.trans ((congrArg T.rightHom hxy).trans (hproj y))
    obtain ⟨d, w, rfl⟩ := exists_inl_mul_lift A t x
    obtain ⟨k, v, rfl⟩ := exists_inl_mul_lift A t y
    rw [projection_inl_mul_lift, projection_inl_mul_lift] at hw
    subst v
    rw [hη, hη] at hxy
    rw [hj (T.inl_injective (mul_right_cancel hxy))]
  · intro d
    have h₁ : n 1 = 1 := by
      apply mul_right_cancel (b := n 1)
      simpa using hf 1 1
    have hl : lift A t 1 = 1 := CoveredLGroup.ext (map_one A.splitting)
    rw [← mul_one (inl A t d), ← hl, hη, h₁, mul_one]
  · intro η' hη'
    apply DFunLike.ext
    intro x
    obtain ⟨d, w, rfl⟩ := exists_inl_mul_lift A t x
    exact (hη'.2.2.2 d w).trans (hη d w).symm

variable {η : CoveredLGroup A t →ₜ* G}

theorem IsLeviEmbedding.map_lift (hη : IsLeviEmbedding A t T j n η) (w : W) :
    η (lift A t w) = n w := by
  simpa using hη.2.2.2 1 w

/-- Transport the embedding across the given gauge equivalence and read off
both section relations from the transported homomorphism. -/
theorem IsLeviEmbedding.transport [IsTopologicalGroup W] [IsTopologicalGroup E]
    (hη : IsLeviEmbedding A t T j n η) (hn : IsLeviSection A t T j n)
    {u : TwoCocycle υ} {c : C(W, AnalyticDual υ)} (e : CoveredLGroup A t ≃ₜ* CoveredLGroup A u)
    (hev : ∀ x, (e x).val = κ A (c (projection A t x)) * x.val)
    (hei : ∀ d, e (inl A t d) = inl A u d)
    {j' : D →ₜ* H} {n' : C(W, G)} (g : H)
    (hj' : ∀ d, j' d = g * j d * g⁻¹)
    (hn' : ∀ w, T.inl (j' (A.center (c w))) * n' w = T.inl g * n w * (T.inl g)⁻¹) :
    IsLeviSection A u T j' n' ∧
    ∀ η', IsLeviEmbedding A u T j' n' η' → ∀ x, η' (e x) = T.inl g * η x * (T.inl g)⁻¹ := by
  let f := (MulAut.conj (T.inl g)).toMonoidHom.comp (η.toMonoidHom.comp e.symm.toMonoidHom)
  have he (x : CoveredLGroup A t) : f (e x) = T.inl g * η x * (T.inl g)⁻¹ := by
    change T.inl g * η (e.symm (e x)) * (T.inl g)⁻¹ = _
    rw [e.symm_apply_apply]
  have hi (d : D) : f (inl A u d) = T.inl (j' d) := by
    rw [← hei, he, hη.2.2.1, hj', map_mul, map_mul, map_inv]
  have hl (w : W) : f (lift A u w) = n' w := by
    have h : e (lift A t w) = inl A u (A.center (c w)) * lift A u w := by
      apply CoveredLGroup.ext
      rw [hev, (law A t).2.2.2.1 w, val_inl_mul_lift]
      rfl
    have hw := he (lift A t w)
    rw [h, map_mul, hi, hη.map_lift] at hw
    exact mul_left_cancel (hw.trans (hn' w).symm)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d k h
    apply hn.1
    apply (MulAut.conj g).injective
    exact (hj' d).symm.trans (h.trans (hj' k))
  · intro w
    simpa only [map_mul, map_inv, T.rightHom_inl, inv_one, one_mul, mul_one, hn.2.1] using
      congrArg T.rightHom (hn' w)
  · intro w d k hk
    simpa only [map_mul, hi, hl] using congrArg f (lift_mul_inl_of A u w d k hk)
  · intro w v
    simpa only [map_mul, hi, hl] using congrArg f ((law A u).2.2.2.2.1 w v)
  · intro η' hη' x
    obtain ⟨d, w, h⟩ := exists_inl_mul_lift A u (e x)
    rw [← he, ← h, hη'.2.2.2, map_mul, hi, hl]

/-- The covered Levi embedding for a prescribed pinned section, with compatibility
under simultaneous change of central cocycle and conjugation. -/
theorem leviEmbedding : LeviEmbeddingStatement.{u,v,r,s,a,b} := by
  intro Γ P _ _ _ W _ _ _ D E _ _ _ _ _ _ H G _ _ _ _ _ _ υ q S A t T hT j n hn
  have h := hn.existsUnique_embedding hT
  refine ⟨h, ?_⟩
  intro u c hc
  obtain ⟨e, ⟨hev, hei, _⟩, _⟩ := (law A t).2.2.2.2.2 u c hc
  refine ⟨e, hev, ?_⟩
  intro j' n' g hj' hn'
  obtain ⟨η, hη, huniq⟩ := h
  obtain ⟨hs, hcomp⟩ := hη.transport hn e hev hei g hj' hn'
  refine ⟨hs, ?_⟩
  intro η₀ η' hη₀ hη'
  rw [huniq η₀ hη₀]
  exact hcomp η' hη'

end Langlands.Endoscopy.Cover
