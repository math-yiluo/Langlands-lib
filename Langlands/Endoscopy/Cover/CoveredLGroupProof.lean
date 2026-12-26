import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.Cover.TorusProof

/-! # Exactness of the covered L-group and change of central cocycle -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v r s

namespace CoveredLGroup

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {S : GroupExtension D E W}
  (A : DualExtension ρ q S) (t : TwoCocycle ρ)

theorem continuous_κ : Continuous (κ A) :=
  A.exact.isClosedEmbedding.continuous.comp A.center.continuous

theorem continuous_factor : Continuous (fun x : W × W => factor q t x.1 x.2) := by
  have h : Continuous (lCocycle t) :=
    (((TwoCocycle.rep ρ t).property.1).comp (AnalyticDual.character ρ).symm).continuous
  exact h.comp ((q.continuous.comp continuous_fst).prodMk (q.continuous.comp continuous_snd))

theorem continuous_val : Continuous (val : CoveredLGroup A t → E) := continuous_induced_dom

theorem continuous_projection : Continuous (projection A t) :=
  A.exact.isOpenQuotientMap.continuous.comp (continuous_val A t)

/-- The maps in the extension have the same underlying continuous functions. -/
theorem isSES : TopologicalGroup.IsSES (inl A t) (projection A t) where
  isClosedEmbedding := (forget A t).symm.isClosedEmbedding.comp A.exact.isClosedEmbedding
  isOpenQuotientMap := A.exact.isOpenQuotientMap.comp (forget A t).isOpenQuotientMap
  mulExact := by
    apply MonoidHom.mulExact_iff.mpr
    ext x
    change S.rightHom x.val = 1 ↔ ∃ d, inl A t d = x
    rw [← MonoidHom.mem_ker, ← S.range_inl_eq_ker_rightHom]
    exact ⟨fun ⟨d,h⟩ => ⟨d,CoveredLGroup.ext h⟩,fun ⟨d,h⟩ => ⟨d,congrArg val h⟩⟩

variable [IsTopologicalGroup E]

/-- Continuity of the new operations follows directly from local constancy
of the central cocycle and the ordinary L-group topology. -/
theorem topologicalGroup [IsTopologicalGroup W] : IsTopologicalGroup (CoveredLGroup A t) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have h := continuous_projection A t
    exact ((continuous_κ A).comp ((continuous_factor (q := q) t).comp
      ((h.comp continuous_fst).prodMk (h.comp continuous_snd)))).mul
      (((continuous_val A t).comp continuous_fst).mul ((continuous_val A t).comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have h := continuous_projection A t
    exact ((continuous_κ A).comp ((continuous_factor (q := q) t).comp (h.inv.prodMk h))).inv.mul
      (continuous_val A t).inv

variable (u : TwoCocycle ρ) (c : C(W, AnalyticDual ρ))

/-- Translate each fibre by the cochain evaluated at its base point. -/
def transition (h : IsTransition q t u c) : CoveredLGroup A t ≃ₜ* CoveredLGroup A u where
  toFun x := ⟨κ A (c (S.rightHom x.val)) * x.val⟩
  invFun x := ⟨(κ A (c (S.rightHom x.val)))⁻¹ * x.val⟩
  left_inv x := by apply CoveredLGroup.ext; simp
  right_inv x := by apply CoveredLGroup.ext; simp
  continuous_toFun := continuous_induced_rng.mpr
    (((continuous_κ A).comp (c.continuous.comp (continuous_projection A t))).mul (continuous_val A t))
  continuous_invFun := continuous_induced_rng.mpr
    (((continuous_κ A).comp (c.continuous.comp (continuous_projection A u))).inv.mul (continuous_val A u))
  map_mul' x y := by
    apply CoveredLGroup.ext
    have hc (a : E) (z : AnalyticDual ρ) : a * κ A z = κ A (q (S.rightHom a) • z) * a :=
      A.action a z
    simp only [val_mul, map_mul, proj_κ, one_mul, mul_assoc]
    rw [← mul_assoc x.val, hc, ← mul_assoc, ← map_mul, h, map_mul, map_mul]
    simp only [mul_assoc]

/-- Factor set, exactness and all change-of-cochain maps of a twist. -/
theorem law [IsTopologicalGroup W] : Law A t := by
  refine ⟨topologicalGroup A t, isSES A t, (forget A t).symm.continuous.comp A.splitting.continuous,
    A.proj_split, ?_, ?_⟩
  · intro w v
    apply CoveredLGroup.ext
    simp only [val_mul, lift, inl, MonoidHom.coe_mk, OneHom.coe_mk, A.proj_split,
      S.rightHom_inl, factor_one, map_one, one_mul, map_mul]
    rfl
  intro u c h
  let e := transition A t u c h
  have h1 : κ A (c 1) = 1 := by
    have he := congrArg val (map_one e)
    change κ A (c (S.rightHom 1)) * 1 = 1 at he
    simpa only [map_one, mul_one] using he
  refine ⟨e, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro d
    apply CoveredLGroup.ext
    change κ A (c (S.rightHom (S.inl d))) * S.inl d = S.inl d
    rw [S.rightHom_inl, h1, one_mul]
  · intro x
    change S.rightHom (κ A (c (S.rightHom x.val)) * x.val) = _
    rw [map_mul,proj_κ,one_mul]; rfl
  · intro g hg
    exact DFunLike.ext _ _ fun x => CoveredLGroup.ext (hg.1 x)

end CoveredLGroup

/-- A finite character determines the central cocycle for the L-group. -/
theorem coveredLGroup : CoveredLGroupStatement.{u,v,r,s} := by
  intro k K _ _ _ _ G hG ρ
  constructor
  · intro n _ x
    exact ⟨represents_unique ρ x, represents_pow ρ x⟩
  intro W _ _ _ q D E _ _ _ _ _ _ S A t
  exact CoveredLGroup.law A t

end Langlands.Endoscopy.Cover
