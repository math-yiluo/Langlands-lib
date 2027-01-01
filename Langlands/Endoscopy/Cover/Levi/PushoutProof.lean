import Langlands.Endoscopy.Cover.Levi.Pushout
import Langlands.Endoscopy.Cover.CoveredLGroupProof
import Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction

/-! # The equivariant pushout of the torus L-group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open CanonicalEmbedding CoveredLGroup

universe u v r s w

namespace LeviPushout

/-- Extend compatible homomorphisms from the kernel and a group mapping onto the base.
A continuous choice of lifts in the second group gives continuous coordinates in the
extension. Agreement over the identity makes the formula independent of the lifts. -/
private theorem extend {D G W H X : Type*} [Group D] [Group G] [Group W] [Group H] [Group X]
    [TopologicalSpace D] [TopologicalSpace G] [TopologicalSpace W] [TopologicalSpace H]
    [TopologicalSpace X] [IsTopologicalGroup G] [IsTopologicalGroup X]
    {i : D →* G} {p : G →* W} (hex : TopologicalGroup.IsSES i p)
    (j : H →ₜ* G) (s : W → H) (cs : Continuous s) (ps : ∀ w, p (j (s w)) = w)
    (a : D →ₜ* X) (b : H →ₜ* X)
    (agree : ∀ y, p (j y) = 1 → ∃ d, j y = i d ∧ b y = a d)
    (act : ∀ y d, ∃ e, j y * i d = i e * j y ∧ b y * a d = a e * b y) :
    ∃! h : G →ₜ* X, (∀ d, h (i d) = a d) ∧ ∀ y, h (j y) = b y := by
  have pi (d : D) : p (i d) = 1 := (hex.mulExact _).mpr ⟨d, rfl⟩
  have split (x : G) : ∃ d, i d = x * (j (s (p x)))⁻¹ := by
    apply (hex.mulExact _).mp
    rw [map_mul, map_inv, ps, mul_inv_cancel]
  choose k hk using split
  have cp := hex.isOpenQuotientMap.continuous
  have hi := hex.isClosedEmbedding.isEmbedding
  have ck : Continuous k := hi.continuous_iff.mpr (by
    change Continuous (fun x => i (k x))
    simp only [hk]
    exact continuous_id.mul (j.continuous.comp (cs.comp cp)).inv)
  let F (x : G) := a (k x) * b (s (p x))
  have formula (d : D) (y : H) : F (i d * j y) = a d * b y := by
    obtain ⟨e, he, hb⟩ := agree (y * (s (p (j y)))⁻¹) (by
      rw [map_mul, map_inv, map_mul, map_inv, ps, mul_inv_cancel])
    have ke : k (i d * j y) = d * e := by
      apply hi.injective
      rw [hk, map_mul p, pi, one_mul, map_mul i, ← he, map_mul j, map_inv, mul_assoc]
    unfold F
    rw [ke, map_mul p, pi, one_mul, map_mul, ← hb, map_mul, map_inv, mul_assoc,
      inv_mul_cancel_right]
  have decomp (x : G) : ∃ d y, x = i d * j y :=
    ⟨k x, s (p x), by rw [hk, inv_mul_cancel_right]⟩
  have mult (x x' : G) : F (x * x') = F x * F x' := by
    obtain ⟨d, y, rfl⟩ := decomp x
    obtain ⟨d', y', rfl⟩ := decomp x'
    obtain ⟨e, hG, hX⟩ := act y d'
    rw [formula, formula, mul_assoc (i d), ← mul_assoc (j y), hG, mul_assoc (i e),
      ← mul_assoc (i d), ← map_mul, ← map_mul, formula, map_mul, map_mul,
      mul_assoc (a d) (b y), ← mul_assoc (b y), hX]
    simp only [mul_assoc]
  let h : G →ₜ* X := ⟨MonoidHom.mk' F mult,
    (a.continuous.comp ck).mul (b.continuous.comp (cs.comp cp))⟩
  refine ⟨h, ⟨fun d => ?_, fun y => ?_⟩, ?_⟩
  · change F (i d) = a d
    simpa only [map_one, mul_one] using formula d 1
  · change F (j y) = b y
    simpa only [map_one, one_mul] using formula 1 y
  · rintro g ⟨gi, gj⟩
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨d, y, rfl⟩ := decomp x
    rw [map_mul g, gi, gj]
    exact (formula d y).symm

variable {Γ P Y : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P] [AddCommGroup Y]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {υ : Representation ℤ Γ P} {ρ : Representation ℤ Γ Y} {q : W →ₜ* Γ}
  {S : GroupExtension D E W} (A : DualExtension υ q S)
  (f : Representation.IntertwiningMap υ ρ) (t : TwoCocycle ρ)

/-- Normalization preserves the action of the ordinary splitting on the kernel. -/
private theorem lift_inl (u : TwoCocycle υ) (w : W) (d e : D)
    (h : A.splitting w * S.inl d = S.inl e * A.splitting w) :
    lift A u w * inl A u d = inl A u e * lift A u w := by
  apply CoveredLGroup.ext
  simp only [val_mul, lift, inl, MonoidHom.coe_mk, OneHom.coe_mk, S.rightHom_inl,
    one_factor, factor_one, map_one, one_mul, h]

/-- The central coefficient map intertwines the action of the parameter group. -/
private theorem lift_center (u : TwoCocycle υ) (w : W) (z : AnalyticDual ρ) :
    lift A u w * inl A u (A.center (analyticPull f z)) =
      inl A u (A.center (analyticPull f (q w • z))) * lift A u w := by
  apply lift_inl
  rw [A.action, A.proj_split, analyticPull_smul]

omit [TopologicalSpace Γ] in
private theorem pull_injective (hf : Function.Surjective f) :
    Function.Injective (analyticPull f) := by
  intro z z' h
  apply (AnalyticDual.character ρ).injective
  refine MonoidHom.ext fun y => ?_
  obtain ⟨x, hx⟩ := hf y.toAdd
  change AnalyticDual.character ρ z (.ofAdd y.toAdd) = AnalyticDual.character ρ z' (.ofAdd y.toAdd)
  rw [← hx]
  exact congrArg (fun a => AnalyticDual.character υ a (.ofAdd x)) h

variable [IsTopologicalGroup W] [IsTopologicalGroup E]

/-- The map from the torus L-group into the twist by its induced central cocycle. -/
def torusMap : weilPullback t q →ₜ* CoveredLGroup A (adjointCocycle f t) := by
  let u := adjointCocycle f t
  let i := inl A u
  let c := A.center.comp (analyticPull f)
  let J (y : weilPullback t q) := i (c y.val.1.left) * lift A u y.val.2
  have h := law A u
  letI := h.1
  have hs (w v : W) : lift A u w * lift A u v = i (c (factor q t w v)) * lift A u (w*v) :=
    h.2.2.2.2.1 w v
  have hc (w : W) (z : AnalyticDual ρ) : lift A u w * i (c z) = i (c (q w • z)) * lift A u w :=
    lift_center A f u w z
  refine ⟨MonoidHom.mk' J ?_, ?_⟩
  · intro x y
    obtain ⟨z, w, rfl⟩ := exists_weilPoint t q x
    obtain ⟨z', v, rfl⟩ := exists_weilPoint t q y
    rw [weilPoint_mul]
    simp only [J, weilPoint_left, weilPoint_snd, map_mul]
    rw [mul_assoc (i (c z)) (lift A u w), ← mul_assoc (lift A u w), hc,
      mul_assoc (i (c (q w • z'))), hs]
    simp only [factor, mul_assoc]
  · exact (h.2.1.isClosedEmbedding.continuous.comp
      (c.continuous.comp (continuous_left_val t q))).mul (h.2.2.1.comp (continuous_snd_val t q))

theorem torusMap_weilPoint (z : AnalyticDual ρ) (w : W) :
    torusMap A f t (weilPoint t q z w) =
      inl A (adjointCocycle f t) (A.center (analyticPull f z)) * lift A (adjointCocycle f t) w := rfl

end LeviPushout

open LeviPushout

/-- The twist by the pulled cocycle is the equivariant extension pushout
of the torus L-group along the given central map. -/
theorem leviPushout : LeviPushoutStatement.{u,v,r,s,w} := by
  intro Γ P Y _ _ _ _ W _ _ _ D E _ _ _ _ _ _ υ ρ q S A f hf t u c i
  have h := law A u
  let _ := h.1
  let J := torusMap A f t
  have formula (z : AnalyticDual ρ) (w : W) : J (weilPoint t q z w) = i (c z) * lift A u w :=
    torusMap_weilPoint A f t z w
  have pi (d : D) : projection A u (i d) = 1 := S.rightHom_inl d
  have pj (y : weilPullback t q) : projection A u (J y) = y.val.2 := by
    obtain ⟨z, w, rfl⟩ := exists_weilPoint t q y
    rw [formula, map_mul, pi, one_mul, h.2.2.2.1, weilPoint_snd]
  have act (y : weilPullback t q) (d e : D)
      (he : A.splitting y.val.2 * S.inl d = S.inl e * A.splitting y.val.2) :
      J y * i d = i e * J y := by
    obtain ⟨z, w, rfl⟩ := exists_weilPoint t q y
    have central : c z ∈ Subgroup.center D := by
      rw [← A.range_center]
      exact ⟨analyticPull f z, rfl⟩
    have he' : lift A u w * i d = i e * lift A u w := lift_inl A u w d e he
    rw [formula, mul_assoc, he', ← mul_assoc, ← map_mul, ← Subgroup.mem_center_iff.mp central e,
      map_mul, mul_assoc]
  refine ⟨h, fun _ _ => rfl, J, ?_, formula, pj, act, ?_⟩
  · intro y y' hy
    obtain ⟨z, w, rfl⟩ := exists_weilPoint t q y
    obtain ⟨z', v, rfl⟩ := exists_weilPoint t q y'
    have hw := congrArg (projection A u) hy
    rw [pj, pj, weilPoint_snd, weilPoint_snd] at hw
    subst v
    rw [formula, formula] at hy
    have hc : c z = c z' := h.2.1.isClosedEmbedding.injective (mul_right_cancel hy)
    have hz : z = z' := pull_injective f hf (A.embedding.injective hc)
    rw [hz]
  intro X _ _ _ a b hb ha
  apply extend h.2.1 J (weilPoint t q 1) (continuous_weilPoint t q continuous_const continuous_id)
    (fun w => pj (weilPoint t q 1 w)) a b
  · intro y hy
    obtain ⟨z, w, rfl⟩ := exists_weilPoint t q y
    rw [pj, weilPoint_snd] at hy
    subst w
    refine ⟨c z, ?_, hb z⟩
    have h1 : lift A u 1 = 1 := CoveredLGroup.ext (map_one A.splitting)
    rw [formula, h1, mul_one]
  · intro y d
    let e := S.conjAct (A.splitting y.val.2) d
    have he : A.splitting y.val.2 * S.inl d = S.inl e * A.splitting y.val.2 := by
      unfold e
      rw [S.inl_conjAct_comm, inv_mul_cancel_right]
    exact ⟨e, act y d e he, ha y d e he⟩

end Langlands.Endoscopy.Cover
