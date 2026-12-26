import Langlands.Ngo.Hitchin.TameInertiaTraceOne
import Langlands.Ngo.Hitchin.TameInertiaNorm
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange

/-! # Trace and reduction on the pulled-back affine cover -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin.TameInertia

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem square_of_pullback {D : Type u} [CommRing D] (I : Ideal D)
    (hI : I ^ 2 = ⊥) {P Y : Scheme.{u}} [IsAffine Y] {i : P ⟶ Y}
    {π : Y ⟶ Spec (.of D)} {π' : P ⟶ Spec (.of (D ⧸ I))}
    (hp : IsPullback i π' π (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) :
    ∀ x y, i.appTop.hom x = 0 → i.appTop.hom y = 0 → x * y = 0 := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let a := (Scheme.ΓSpecIso (.of D)).inv ≫ π.appTop
  let J := I.map a.hom
  let c := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let d := CommRingCat.ofHom (Ideal.Quotient.lift I (a ≫ c).hom (by
    intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a.hom hz)))
  let b := (Scheme.ΓSpecIso (.of (D ⧸ I))).hom ≫ d
  have e : π.appTop ≫ c = (Spec.map φ).appTop ≫ b := by
    unfold b
    rw [Scheme.ΓSpecIso_naturality_assoc, show φ ≫ d = a ≫ c by
      ext z; rfl]
    unfold a
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  have H := isPushout_appTop_of_isPullback hp
  let l := H.desc c b e
  have hl : i.appTop ≫ l = c := H.inl_desc c b e
  have hz (x : Γ(Y, ⊤)) (hx : i.appTop.hom x = 0) : x ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change c.hom x = 0
    rw [← hl]
    exact (congrArg l.hom hx).trans (map_zero _)
  intro x y hx hy
  have h := Ideal.mul_mem_mul (hz x hx) (hz y hy)
  rw [← sq, show J ^ 2 = ⊥ by unfold J; rw [← Ideal.map_pow, hI, Ideal.map_bot]] at h
  exact h

variable {S Z : Scheme.{u}} {p : Z ⟶ S}

theorem square_on_cover [IsFinite p] {O : S.Opens} (hO : IsAffineOpen O) (D : Type u)
    [CommRing D] [Algebra Γ(S, O) D] (I : Ideal D) (hI : I ^ 2 = ⊥) :
    let f := ((Over.pullback p).map (testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I))).left.appTop.hom
    ∀ x y, f x = 0 → f y = 0 → x * y = 0 := by
  have : IsAffine (testObj hO D).left := inferInstanceAs (IsAffine (Spec (.of D)))
  have : IsAffine ((Over.pullback p).obj (testObj hO D)).left :=
    isAffine_of_isAffineHom (pullback.fst (testObj hO D).hom p)
  exact square_of_pullback I hI (RelativeIdentityComponent.overPullback_isPullback p
    (testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I)))

open UnitRestriction

variable {G : Type v} [Group G] (σ : G →* Aut (Over.mk p))

abbrev move (T : Over S) (g : G) := deckTest (p := p) (σ g⁻¹).asIso.hom.left (Over.w _) T

theorem move_one (T : Over S) : move σ T 1 = 𝟙 _ := by
  unfold move
  simp only [inv_one, map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left]
  apply pullback.hom_ext
  · rw [deckTest_fst, Category.id_comp]
  · rw [deckTest_snd, Category.id_comp]
    exact Category.comp_id _

theorem move_mul (T : Over S) (g h : G) : move σ T (g * h) = move σ T g ≫ move σ T h := by
  unfold move
  rw [deckTest_comp]
  simp only [mul_inv_rev, map_mul, Aut.mul_asIso, Iso.trans_hom, Over.comp_left]

theorem move_natural {U T : Over S} (t : U ⟶ T) (g : G) :
    ((Over.pullback p).map t).left ≫ move σ T g =
      move σ U g ≫ ((Over.pullback p).map t).left := by
  apply pullback.hom_ext
  · simp only [move, Category.assoc, deckTest_fst, Over.pullback_map_left, pullback.lift_fst,
      deckTest_fst_assoc]
  · simp only [move, Category.assoc, deckTest_snd, Over.pullback_map_left, pullback.lift_snd,
      pullback.lift_snd_assoc]

@[instance_reducible] def coverAction (T : Over S) :
    MulSemiringAction G Γ(((Over.pullback p).obj T).left, ⊤) where
  smul g x := (move σ T g).appTop.hom x
  one_smul x := by change (move σ T 1).appTop.hom x = x; rw [move_one]; rfl
  mul_smul g h x := by
    change (move σ T (g * h)).appTop.hom x = _
    rw [move_mul, Scheme.Hom.comp_appTop]
    rfl
  smul_zero g := map_zero (move σ T g).appTop.hom
  smul_add g := map_add (move σ T g).appTop.hom
  smul_one g := map_one (move σ T g).appTop.hom
  smul_mul g := map_mul (move σ T g).appTop.hom

theorem stable_on_cover {U T : Over S} (t : U ⟶ T) :
    letI := coverAction σ T
    let f := ((Over.pullback p).map t).left.appTop.hom
    ∀ g : G, ∀ z, f z = 1 → f (g • z) = 1 := by
  intro f g z hz
  change (((Over.pullback p).map t).left ≫ move σ T g).appTop.hom z = 1
  rw [move_natural]
  exact (congrArg (move σ U g).appTop.hom hz).trans (map_one _)

theorem trace_on_cover [Fintype G] [IsFinite p] (T : Over S) [IsAffine T.left]
    (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (h : ∀ (g : G) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Z),
      x ≫ (σ g).asIso.hom.left = x → g ^ n = 1) :
    letI := coverAction σ T
    ∃ w : Γ(((Over.pullback p).obj T).left, ⊤), ∑ g : G, g • w = 1 := by
  let Y := ((Over.pullback p).obj T).left
  have : IsAffine Y := isAffine_of_isAffineHom (pullback.fst T.hom p)
  let π : Y ⟶ S := pullback.fst T.hom p ≫ T.hom
  let _ := coverAction σ T
  apply trace_one n (by simpa using hn.map π.appTop.hom)
  intro g Ω _ _ x hx
  let y : Spec (.of Ω) ⟶ Y := Spec.map (CommRingCat.ofHom x) ≫ Y.isoSpec.inv
  have he : y ≫ move σ T g = y := by
    unfold y
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality (move σ T g), ← Category.assoc,
      ← Spec.map_comp]
    have e : (move σ T g).appTop ≫ CommRingCat.ofHom x = CommRingCat.ofHom x := by
      ext b
      exact hx b
    rw [e]
  have hv := h g⁻¹ Ω (y ≫ pullback.snd T.hom p) (by
    rw [Category.assoc, ← deckTest_snd (p := p) (σ g⁻¹).asIso.hom.left (Over.w _) T,
      ← Category.assoc, he])
  simpa using hv

end Langlands.Ngo.Hitchin.TameInertia
