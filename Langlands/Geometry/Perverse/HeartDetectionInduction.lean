import Langlands.Geometry.Perverse.HeartDetection

/-! # Induction on the number of affine coordinates -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k : Type u} [Field k]

/-- A finite scheme followed by `n` relative affine lines, with no fixed
choice of the schemes realizing the products. -/
private def LineTower : ℕ → Over (Spec (.of k)) → Prop
  | 0, Y => IsFinite Y.hom
  | n + 1, Y => ∃ (X : Over (Spec (.of k))) (_ : LocallyOfFiniteType X.hom) (_ : QuasiCompact X.hom)
      (_ : IsSeparated X.hom) (p : Y.left ⟶ X.left) (q : Y.left ⟶ affineLine k),
      p ≫ X.hom = Y.hom ∧ IsPullback p q X.hom (affineLine k ↘ Spec (.of k)) ∧ LineTower n X

private lemma towerOfCoordinates (n : ℕ) : LineTower n (Over.mk (iteratedAffineLineProj (Spec (.of k)) n)) := by
  induction n with
  | zero =>
    rw [LineTower]
    exact inferInstanceAs (IsFinite (𝟙 (Spec (.of k))))
  | succ n ih =>
    let X := iteratedAffineLine (Spec (.of k)) n
    let g := iteratedAffineLineProj (Spec (.of k)) n
    rw [LineTower]
    refine ⟨Over.mk g, inferInstanceAs (LocallyOfFiniteType g), inferInstanceAs (QuasiCompact g),
      inferInstanceAs (IsSeparated g), (𝔸(PUnit.{u + 1}; X) ↘ X),
      AffineSpace.map PUnit.{u + 1} g, rfl, ?_, ih⟩
    exact (AffineSpace.isPullback_map (n := PUnit.{u + 1}) g).flip

set_option maxHeartbeats 700000 in
private lemma towerBaseChange (n : ℕ) {Y : Over (Spec (.of k))} (h : LineTower n Y)
    {T : Scheme.{u}} (t : T ⟶ (Spec (.of k))) [IsFinite t] {Z : Over (Spec (.of k))}
    (a : Z.left ⟶ Y.left) (c : Z.left ⟶ T) (ha : a ≫ Y.hom = Z.hom)
    (hs : IsPullback a c Y.hom t) : LineTower n Z := by
  induction n generalizing Y Z with
  | zero =>
    rw [LineTower] at h ⊢
    have : IsFinite a := MorphismProperty.of_isPullback hs.flip inferInstance
    rw [← ha]
    infer_instance
  | succ n ih =>
    rw [LineTower] at h ⊢
    obtain ⟨X, _, _, _, p, q, hp, hq, ht⟩ := h
    let b := pullback.fst X.hom t
    let d := pullback.snd X.hom t
    have hX : IsPullback b d X.hom t := IsPullback.of_hasPullback _ _
    have : IsFinite b := MorphismProperty.of_isPullback hX.flip inferInstance
    let X' := Over.mk (b ≫ X.hom)
    have hX' : LineTower n X' := ih ht b d rfl hX
    obtain ⟨p', hp'b, hp'd⟩ := hX.exists_lift (a ≫ p) c (by rw [Category.assoc, hp, hs.w])
    have big : IsPullback a (p' ≫ d) (p ≫ X.hom) t := by rw [hp'd, hp]; exact hs
    have left : IsPullback a p' p b := big.of_bot hp'b.symm hX
    refine ⟨X', inferInstanceAs (LocallyOfFiniteType (b ≫ X.hom)),
      inferInstanceAs (QuasiCompact (b ≫ X.hom)), inferInstanceAs (IsSeparated (b ≫ X.hom)),
      p', a ≫ q, ?_, left.flip.paste_vert hq, hX'⟩
    change p' ≫ b ≫ X.hom = Z.hom
    rw [← Category.assoc, hp'b, Category.assoc, hp, ha]

variable [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ}

private lemma detectsHeartOnTower (h : LineStep ι k) (n : ℕ) (Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (ht : LineTower n Y) : DetectsHeart ι Y := by
  induction n generalizing Y with
  | zero =>
    rw [LineTower] at ht
    exact detectsHeartFinite
  | succ n ih =>
    rw [LineTower] at ht
    obtain ⟨X, _, _, _, p, q, hp, hq, ht⟩ := ht
    refine h X (ih X ht) ?_ Y p q hp hq
    intro L _ _ _ _ X' _ _ _ a c ha hc
    exact ih X' (towerBaseChange n ht (specOver L ↘ Spec (.of k)) a c ha hc)

set_option maxHeartbeats 800000 in
/-- The criterion on every separated scheme of finite type follows from
its propagation along the relative affine line. -/
theorem detectsHeartOfLineStep (h : LineStep ι k) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] : DetectsHeart ι X := by
  apply detectsHeartOfAffine
  intro U _ _ _ _
  obtain ⟨n, f, hf, hi⟩ := closedIntoTower U.hom
  let Y := Over.mk (iteratedAffineLineProj (Spec (.of k)) n)
  have : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (iteratedAffineLineProj (Spec (.of k)) n))
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (iteratedAffineLineProj (Spec (.of k)) n))
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated (iteratedAffineLineProj (Spec (.of k)) n))
  let i : U ⟶ Y := Over.homMk f hf
  have : IsClosedImmersion i.left := hi
  exact detectsHeartOfClosed i (detectsHeartOnTower h n Y (towerOfCoordinates n))

end Langlands.Geometry.Perverse.WeightAmplification
