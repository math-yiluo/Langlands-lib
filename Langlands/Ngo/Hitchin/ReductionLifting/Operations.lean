import Langlands.Ngo.Hitchin.ReductionLifting.AffineDescent

/-! # Equations with three evaluations of the unknown map -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U V W B X Y Z T : Over S}

/-- An operation on points, with one parameter and three inputs. -/
structure Operation (V X Y : Over S) where
  eval : ∀ {Z : Over S}, (Z ⟶ V) → (Z ⟶ X) → (Z ⟶ X) → (Z ⟶ X) → (Z ⟶ Y)
  natural : ∀ {Z T : Over S} (k : T ⟶ Z) (p : Z ⟶ V) (x y z : Z ⟶ X),
    k ≫ eval p x y z = eval (k ≫ p) (k ≫ x) (k ≫ y) (k ≫ z)

namespace Operation

variable (L : Operation V X Y)

private def rep : V ⊗ (X ⊗ (X ⊗ X)) ⟶ Y :=
  L.eval (fst _ _) (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)

private lemma rep_apply (p : T ⟶ V) (x y z : T ⟶ X) :
    lift p (lift x (lift y z)) ≫ L.rep = L.eval p x y z := by
  simp only [rep, L.natural, lift_fst, lift_snd, lift_snd_assoc]

variable (D : Param.{u}) (w : W.left ⟶ Spec D.C)

lemma preserves [IsAffine U.left] [IsAffine T.left] {a : U ⟶ W} {b : T ⟶ W}
    (p : T ⟶ V) (f g h : T ⟶ U) (hf : f ≫ a = b) (hg : g ≫ a = b) (hh : h ≫ a = b) :
    D.Preserves w a b (fun x => L.eval p (f ≫ x) (g ≫ x) (h ≫ x)) := by
  intro r s e x y z hc
  have h₁ := D.pre_base w a b f hf hc
  have h₂ := D.pre_base w a b g hg hc
  have h₃ := D.pre_base w a b h hh hc
  have h₀ := Param.Comb.const (D := D) (b.left ≫ w) (b.left.appTop.hom r) (b.left.appTop.hom s) p
  simpa only [rep_apply] using (h₀.pair (h₁.pair (h₂.pair h₃))).post L.rep

variable {a : U ⟶ W} {b : V ⟶ W} {d : B ⟶ W}

/-- Evaluate on the cover by holding the additional index fixed. -/
abbrev extra (t : Z ⟶ V) (c : Z ⟶ B) (hc : t ≫ b = c ≫ d) (f : V ⟶ U)
    (hf : f ≫ a = b) : Z ⟶ pullback a d :=
  pullback.lift (t ≫ f) c (by rw [Category.assoc, hf, hc])

private abbrev extMap (d : B ⟶ W) (f : V ⟶ U) (hf : f ≫ a = b) :=
  extra (pullback.fst b d) (pullback.snd b d) pullback.condition f hf

private lemma extMap_snd (d : B ⟶ W) (f : V ⟶ U) (hf : f ≫ a = b) :
    extMap d f hf ≫ pullback.snd a d = pullback.snd b d := pullback.lift_snd _ _ _

private lemma extMap_comm (d : B ⟶ W) (f g h : V ⟶ U) (hf : f ≫ a = b) (hg : g ≫ a = b)
    (hh : h ≫ a = b) (x : U ⟶ X) :
    L.eval (pullback.fst b d) (extMap d f hf ≫ pullback.fst a d ≫ x)
      (extMap d g hg ≫ pullback.fst a d ≫ x) (extMap d h hh ≫ pullback.fst a d ≫ x) =
    pullback.fst b d ≫ L.eval (𝟙 V) (f ≫ x) (g ≫ x) (h ≫ x) := by
  simp only [extMap, extra, pullback.lift_fst_assoc, Category.assoc, L.natural, Category.comp_id]

lemma affine_pullback {a : U ⟶ W} {d : B ⟶ W} [IsAffine U.left] [IsAffine B.left]
    [IsAffine W.left] : IsAffine (pullback a d).left :=
  IsAffine.of_isPullback (show IsPullback (pullback.fst a d).left (pullback.snd a d).left
    a.left d.left from (IsPullback.of_hasPullback a d).map (Over.forget S))

variable [IsAffine U.left] [IsAffine V.left] [IsAffine W.left] [IsAffine B.left]
  [Smooth X.hom] [Smooth Y.hom] [Flat d.left] [Surjective d.left]

/-- Solve an equation on triple evaluations. A solution after adjoining a free
index over `W` suffices, provided the initial map solves the reduced equation. -/
theorem solve (R : Operation V X Y) (f g h : V ⟶ U) (hf : f ≫ a = b) (hg : g ≫ a = b)
    (hh : h ≫ a = b) (e : U ⟶ X)
    (he : ∀ {Z : Over S} (t : Z ⟶ V), D.Vanishes (t.left ≫ b.left ≫ w) →
      L.eval t (t ≫ f ≫ e) (t ≫ g ≫ e) (t ≫ h ≫ e) = R.eval t (t ≫ f ≫ e) (t ≫ g ≫ e) (t ≫ h ≫ e))
    (x' : pullback a d ⟶ X) (hx' : D.Agree ((pullback.snd a d).left ≫ d.left ≫ w) x'
      (pullback.fst a d ≫ e))
    (hs : ∀ {Z : Over S} (t : Z ⟶ V) (c : Z ⟶ B) (hc : t ≫ b = c ≫ d),
      L.eval t (extra t c hc f hf ≫ x') (extra t c hc g hg ≫ x') (extra t c hc h hh ≫ x') =
      R.eval t (extra t c hc f hf ≫ x') (extra t c hc g hg ≫ x') (extra t c hc h hh ≫ x')) :
    ∃ x, D.Agree (a.left ≫ w) x e ∧ ∀ {Z : Over S} (t : Z ⟶ V),
      L.eval t (t ≫ f ≫ x) (t ≫ g ≫ x) (t ≫ h ≫ x) = R.eval t (t ≫ f ≫ x) (t ≫ g ≫ x) (t ≫ h ≫ x) := by
  have : IsAffine (pullback a d).left := affine_pullback
  have : IsAffine (pullback b d).left := affine_pullback
  have h₀ : D.Agree (b.left ≫ w) (L.eval (𝟙 V) (f ≫ e) (g ≫ e) (h ≫ e))
      (R.eval (𝟙 V) (f ≫ e) (g ≫ e) (h ≫ e)) := by
    intro Z t ht
    simpa only [L.natural, R.natural, Category.comp_id] using he t ht
  obtain ⟨x, hx, hxg⟩ := D.solve w (IsPullback.of_hasPullback a d) (IsPullback.of_hasPullback b d)
    (L.preserves D w (𝟙 V) f g h hf hg hh) (R.preserves D w (𝟙 V) f g h hf hg hh)
    (L.preserves D _ (pullback.fst b d) _ _ _ (extMap_snd d f hf) (extMap_snd d g hg) (extMap_snd d h hh))
    (R.preserves D _ (pullback.fst b d) _ _ _ (extMap_snd d f hf) (extMap_snd d g hg) (extMap_snd d h hh))
    (L.extMap_comm d f g h hf hg hh) (R.extMap_comm d f g h hf hg hh) e h₀ x' hx'
    (hs _ _ pullback.condition)
  refine ⟨x, hx, fun {Z} t => ?_⟩
  simpa only [L.natural, R.natural, Category.comp_id] using congrArg (t ≫ ·) hxg

end Operation
end Langlands.Ngo.Hitchin.ReductionLifting
