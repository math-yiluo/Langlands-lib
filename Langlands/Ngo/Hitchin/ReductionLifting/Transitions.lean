import Langlands.Ngo.Hitchin.ReductionLifting.Operations
import Langlands.GroupScheme.TorsorCocycle

/-! # Correcting a lifted transition map on a flat cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U W Z T : Over S} {J K : GroupScheme S}

namespace Cover

variable (a : U ⟶ W)

abbrev Pair := pullback a a
abbrev p₁ : Pair a ⟶ U := pullback.fst a a
abbrev p₂ : Pair a ⟶ U := pullback.snd a a
abbrev base : Pair a ⟶ W := p₁ a ≫ a

lemma p₂_base : p₂ a ≫ a = base a := pullback.condition.symm

abbrev pair (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) : Z ⟶ Pair a := pullback.lift u v h

abbrev Triple := pullback (base a) a
abbrev t₁₂ : Triple a ⟶ Pair a := pullback.fst (base a) a
abbrev t₃ : Triple a ⟶ U := pullback.snd (base a) a
abbrev t₁ : Triple a ⟶ U := t₁₂ a ≫ p₁ a
abbrev t₂ : Triple a ⟶ U := t₁₂ a ≫ p₂ a
abbrev tbase : Triple a ⟶ W := t₃ a ≫ a

lemma t₁₂_base : t₁₂ a ≫ base a = tbase a := pullback.condition
lemma t₁_base : t₁ a ≫ a = t₃ a ≫ a := (Category.assoc _ _ _).trans (t₁₂_base a)
lemma t₂_base : t₂ a ≫ a = t₃ a ≫ a := by
  rw [t₂, Category.assoc, p₂_base, t₁₂_base]

abbrev t₂₃ : Triple a ⟶ Pair a := pair a (t₂ a) (t₃ a) (t₂_base a)
abbrev t₁₃ : Triple a ⟶ Pair a := pair a (t₁ a) (t₃ a) (t₁_base a)

lemma t₂₃_base : t₂₃ a ≫ base a = tbase a := by
  rw [← p₂_base, t₂₃, pair, p₂, pullback.lift_snd_assoc]
lemma t₁₃_base : t₁₃ a ≫ base a = tbase a := by
  rw [← p₂_base, t₁₃, pair, p₂, pullback.lift_snd_assoc]

/-- Transition from the second frame to the first frame. -/
def Cocycle (x : Pair a ⟶ J.X) : Prop :=
  ∀ ⦃Z : Over S⦄ (u v w : Z ⟶ U) (huv : u ≫ a = v ≫ a) (hvw : v ≫ a = w ≫ a),
    (pair a u v huv ≫ x) * (pair a v w hvw ≫ x) = pair a u w (huv.trans hvw) ≫ x

variable (i : J ⟶ K)

private def lhs : Operation (Triple a) J.X (J.X ⊗ K.X) where
  eval _ x y _ := lift (x * y) (x ≫ i.hom.hom)
  natural _ _ _ _ _ := by rw [comp_lift, MonObj.comp_mul, Category.assoc]

private def rhs (e : Pair a ⟶ J.X) : Operation (Triple a) J.X (J.X ⊗ K.X) where
  eval t _ _ z := lift z (t ≫ t₁₂ a ≫ e ≫ i.hom.hom)
  natural _ _ _ _ _ := by rw [comp_lift, Category.assoc]

private lemma cocycle_of_eq (e x : Pair a ⟶ J.X)
    (H : ∀ {Z : Over S} (t : Z ⟶ Triple a),
      (lhs a i).eval t (t ≫ t₁₂ a ≫ x) (t ≫ t₂₃ a ≫ x) (t ≫ t₁₃ a ≫ x) =
      (rhs a i e).eval t (t ≫ t₁₂ a ≫ x) (t ≫ t₂₃ a ≫ x) (t ≫ t₁₃ a ≫ x)) :
    Cocycle a x ∧ x ≫ i.hom.hom = e ≫ i.hom.hom := by
  constructor
  · intro Z u v w huv hvw
    let t := pullback.lift (pair a u v huv) w (show pair a u v huv ≫ base a = w ≫ a by
      rw [pair, base, p₁, pullback.lift_fst_assoc, huv, hvw])
    have ht₁₂ : t ≫ t₁₂ a = pair a u v huv := pullback.lift_fst _ _ _
    have ht₃ : t ≫ t₃ a = w := pullback.lift_snd _ _ _
    have ht₂₃ : t ≫ t₂₃ a = pair a v w hvw := by
      apply pullback.hom_ext
      · rw [Category.assoc, t₂₃, pair, pullback.lift_fst, t₂, ← Category.assoc, ht₁₂,
          pair, p₂, pullback.lift_snd, pullback.lift_fst]
      · rw [Category.assoc, t₂₃, pair, pullback.lift_snd, ht₃, pair, pullback.lift_snd]
    have ht₁₃ : t ≫ t₁₃ a = pair a u w (huv.trans hvw) := by
      apply pullback.hom_ext
      · rw [Category.assoc, t₁₃, pair, pullback.lift_fst, t₁, ← Category.assoc, ht₁₂,
          pair, p₁, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, t₁₃, pair, pullback.lift_snd, ht₃, pair, pullback.lift_snd]
    have he := congrArg (· ≫ fst _ _) (H t)
    simp only [lhs, rhs, lift_fst, ← Category.assoc t, ht₁₂, ht₂₃, ht₁₃] at he
    exact he
  · let t := pullback.lift (𝟙 (Pair a)) (p₁ a) (show 𝟙 (Pair a) ≫ base a = p₁ a ≫ a by
      rw [Category.id_comp])
    have ht : t ≫ t₁₂ a = 𝟙 (Pair a) := pullback.lift_fst _ _ _
    have he := congrArg (· ≫ snd _ _) (H t)
    simp only [lhs, rhs, lift_snd, ← Category.assoc t, ht, Category.id_comp] at he
    exact he


lemma as_pair (v : T ⟶ Pair a) {u w : T ⟶ U} (hu : v ≫ p₁ a = u) (hw : v ≫ p₂ a = w)
    (h : u ≫ a = w ≫ a) : v = pair a u w h := by
  apply pullback.hom_ext
  · rw [pair, pullback.lift_fst]; exact hu
  · rw [pair, pullback.lift_snd]; exact hw

lemma t₁₂_pair (t : Z ⟶ Triple a) (h : (t ≫ t₁ a) ≫ a = (t ≫ t₂ a) ≫ a) :
    t ≫ t₁₂ a = pair a (t ≫ t₁ a) (t ≫ t₂ a) h :=
  as_pair a _ (Category.assoc _ _ _) (Category.assoc _ _ _) h

lemma t₂₃_pair (t : Z ⟶ Triple a) (h : (t ≫ t₂ a) ≫ a = (t ≫ t₃ a) ≫ a) :
    t ≫ t₂₃ a = pair a (t ≫ t₂ a) (t ≫ t₃ a) h := by
  apply as_pair
  · rw [Category.assoc, t₂₃, pair, p₁, pullback.lift_fst]
  · rw [Category.assoc, t₂₃, pair, p₂, pullback.lift_snd]

lemma t₁₃_pair (t : Z ⟶ Triple a) (h : (t ≫ t₁ a) ≫ a = (t ≫ t₃ a) ≫ a) :
    t ≫ t₁₃ a = pair a (t ≫ t₁ a) (t ≫ t₃ a) h := by
  apply as_pair
  · rw [Category.assoc, t₁₃, pair, p₁, pullback.lift_fst]
  · rw [Category.assoc, t₁₃, pair, p₂, pullback.lift_snd]

lemma triple_eq (x : Pair a ⟶ J.X) (t : Z ⟶ Triple a)
    (H : ∀ (u v w : Z ⟶ U) (huv : u ≫ a = v ≫ a) (hvw : v ≫ a = w ≫ a), w = t ≫ t₃ a →
      (pair a u v huv ≫ x) * (pair a v w hvw ≫ x) = pair a u w (huv.trans hvw) ≫ x) :
    (t ≫ t₁₂ a ≫ x) * (t ≫ t₂₃ a ≫ x) = t ≫ t₁₃ a ≫ x := by
  have h₁ : (t ≫ t₁ a) ≫ a = (t ≫ t₂ a) ≫ a := by rw [Category.assoc t, Category.assoc t, t₁_base, t₂_base]
  have h₂ : (t ≫ t₂ a) ≫ a = (t ≫ t₃ a) ≫ a := by rw [Category.assoc t, Category.assoc t, t₂_base]
  rw [← Category.assoc, ← Category.assoc t (t₂₃ a), ← Category.assoc t (t₁₃ a),
    t₁₂_pair a t h₁, t₂₃_pair a t h₂, t₁₃_pair a t (h₁.trans h₂)]
  exact H _ _ _ _ _ rfl

private def candidate (e : Pair a ⟶ J.X) : Triple a ⟶ J.X :=
  (t₁₃ a ≫ e) * (t₂₃ a ≫ e)⁻¹

private lemma candidate_image (e : Pair a ⟶ J.X) (hi : Cocycle a (e ≫ i.hom.hom)) :
    candidate a e ≫ i.hom.hom = t₁₂ a ≫ e ≫ i.hom.hom := by
  have h := triple_eq a (e ≫ i.hom.hom) (𝟙 _) (fun u v w huv hvw _ => hi u v w huv hvw)
  simp only [Category.id_comp] at h
  rw [candidate, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc, ← h,
    mul_inv_cancel_right]

private lemma candidate_val (e : Pair a ⟶ J.X) (t : Z ⟶ Triple a) (c : Z ⟶ U)
    (hc : t ≫ tbase a = c ≫ a) (f : Triple a ⟶ Pair a) (hf : f ≫ base a = tbase a)
    {u v : Z ⟶ U} (hu : t ≫ f ≫ p₁ a = u) (hv : t ≫ f ≫ p₂ a = v)
    (huc : u ≫ a = c ≫ a) (hvc : v ≫ a = c ≫ a) :
    Operation.extra t c hc f hf ≫ candidate a e =
      (pair a u c huc ≫ e) * (pair a v c hvc ≫ e)⁻¹ := by
  let k := Operation.extra t c hc f hf
  have hk₁ : k ≫ t₁₃ a = pair a u c huc := by
    apply as_pair
    · simp only [Category.assoc, t₁₃, pair, p₁, pullback.lift_fst, t₁, k, Operation.extra, t₁₂,
        pullback.lift_fst_assoc]
      exact hu
    · simp only [Category.assoc, t₁₃, pair, p₂, pullback.lift_snd, k, Operation.extra, t₃]
  have hk₂ : k ≫ t₂₃ a = pair a v c hvc := by
    apply as_pair
    · simp only [Category.assoc, t₂₃, pair, p₁, pullback.lift_fst, t₂, k, Operation.extra, t₁₂,
        pullback.lift_fst_assoc]
      exact hv
    · simp only [Category.assoc, t₂₃, pair, p₂, pullback.lift_snd, k, Operation.extra, t₃]
  change k ≫ _ = _
  rw [candidate, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hk₁, ← Category.assoc k, hk₂]

private lemma candidate_eq (e : Pair a ⟶ J.X) (hi : Cocycle a (e ≫ i.hom.hom))
    (t : Z ⟶ Triple a) (c : Z ⟶ U) (hc : t ≫ tbase a = c ≫ a) :
    (lhs a i).eval t (Operation.extra t c hc _ (t₁₂_base a) ≫ candidate a e)
      (Operation.extra t c hc _ (t₂₃_base a) ≫ candidate a e)
      (Operation.extra t c hc _ (t₁₃_base a) ≫ candidate a e) =
    (rhs a i e).eval t (Operation.extra t c hc _ (t₁₂_base a) ≫ candidate a e)
      (Operation.extra t c hc _ (t₂₃_base a) ≫ candidate a e)
      (Operation.extra t c hc _ (t₁₃_base a) ≫ candidate a e) := by
  have h₁ : (t ≫ t₁ a) ≫ a = c ≫ a := by rw [Category.assoc, t₁_base]; exact hc
  have h₂ : (t ≫ t₂ a) ≫ a = c ≫ a := by rw [Category.assoc, t₂_base]; exact hc
  have h₃ : (t ≫ t₃ a) ≫ a = c ≫ a := by rw [Category.assoc]; exact hc
  simp only [lhs, rhs]
  congr 1
  · rw [candidate_val a e t c hc _ (t₁₂_base a) rfl rfl h₁ h₂,
      candidate_val a e t c hc _ (t₂₃_base a) (by rw [t₂₃, pair, p₁, pullback.lift_fst])
        (by rw [t₂₃, pair, p₂, pullback.lift_snd]) h₂ h₃,
      candidate_val a e t c hc _ (t₁₃_base a) (by rw [t₁₃, pair, p₁, pullback.lift_fst])
        (by rw [t₁₃, pair, p₂, pullback.lift_snd]) h₁ h₃]
    group
  · rw [Category.assoc, candidate_image a i e hi, Operation.extra, pullback.lift_fst_assoc,
      Category.assoc]


lemma smooth_prod [Smooth J.X.hom] [Smooth K.X.hom] : Smooth (J.X ⊗ K.X).hom := by
  change Smooth (pullback.fst J.X.hom K.X.hom ≫ J.X.hom)
  infer_instance

variable (D : Param.{u}) (s : W.left ⟶ Spec D.C)

/-- Correct a preliminary transition whose image and reduction are cocycles,
keeping both its image and its reduction unchanged. -/
theorem correct [IsAffine U.left] [IsAffine W.left] [Flat a.left] [Surjective a.left]
    [Smooth J.X.hom] [Smooth K.X.hom] (e : Pair a ⟶ J.X) (hi : Cocycle a (e ≫ i.hom.hom))
    (he : ∀ {Z : Over S} (u v w : Z ⟶ U) (huv : u ≫ a = v ≫ a) (hvw : v ≫ a = w ≫ a),
      D.Vanishes (w.left ≫ a.left ≫ s) →
      (pair a u v huv ≫ e) * (pair a v w hvw ≫ e) = pair a u w (huv.trans hvw) ≫ e) :
    ∃ x : Pair a ⟶ J.X, D.Agree ((base a).left ≫ s) x e ∧ Cocycle a x ∧
      x ≫ i.hom.hom = e ≫ i.hom.hom := by
  have : IsAffine (Pair a).left := Operation.affine_pullback
  have : IsAffine (Triple a).left := Operation.affine_pullback
  have : Smooth (J.X ⊗ K.X).hom := smooth_prod
  have h₀ {Z : Over S} (t : Z ⟶ Triple a) (ht : D.Vanishes (t.left ≫ (tbase a).left ≫ s)) :
      (t ≫ t₁₂ a ≫ e) * (t ≫ t₂₃ a ≫ e) = t ≫ t₁₃ a ≫ e := by
    apply triple_eq
    rintro u v w huv hvw rfl
    apply he
    simpa only [tbase, Over.comp_left, Category.assoc] using ht
  obtain ⟨x, hx, hxg⟩ := (lhs a i).solve (d := a) D s (rhs a i e)
    (t₁₂ a) (t₂₃ a) (t₁₃ a) (t₁₂_base a) (t₂₃_base a) (t₁₃_base a) e
    (by
      intro Z t ht
      simp only [lhs, rhs, h₀ t ht, Category.assoc])
    (candidate a e) (by
      intro Z t ht
      have hw : D.Vanishes (t.left ≫ (tbase a).left ≫ s) := by
        simpa only [tbase, Over.comp_left, Category.assoc, t₃] using ht
      rw [candidate, MonObj.comp_mul, GrpObj.comp_inv, ← h₀ t hw, mul_inv_cancel_right]
      ) (candidate_eq a i e hi)
  exact ⟨x, hx, cocycle_of_eq a i e x hxg⟩

end Cover
end Langlands.Ngo.Hitchin.ReductionLifting
