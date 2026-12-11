import WeilConjectures.AlgebraicGeometry.GeometricFiberFrobenius
import WeilConjectures.AlgebraicGeometry.Morphisms.FrobeniusContracting
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import WeilConjectures.TraceFormula.Frobenius

/-! # Stalk contraction for model Frobenius -/

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

noncomputable section

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme FiniteField

set_option autoImplicit false

private theorem map_maximalIdeal_stalkMap_le {S T : Scheme.{u}} (g : S ⟶ T) (x : S) :
    (maximalIdeal (T.presheaf.stalk (g x))).map (g.stalkMap x).hom ≤
      maximalIdeal (S.presheaf.stalk x) :=
  Ideal.map_le_iff_le_comap.mpr fun r hr ↦ map_nonunit (g.stalkMap x).hom r hr

private theorem pow_card_pow_eq {k : Type u} [Field k] [Finite k] (r : k) (m : ℕ) :
    r ^ Nat.card k ^ m = r := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ (Fintype.card k), pow_mul, ih, FiniteField.pow_card]

/-- Every positive iterate of model Frobenius maps the maximal ideal at the image point into
the square of the maximal ideal at the source point. -/
def ModelFrobeniusStalkContractionStatement : Prop :=
  ∀ {k₀ k : Type u} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
    {S : Over (Spec (.of k))} {S₀ : Scheme.{u}} {f₀ : S₀ ⟶ Spec (.of k₀)}
    {p : S.left ⟶ S₀} {Φ : S ⟶ S}, IsModelFrobenius Φ f₀ p →
    ∀ {m : ℕ}, 1 ≤ m → ∀ x : S.left,
    (maximalIdeal (S.left.presheaf.stalk ((frobeniusIterate Φ m).left x))).map
      ((frobeniusIterate Φ m).left.stalkMap x).hom ≤ maximalIdeal (S.left.presheaf.stalk x) ^ 2

/-- Factor the model Frobenius iterate through absolute Frobenius and apply the power formula
on stalks. -/
theorem modelFrobeniusStalkContraction : ModelFrobeniusStalkContractionStatement.{u} := by
  intro k₀ k _ _ _ _ _ S S₀ f₀ p Φ hΦ m hm x
  let σ := Spec.algebraMap k₀ k
  let n := frobeniusExponent k₀ * m
  have hp := FiniteField.ringChar_prime k₀
  have hcard : Nat.card k₀ ^ m = ringChar k₀ ^ n := by
    rw [card_eq_ringChar_pow_frobeniusExponent, ← pow_mul]
  have hq : 2 ≤ ringChar k₀ ^ n := by
    rw [← hcard]
    exact (Nat.le_self_pow (by omega) _).trans' (Finite.one_lt_card (α := k₀))
  have hk : (ringChar k₀ : k) = 0 := by
    rw [← map_natCast (algebraMap k₀ k), ringChar.Nat.cast_ringChar, map_zero]
  have hbase := isOfCharacteristic_of_hom_spec σ
  have hS : (ringChar k₀ : Γ(S.left, ⊤)) = 0 := hbase.of_hom S.hom
  let b := (Spec (.of k)).iterateFrobenius hp hbase n
  let q := S.left.iterateFrobenius hp hS n
  let β := iterateFrobeniusOfPrime k hp hk n
  have hb : b = Spec.map (CommRingCat.ofHom β) := iterateFrobenius_Spec hp _ hk hbase n
  have hbmap (r : k) : β r = r ^ Nat.card k₀ ^ m := by
    rw [hcard]
    rfl
  let e : k ≃+* k := RingEquiv.ofBijective β ⟨β.injective, fun r ↦ by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq r (pow_pos hp.pos n)
    exact ⟨a, ha⟩⟩
  let : IsIso (CommRingCat.ofHom β) := e.toCommRingCatIso.isIso_hom
  let : IsIso b := hb ▸ inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom β)))
  have hbσ : b ≫ σ = σ := by
    rw [hb]
    change Spec.map (CommRingCat.ofHom β) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    change β (algebraMap k₀ k r) = algebraMap k₀ k r
    rw [hbmap, ← map_pow, pow_card_pow_eq]
  have hbInvσ : inv b ≫ σ = σ := calc
    _ = inv b ≫ b ≫ σ := congrArg (inv b ≫ ·) hbσ.symm
    _ = σ := by simp
  let τ := hΦ.isPullback.lift p (S.hom ≫ inv b) (by
    rw [Category.assoc, hbInvσ, hΦ.isPullback.w])
  have ht₁ : τ ≫ p = p := hΦ.isPullback.lift_fst _ _ _
  have ht₂ : τ ≫ S.hom = S.hom ≫ inv b := hΦ.isPullback.lift_snd _ _ _
  obtain ⟨F₀, hF₀, hpΦ⟩ := hΦ.exists_isFrobenius
  let G := End.asHom (End.of F₀ ^ m)
  have hG : G.IsFrobenius (Nat.card k₀ ^ m) := hF₀.pow f₀ m
  have hqF : q.IsFrobenius (Nat.card k₀ ^ m) := by
    rw [hcard]
    exact isFrobenius_iterateFrobenius hp S.left hS n
  have hqp : q ≫ p = p ≫ G := by
    refine S.left.affineOpenCover.openCover.hom_ext _ _ fun i ↦ ?_
    let t := S.left.affineOpenCover.f i
    obtain ⟨χ, hχ⟩ := exists_ringHom_pow_card_pow (t ≫ p ≫ f₀) m
    change t ≫ q ≫ p = t ≫ p ≫ G
    rw [← Category.assoc, hqF t χ hχ, ← Category.assoc t p G, hG (t ≫ p) χ hχ,
      Category.assoc]
  have hfactor : (frobeniusIterate Φ m).left = τ ≫ q := by
    apply hΦ.isPullback.hom_ext
    · rw [Category.assoc, hqp, ← Category.assoc, ht₁, frobeniusIterate_left]
      exact End.asHom_pow_comp_eq_comp_asHom_pow hpΦ m
    · rw [Over.w, Category.assoc, ← comp_iterateFrobenius hp S.hom hbase hS n]
      change S.hom = τ ≫ S.hom ≫ b
      rw [← Category.assoc, ht₂, Category.assoc]
      simp
  have hqStalk (z : S.left) :
      (maximalIdeal (S.left.presheaf.stalk (q z))).map (q.stalkMap z).hom ≤
        maximalIdeal (S.left.presheaf.stalk z) ^ 2 := by
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    have he := stalkMap_iterateFrobenius_apply hp S.left hS n z r
    change q.stalkMap z r ∈ maximalIdeal (S.left.presheaf.stalk z) ^ 2
    exact he.symm ▸ Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow hr _)
  let contracts (f : S.left ⟶ S.left) :=
    (maximalIdeal (S.left.presheaf.stalk (f x))).map (f.stalkMap x).hom ≤
      maximalIdeal (S.left.presheaf.stalk x) ^ 2
  change contracts (frobeniusIterate Φ m).left
  rw [hfactor]
  dsimp only [contracts]
  rw [Scheme.Hom.stalkMap_comp]
  change (maximalIdeal (S.left.presheaf.stalk (q (τ x)))).map
    ((τ.stalkMap x).hom.comp (q.stalkMap (τ x)).hom) ≤ _
  rw [← Ideal.map_map]
  refine (Ideal.map_mono (hqStalk (τ x))).trans ?_
  rw [Ideal.map_pow, pow_two, pow_two]
  exact mul_le_mul' (map_maximalIdeal_stalkMap_le τ x) (map_maximalIdeal_stalkMap_le τ x)

/-- For a correspondence with étale first leg, the Frobenius-twisted second leg satisfies the
stalk ideal comparison with exponent one at every source point. -/
theorem map_maximalIdeal_stalkMap_etale_frobenius
    {k₀ k : Type u} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
    {S : Over (Spec (.of k))} {S₀ : Scheme.{u}} {f₀ : S₀ ⟶ Spec (.of k₀)}
    {p : S.left ⟶ S₀} {Φ : S ⟶ S} (hΦ : IsModelFrobenius Φ f₀ p)
    {T : Scheme.{u}} (c₁ d : T ⟶ S.left) [Etale c₁] {m : ℕ} (hm : 1 ≤ m) (x : T) :
    (maximalIdeal (S.left.presheaf.stalk ((d ≫ (frobeniusIterate Φ m).left) x))).map
      ((d ≫ (frobeniusIterate Φ m).left).stalkMap x).hom ≤
      ((maximalIdeal (S.left.presheaf.stalk (c₁ x))).map (c₁.stalkMap x).hom) ^ 2 := by
  let g := (frobeniusIterate Φ m).left
  rw [FormallyUnramified.map_maximalIdeal_stalkMap c₁, Scheme.Hom.stalkMap_comp]
  change (maximalIdeal (S.left.presheaf.stalk (g (d x)))).map
    ((d.stalkMap x).hom.comp (g.stalkMap (d x)).hom) ≤ _
  rw [← Ideal.map_map]
  refine (Ideal.map_mono (modelFrobeniusStalkContraction hΦ hm (d x))).trans ?_
  rw [Ideal.map_pow, pow_two, pow_two]
  exact mul_le_mul' (map_maximalIdeal_stalkMap_le d x) (map_maximalIdeal_stalkMap_le d x)

end AlgebraicGeometry.ProEtale.CondensedRing
