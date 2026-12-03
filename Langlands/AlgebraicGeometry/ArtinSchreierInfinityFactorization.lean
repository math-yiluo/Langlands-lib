import Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover
import WeilConjectures.AlgebraicGeometry.Morphisms.FrobeniusExistence
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

/-!
# Factorization of the Artin–Schreier covering near infinity

Let `k` be a finite field with `q` elements, `Y₀` a scheme over `k` and `z` a function on `Y₀`.
On the relative affine line `𝔸¹_{Y₀}` with coordinate `x`, the function `r = z / x` on the open
`W₁ = D(x)` pulls the covering `β : E ⟶ 𝔸¹_k` of
`Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover` back to a finite covering of `W₁`.
This file shows that this base change is the base change of the `q`-power Frobenius of `E`
along a morphism `μ : M ⟶ E` from an open `M` of `𝔸¹_{Y₀}`. So its composite with the
projection to `Y₀` factors as a universal homeomorphism followed by a smooth morphism.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry

section Frobenius

variable {k : Type u} [Field k] [Fintype k]

variable (k) in
/-- The exponent `n` with `#k = p ^ n`, for `p` the characteristic of `k`. -/
def cardExponent : ℕ := ((FiniteField.card k (ringChar k)).choose : ℕ)

lemma ringChar_prime : (ringChar k).Prime := (FiniteField.card k (ringChar k)).choose_spec.1

lemma card_eq_ringChar_pow : Fintype.card k = ringChar k ^ cardExponent k :=
  (FiniteField.card k (ringChar k)).choose_spec.2

omit [Fintype k] in
lemma ringChar_appTop_eq_zero {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    ((ringChar k : ℕ) : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom, ringChar.Nat.cast_ringChar,
    map_zero]

/-- The `q`-power Frobenius of a scheme over `Spec k`, `q = #k`: the identity on points and
`s ↦ s ^ q` on functions. -/
def frobeniusOver {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : X ⟶ X :=
  X.iterateFrobenius ringChar_prime (ringChar_appTop_eq_zero f) (cardExponent k)

lemma isFrobenius_frobeniusOver {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    (frobeniusOver f).IsFrobenius (Nat.card k) := by
  rw [Nat.card_eq_fintype_card, card_eq_ringChar_pow]
  exact Scheme.isFrobenius_iterateFrobenius ringChar_prime X _ _

@[reassoc (attr := simp)]
lemma frobeniusOver_comp {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : frobeniusOver f ≫ f = f :=
  (isFrobenius_frobeniusOver f).comp_eq f

instance {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : IsUniversalHomeomorphism (frobeniusOver f) :=
  (isFrobenius_frobeniusOver f).isUniversalHomeomorphism f

lemma frobeniusOver_appTop {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (s : Γ(X, ⊤)) :
    (frobeniusOver f).appTop s = s ^ Fintype.card k := by
  rw [card_eq_ringChar_pow]
  exact Scheme.iterateFrobenius_app_apply _ _ _ _ _ _

end Frobenius

section Ring

variable {k : Type*} [Field k] [Fintype k] {R : Type*} [CommRing R] [Algebra k R]

lemma one_sub_pow_card_sub_one_pow_card (x : R) :
    (1 - x ^ (Fintype.card k - 1)) ^ Fintype.card k =
      1 - (x ^ Fintype.card k) ^ (Fintype.card k - 1) := by
  have h := aeval_pow_card (k := k) (1 - Polynomial.X ^ (Fintype.card k - 1)) x
  simpa using h

omit [Algebra k R] in
lemma mul_pow_card_sub_one_sub (s z : R) :
    s * (s ^ (Fintype.card k - 1) - z ^ (Fintype.card k - 1)) =
      s ^ Fintype.card k - z ^ (Fintype.card k - 1) * s := by
  rw [mul_sub, mul_comm s (s ^ _), pow_card_sub_one_mul_self, mul_comm]

omit [Algebra k R] in
/-- If `s ^ q - z ^ (q - 1) s` is a unit, then so is `s`. -/
lemma isUnit_of_isUnit_pow_card_sub {s z : R}
    (h : IsUnit (s ^ Fintype.card k - z ^ (Fintype.card k - 1) * s)) : IsUnit s := by
  rw [← mul_pow_card_sub_one_sub] at h
  exact isUnit_of_mul_isUnit_left h

omit [Algebra k R] in
/-- If `s ^ q - z ^ (q - 1) s` is a unit and `U s = z`, then `1 - U ^ (q - 1)` is a unit. -/
lemma isUnit_one_sub_pow_of_isUnit_pow_card_sub {s z U : R}
    (h : IsUnit (s ^ Fintype.card k - z ^ (Fintype.card k - 1) * s)) (hU : U * s = z) :
    IsUnit (1 - U ^ (Fintype.card k - 1)) := by
  rw [← mul_pow_card_sub_one_sub] at h
  refine isUnit_of_mul_isUnit_left (y := s ^ (Fintype.card k - 1)) ?_
  rw [sub_mul, one_mul, ← mul_pow, hU]
  exact isUnit_of_mul_isUnit_right h

/-- If `s (1 - u ^ (q - 1)) = x`, then `s ^ q - (s u ^ q) ^ (q - 1) s = x ^ q`. -/
lemma pow_card_sub_mul_pow_eq {s u x : R} (h : s * (1 - u ^ (Fintype.card k - 1)) = x) :
    s ^ Fintype.card k - (s * u ^ Fintype.card k) ^ (Fintype.card k - 1) * s =
      x ^ Fintype.card k := by
  calc s ^ Fintype.card k - (s * u ^ Fintype.card k) ^ (Fintype.card k - 1) * s
      = s ^ Fintype.card k * (1 - (u ^ Fintype.card k) ^ (Fintype.card k - 1)) := by
        rw [mul_pow, mul_right_comm, pow_card_sub_one_mul_self]
        ring
    _ = s ^ Fintype.card k * (1 - u ^ (Fintype.card k - 1)) ^ Fintype.card k := by
        rw [one_sub_pow_card_sub_one_pow_card (k := k)]
    _ = x ^ Fintype.card k := by rw [← mul_pow, h]

end Ring

section Factorization

variable {k : Type u} [Field k] [Fintype k] {Y₀ : Scheme.{u}}

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

variable (Y₀) in
/-- The coordinate of the relative affine line `𝔸¹_{Y₀}`. -/
abbrev relCoord : Γ(𝔸(PUnit.{u + 1}; Y₀), ⊤) := AffineSpace.coord Y₀ PUnit.unit

/-- The pullback of a function `z` on `Y₀` to `𝔸¹_{Y₀}`. -/
abbrev relPull (z : Γ(Y₀, ⊤)) : Γ(𝔸(PUnit.{u + 1}; Y₀), ⊤) := (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z

lemma appTop_relPull {T : Scheme.{u}} (g : T ⟶ 𝔸(PUnit.{u + 1}; Y₀)) (z : Γ(Y₀, ⊤)) :
    g.appTop (relPull z) = (g ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

variable (Y₀) in
/-- The open `W₁ = D(x)` of `𝔸¹_{Y₀}`. -/
abbrev infinityFactorSource : (𝔸(PUnit.{u + 1}; Y₀)).Opens :=
  (𝔸(PUnit.{u + 1}; Y₀)).basicOpen (relCoord Y₀)

variable (c : Y₀ ⟶ Spec (.of k)) (z : Γ(Y₀, ⊤))

/-- The morphism `ζ : W₁ ⟶ 𝔸¹_k`, the point `r = z / x`. -/
def infinityFactorZeta : (infinityFactorSource Y₀).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector ((infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c)
    fun _ ↦ Ring.inverse ((infinityFactorSource Y₀).ι.appTop (relCoord Y₀)) *
      (infinityFactorSource Y₀).ι.appTop (relPull z)

omit [Fintype k] in
@[reassoc (attr := simp)]
lemma infinityFactorZeta_over :
    infinityFactorZeta c z ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c :=
  AffineSpace.homOfVector_over _ _

lemma isUnit_comp_infinityFactorSource_ι_appTop {T : Scheme.{u}}
    (w : T ⟶ (infinityFactorSource Y₀).toScheme) :
    IsUnit ((w ≫ (infinityFactorSource Y₀).ι).appTop (relCoord Y₀)) :=
  isUnit_comp_basicOpen_ι_appTop _ _

omit [Fintype k] in
/-- At a point `w` of `W₁`: `r x = z`. -/
lemma comp_infinityFactorZeta_appTop_mul {T : Scheme.{u}}
    (w : T ⟶ (infinityFactorSource Y₀).toScheme) :
    (w ≫ infinityFactorZeta c z).appTop (lineCoord k) *
        (w ≫ (infinityFactorSource Y₀).ι).appTop (relCoord Y₀) =
      (w ≫ (infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z := by
  have hx := isUnit_comp_infinityFactorSource_ι_appTop (𝟙 (infinityFactorSource Y₀).toScheme)
  rw [Category.id_comp] at hx
  have h : Ring.inverse ((infinityFactorSource Y₀).ι.appTop (relCoord Y₀)) *
      (infinityFactorSource Y₀).ι.appTop (relPull z) *
        (infinityFactorSource Y₀).ι.appTop (relCoord Y₀) =
      (infinityFactorSource Y₀).ι.appTop (relPull z) := by
    rw [mul_right_comm, Ring.inverse_mul_cancel _ hx, one_mul]
  have h' := congrArg (fun s ↦ w.appTop s) h
  simp only [map_mul] at h'
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityFactorZeta,
    AffineSpace.homOfVector_appTop_coord, relPull, map_mul] using h'

/-- The function `s ^ q - z ^ (q - 1) s` on `𝔸¹_{Y₀}` (coordinate `s`), which is a unit exactly
where `s` and `1 - (z / s) ^ (q - 1)` are. -/
def infinityFactorBaseUnit : Γ(𝔸(PUnit.{u + 1}; Y₀), ⊤) :=
  relCoord Y₀ ^ Fintype.card k - relPull z ^ (Fintype.card k - 1) * relCoord Y₀

variable (k) in
/-- The open `M ⊆ 𝔸¹_{Y₀}` where `s ^ q - z ^ (q - 1) s` is a unit. -/
abbrev infinityFactorBase : (𝔸(PUnit.{u + 1}; Y₀)).Opens :=
  (𝔸(PUnit.{u + 1}; Y₀)).basicOpen (infinityFactorBaseUnit (k := k) z)

omit [Field k] in
lemma appTop_infinityFactorBaseUnit {T : Scheme.{u}} (g : T ⟶ 𝔸(PUnit.{u + 1}; Y₀)) :
    g.appTop (infinityFactorBaseUnit (k := k) z) = g.appTop (relCoord Y₀) ^ Fintype.card k -
      (g ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z ^ (Fintype.card k - 1) *
        g.appTop (relCoord Y₀) := by
  rw [infinityFactorBaseUnit, map_sub, map_mul, map_pow, map_pow, appTop_relPull]

omit [Field k] in
lemma isUnit_infinityFactorBase_appTop {T : Scheme.{u}}
    (m : T ⟶ (infinityFactorBase k z).toScheme) :
    IsUnit ((m ≫ (infinityFactorBase k z).ι).appTop (relCoord Y₀) ^ Fintype.card k -
      (m ≫ (infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z ^
        (Fintype.card k - 1) * (m ≫ (infinityFactorBase k z).ι).appTop (relCoord Y₀)) := by
  have h := isUnit_comp_basicOpen_ι_appTop (infinityFactorBaseUnit (k := k) z) m
  rwa [appTop_infinityFactorBaseUnit, Category.assoc] at h

/-- The point `U = z / s` of `𝔸¹_k` on `M`. -/
def infinityFactorBasePoint : (infinityFactorBase k z).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector ((infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c)
    fun _ ↦ Ring.inverse ((infinityFactorBase k z).ι.appTop (relCoord Y₀)) *
      (infinityFactorBase k z).ι.appTop (relPull z)

lemma isUnit_comp_infinityFactorBase_ι_appTop {T : Scheme.{u}}
    (m : T ⟶ (infinityFactorBase k z).toScheme) :
    IsUnit ((m ≫ (infinityFactorBase k z).ι).appTop (relCoord Y₀)) :=
  isUnit_of_isUnit_pow_card_sub (isUnit_infinityFactorBase_appTop z m)

/-- At a point `m` of `M`: `U s = z`. -/
lemma comp_infinityFactorBasePoint_appTop_mul {T : Scheme.{u}}
    (m : T ⟶ (infinityFactorBase k z).toScheme) :
    (m ≫ infinityFactorBasePoint c z).appTop (lineCoord k) *
        (m ≫ (infinityFactorBase k z).ι).appTop (relCoord Y₀) =
      (m ≫ (infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z := by
  have hs := isUnit_comp_infinityFactorBase_ι_appTop z (𝟙 (infinityFactorBase k z).toScheme)
  rw [Category.id_comp] at hs
  have h : Ring.inverse ((infinityFactorBase k z).ι.appTop (relCoord Y₀)) *
      (infinityFactorBase k z).ι.appTop (relPull z) *
        (infinityFactorBase k z).ι.appTop (relCoord Y₀) =
      (infinityFactorBase k z).ι.appTop (relPull z) := by
    rw [mul_right_comm, Ring.inverse_mul_cancel _ hs, one_mul]
  have h' := congrArg (fun s ↦ m.appTop s) h
  simp only [map_mul] at h'
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityFactorBasePoint,
    AffineSpace.homOfVector_appTop_coord, relPull, map_mul] using h'

lemma isUnit_infinityFactorBasePoint :
    IsUnit (1 - (infinityFactorBasePoint c z).appTop (lineCoord k) ^ (Fintype.card k - 1)) := by
  have h := comp_infinityFactorBasePoint_appTop_mul c z (𝟙 (infinityFactorBase k z).toScheme)
  have hu := isUnit_infinityFactorBase_appTop z (𝟙 (infinityFactorBase k z).toScheme)
  simp only [Category.id_comp] at h hu
  exact isUnit_one_sub_pow_of_isUnit_pow_card_sub hu h

/-- The morphism `μ : M ⟶ E`, `U = z / s`. -/
def infinityFactorBaseMap : (infinityFactorBase k z).toScheme ⟶ (infinityCoverSource k).toScheme :=
  infinityCoverSourceLift (infinityFactorBasePoint c z) (isUnit_infinityFactorBasePoint c z)

@[reassoc]
lemma infinityFactorBaseMap_ι :
    infinityFactorBaseMap c z ≫ (infinityCoverSource k).ι = infinityFactorBasePoint c z :=
  infinityCoverSourceLift_ι _ _

@[reassoc (attr := simp)]
lemma infinityFactorBaseMap_over :
    infinityFactorBaseMap c z ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c := by
  rw [infinityFactorBaseMap_ι_assoc, infinityFactorBasePoint, AffineSpace.homOfVector_over]

variable (k) in
/-- The `q`-power Frobenius `Φ : E ⟶ E`, `u ↦ u ^ q`. -/
abbrev infinityCoverFrobenius :
    (infinityCoverSource k).toScheme ⟶ (infinityCoverSource k).toScheme :=
  frobeniusOver ((infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))

omit [Field k] [Fintype k] in
@[reassoc (attr := simp)]
lemma infinityCoverFrobenius_over {k : Type u} [Field k] [Fintype k] :
    infinityCoverFrobenius k ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) :=
  frobeniusOver_comp _

omit [Field k] [Fintype k] in
lemma comp_infinityCoverFrobenius_ι_appTop {T : Scheme.{u}}
    {k : Type u} [Field k] [Fintype k] (e : T ⟶ (infinityCoverSource k).toScheme) :
    (e ≫ infinityCoverFrobenius k ≫ (infinityCoverSource k).ι).appTop (lineCoord k) =
      (e ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ Fintype.card k := by
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, frobeniusOver_appTop, map_pow]

/-- The covering `N = E ×_{Φ, E, μ} M`. -/
abbrev infinityFactorCover : Scheme.{u} :=
  pullback (infinityCoverFrobenius k) (infinityFactorBaseMap c z)

/-- The defining relation of `N` at a point `n`: `u ^ q s = z`. -/
lemma infinityFactorCover_relation {T : Scheme.{u}} (n : T ⟶ infinityFactorCover c z) :
    (n ≫ pullback.fst _ _ ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ Fintype.card k *
        (n ≫ pullback.snd _ _ ≫ (infinityFactorBase k z).ι).appTop (relCoord Y₀) =
      (n ≫ pullback.snd _ _ ≫ (infinityFactorBase k z).ι ≫
        𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z := by
  have h := comp_infinityFactorBasePoint_appTop_mul c z
    (n ≫ pullback.snd (infinityCoverFrobenius k) (infinityFactorBaseMap c z))
  have hΦ := comp_infinityCoverFrobenius_ι_appTop
    (n ≫ pullback.fst (infinityCoverFrobenius k) (infinityFactorBaseMap c z))
  rw [← infinityFactorBaseMap_ι, ← Category.assoc, Category.assoc n, ← pullback.condition]
    at h
  simp only [Category.assoc] at h hΦ
  rw [hΦ] at h
  exact h

lemma isUnit_infinityFactorCoverCoord :
    IsUnit ((AffineSpace.homOfVector
      (pullback.snd _ _ ≫ (infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)
      fun _ ↦ (pullback.snd (infinityCoverFrobenius k) (infinityFactorBaseMap c z) ≫
          (infinityFactorBase k z).ι).appTop (relCoord Y₀) *
        (pullback.fst (infinityCoverFrobenius k) (infinityFactorBaseMap c z) ≫
          (infinityCoverSource k).ι).appTop (infinityCoverUnit k)).appTop (relCoord Y₀)) := by
  rw [AffineSpace.homOfVector_appTop_coord]
  exact (isUnit_comp_infinityFactorBase_ι_appTop z _).mul (isUnit_appTop_infinityCoverUnit _)

/-- The morphism `κ : N ⟶ W₁`, the point `x = s (1 - u ^ (q - 1))`. -/
def infinityFactorCoverMap : infinityFactorCover c z ⟶ (infinityFactorSource Y₀).toScheme :=
  basicOpenLift (AffineSpace.homOfVector
      (pullback.snd _ _ ≫ (infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)
      fun _ ↦ (pullback.snd (infinityCoverFrobenius k) (infinityFactorBaseMap c z) ≫
          (infinityFactorBase k z).ι).appTop (relCoord Y₀) *
        (pullback.fst (infinityCoverFrobenius k) (infinityFactorBaseMap c z) ≫
          (infinityCoverSource k).ι).appTop (infinityCoverUnit k))
    (relCoord Y₀) (isUnit_infinityFactorCoverCoord c z)

@[reassoc (attr := simp)]
lemma infinityFactorCoverMap_over :
    infinityFactorCoverMap c z ≫ (infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ =
      pullback.snd _ _ ≫ (infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ := by
  rw [infinityFactorCoverMap, basicOpenLift_ι_assoc, AffineSpace.homOfVector_over]

/-- The coordinate of `κ` at a point `n` of `N`: `x = s (1 - u ^ (q - 1))`. -/
lemma comp_infinityFactorCoverMap_appTop {T : Scheme.{u}} (n : T ⟶ infinityFactorCover c z) :
    (n ≫ infinityFactorCoverMap c z ≫ (infinityFactorSource Y₀).ι).appTop (relCoord Y₀) =
      (n ≫ pullback.snd _ _ ≫ (infinityFactorBase k z).ι).appTop (relCoord Y₀) *
        (1 - (n ≫ pullback.fst _ _ ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^
          (Fintype.card k - 1)) := by
  rw [infinityFactorCoverMap, basicOpenLift_ι, ← appTop_infinityCoverUnit, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, map_mul]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The square `N ⟶ E`, `N ⟶ W₁` over `β` and `ζ` commutes. -/
lemma infinityFactorCover_comm :
    pullback.fst _ _ ≫ infinityCoverMap k =
      infinityFactorCoverMap c z ≫ infinityFactorZeta c z := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, infinityCoverMap_over, ← infinityCoverFrobenius_over,
      pullback.condition_assoc, infinityFactorBaseMap_over, Category.assoc,
      infinityFactorZeta_over, infinityFactorCoverMap_over_assoc]
  · have hβ := comp_infinityCoverMap_appTop_mul
      (pullback.fst (infinityCoverFrobenius k) (infinityFactorBaseMap c z))
    have hζ := comp_infinityFactorZeta_appTop_mul c z (infinityFactorCoverMap c z)
    have hκ := comp_infinityFactorCoverMap_appTop c z (𝟙 _)
    have hN := infinityFactorCover_relation c z (𝟙 _)
    have hs := isUnit_comp_infinityFactorBase_ι_appTop z
      (pullback.snd (infinityCoverFrobenius k) (infinityFactorBaseMap c z))
    have hv := isUnit_one_sub_pow_infinityCoverSource
      (pullback.fst (infinityCoverFrobenius k) (infinityFactorBaseMap c z))
    simp only [Category.id_comp] at hκ hN
    rw [infinityFactorCoverMap_over, hκ] at hζ
    rw [← hN] at hζ
    have h₁ : (infinityFactorCoverMap c z ≫ infinityFactorZeta c z).appTop (lineCoord k) *
        (1 - (pullback.fst _ _ ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^
          (Fintype.card k - 1)) =
        (pullback.fst _ _ ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^
          Fintype.card k := by
      refine hs.mul_right_cancel ?_
      rw [← hζ]
      ring
    exact hv.mul_right_cancel (hβ.trans h₁.symm)

section Lift

variable {T : Scheme.{u}} {e : T ⟶ (infinityCoverSource k).toScheme}
  {w : T ⟶ (infinityFactorSource Y₀).toScheme}

variable (e w) in
/-- The coordinate `s = x / (1 - u ^ (q - 1))` of the lift of a point `(u, x)` of the
pullback of `β` along `ζ`. -/
def infinityFactorLiftCoord : Γ(T, ⊤) :=
  (w ≫ (infinityFactorSource Y₀).ι).appTop (relCoord Y₀) *
    Ring.inverse (1 - (e ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ (Fintype.card k - 1))

omit [Field k] [Fintype k] in
lemma infinityFactorLiftCoord_mul {k : Type u} [Field k] [Fintype k]
    {e : T ⟶ (infinityCoverSource k).toScheme} :
    infinityFactorLiftCoord e w *
        (1 - (e ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ (Fintype.card k - 1)) =
      (w ≫ (infinityFactorSource Y₀).ι).appTop (relCoord Y₀) := by
  rw [infinityFactorLiftCoord, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_one_sub_pow_infinityCoverSource e), mul_one]

lemma isUnit_infinityFactorLiftCoord : IsUnit (infinityFactorLiftCoord e w) := by
  have h := isUnit_comp_infinityFactorSource_ι_appTop w
  rw [← infinityFactorLiftCoord_mul (e := e)] at h
  exact isUnit_of_mul_isUnit_left h

lemma infinityFactorLift_z (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    (w ≫ (infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z =
      infinityFactorLiftCoord e w *
        (e ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ Fintype.card k := by
  have hβ := comp_infinityCoverMap_appTop_mul e
  have hζ := comp_infinityFactorZeta_appTop_mul c z w
  rw [← h] at hζ
  rw [← hζ, ← infinityFactorLiftCoord_mul (e := e) (w := w), ← hβ]
  ring

variable (e w) in
/-- The point `s` of `𝔸¹_{Y₀}` attached to a point of the pullback of `β` along `ζ`. -/
def infinityFactorLiftPoint : T ⟶ 𝔸(PUnit.{u + 1}; Y₀) :=
  AffineSpace.homOfVector (w ≫ (infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)
    fun _ ↦ infinityFactorLiftCoord e w

lemma isUnit_infinityFactorLiftPoint (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    IsUnit ((infinityFactorLiftPoint e w).appTop (infinityFactorBaseUnit (k := k) z)) := by
  rw [appTop_infinityFactorBaseUnit, infinityFactorLiftPoint, AffineSpace.homOfVector_over,
    AffineSpace.homOfVector_appTop_coord, infinityFactorLift_z c z h]
  let _ := (constantsHom k (w ≫ (infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫
    c)).toAlgebra
  rw [pow_card_sub_mul_pow_eq (k := k) infinityFactorLiftCoord_mul]
  exact (isUnit_comp_infinityFactorSource_ι_appTop w).pow _

/-- The point of `M` attached to a point of the pullback of `β` along `ζ`. -/
def infinityFactorLiftBase (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    T ⟶ (infinityFactorBase k z).toScheme :=
  basicOpenLift (infinityFactorLiftPoint e w) _ (isUnit_infinityFactorLiftPoint c z h)

@[reassoc]
lemma infinityFactorLiftBase_ι (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    infinityFactorLiftBase c z h ≫ (infinityFactorBase k z).ι = infinityFactorLiftPoint e w :=
  basicOpenLift_ι _ _ _

lemma infinityFactorLift_condition (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    e ≫ infinityCoverFrobenius k = infinityFactorLiftBase c z h ≫ infinityFactorBaseMap c z := by
  refine infinityCoverSource_hom_ext ?_ ?_
  · simp only [Category.assoc, infinityCoverFrobenius_over, infinityFactorBaseMap_over,
      infinityFactorLiftBase_ι_assoc, infinityFactorLiftPoint, AffineSpace.homOfVector_over_assoc]
    rw [← infinityCoverMap_over, reassoc_of% h, infinityFactorZeta_over]
  · have hU := comp_infinityFactorBasePoint_appTop_mul c z (infinityFactorLiftBase c z h)
    rw [infinityFactorLiftBase_ι, infinityFactorLiftBase_ι_assoc, infinityFactorLiftPoint,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_over,
      infinityFactorLift_z c z h] at hU
    rw [Category.assoc, Category.assoc, infinityFactorBaseMap_ι,
      comp_infinityCoverFrobenius_ι_appTop]
    refine (isUnit_infinityFactorLiftCoord (e := e) (w := w)).mul_right_cancel ?_
    rw [hU, mul_comm]

/-- The point of `N` attached to a point of the pullback of `β` along `ζ`. -/
def infinityFactorLift (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    T ⟶ infinityFactorCover c z :=
  pullback.lift e (infinityFactorLiftBase c z h) (infinityFactorLift_condition c z h)

lemma infinityFactorLift_fst (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    infinityFactorLift c z h ≫ pullback.fst _ _ = e :=
  pullback.lift_fst _ _ _

lemma infinityFactorLift_comp_infinityFactorCoverMap
    (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z) :
    infinityFactorLift c z h ≫ infinityFactorCoverMap c z = w := by
  rw [← cancel_mono (infinityFactorSource Y₀).ι]
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · simp only [Category.assoc, infinityFactorCoverMap_over, infinityFactorLift,
      pullback.lift_snd_assoc, infinityFactorLiftBase_ι_assoc, infinityFactorLiftPoint,
      AffineSpace.homOfVector_over]
  · rw [Category.assoc, comp_infinityFactorCoverMap_appTop, infinityFactorLift,
      pullback.lift_snd_assoc, pullback.lift_fst_assoc, infinityFactorLiftBase_ι,
      infinityFactorLiftPoint, AffineSpace.homOfVector_appTop_coord]
    exact infinityFactorLiftCoord_mul

lemma eq_infinityFactorLift (h : e ≫ infinityCoverMap k = w ≫ infinityFactorZeta c z)
    (n : T ⟶ infinityFactorCover c z) (h₁ : n ≫ pullback.fst _ _ = e)
    (h₂ : n ≫ infinityFactorCoverMap c z = w) : n = infinityFactorLift c z h := by
  refine pullback.hom_ext ?_ ?_
  · rw [h₁, infinityFactorLift_fst]
  · rw [infinityFactorLift, pullback.lift_snd, ← cancel_mono (infinityFactorBase k z).ι,
      infinityFactorLiftBase_ι]
    refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
    · rw [infinityFactorLiftPoint, AffineSpace.homOfVector_over, ← h₂]
      simp only [Category.assoc, infinityFactorCoverMap_over]
    · rw [infinityFactorLiftPoint, AffineSpace.homOfVector_appTop_coord]
      have hκ := comp_infinityFactorCoverMap_appTop c z n
      simp only [← Category.assoc, h₂, h₁] at hκ
      refine (isUnit_one_sub_pow_infinityCoverSource e).mul_right_cancel ?_
      rw [← hκ, infinityFactorLiftCoord_mul]

end Lift

/-- **The base change of `β` along `ζ = z / x`** is the covering `N = E ×_{Φ, E, μ} M`, with
`κ : N ⟶ W₁` the point `x = s (1 - u ^ (q - 1))`. -/
theorem isPullback_infinityFactorCover :
    IsPullback (pullback.fst (infinityCoverFrobenius k) (infinityFactorBaseMap c z))
      (infinityFactorCoverMap c z) (infinityCoverMap k) (infinityFactorZeta c z) :=
  ⟨⟨infinityFactorCover_comm c z⟩, ⟨PullbackCone.IsLimit.mk (infinityFactorCover_comm c z)
    (fun s ↦ infinityFactorLift c z s.condition)
    (fun s ↦ infinityFactorLift_fst c z s.condition)
    (fun s ↦ infinityFactorLift_comp_infinityFactorCoverMap c z s.condition)
    (fun s n h₁ h₂ ↦ eq_infinityFactorLift c z s.condition n h₁ h₂)⟩⟩

instance : IsFinite (infinityFactorCoverMap c z) :=
  MorphismProperty.of_isPullback (isPullback_infinityFactorCover c z) inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance : IsUniversalHomeomorphism
    (pullback.snd (infinityCoverFrobenius k) (infinityFactorBaseMap c z)) :=
  MorphismProperty.pullback_snd (P := @IsUniversalHomeomorphism.{u}) _ _ inferInstance

instance : Smooth ((infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) := inferInstance

end Factorization

end Langlands.AlgebraicGeometry
