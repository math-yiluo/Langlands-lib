import WeilConjectures.FourierTransform.ArtinSchreier
import Langlands.AlgebraicGeometry.EtaleIsotypicExtensionByZero
import WeilConjectures.Mathlib.AlgebraicGeometry.Restrict
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Artin–Schreier covering near infinity

Let `k` be a finite field with `q` elements. On the affine line `𝔸¹_k` with coordinate `u`, let
`E` be the open where `v = 1 - u ^ (q - 1)` is invertible, and let `β : E ⟶ 𝔸¹_k` be
`r = u ^ q / v`. Away from `r = 0` the coordinate `t = 1 / u` satisfies `t ^ q - t = 1 / r`, so
`β` is the Artin–Schreier covering pulled back along `r ↦ 1 / r`; above `r = 0` it is totally
ramified (`u ^ q = 0`). The translations `t ↦ t + a` become `u ↦ u / (1 + a u)`, which are
defined on all of `E`.

Main results:

* `isFinite_infinityCoverMap`: `β` is finite.
* `infinityCoverAction_comp_infinityCoverMap`, `infinityCoverAction_add`: `k` acts on `E` over
  `𝔸¹_k` by `σ_a : u ↦ u / (1 + a u)`, additively.
* `isPullback_infinityCoverOpenInv`: over the open `r ≠ 0`, `β` is the base change of the
  Artin–Schreier map `x ↦ x ^ q - x` along `w = 1 / r`, with `t = 1 / u` as the upper
  horizontal map; `infinityCoverOpenAction_comp_infinityCoverOpenInv`: the action becomes the
  translations `t ↦ t + a`.
* `infinityCover_unique_geometricFiber`: above every geometric point outside `r ≠ 0` there is
  exactly one geometric point of `E`.
* `nonempty_iso_lowerShriek_artinSchreierSheaf_infinityCoverBaseInv`: for a character `ψ` of `k`
  with `ψ(c) - 1` a unit, the extension by zero across `r = 0` of the Artin–Schreier sheaf
  `w^* ℒ_ψ` is isomorphic to the `ψ`-isotypic component of `β_* Λ`.

The function `r = u ^ q / (1 - u ^ (q - 1))` is the one-variable form of the local expression
`ξ = τ ^ q y / (1 - τ ^ (q - 1))` of the Artin–Schreier covering near infinity used by N. Katz
and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ. Math.
IHÉS 62 (1985), in the proof of Théorème (2.4.1) (after Lemme (2.4.2)).
-/
universe u

open CategoryTheory Limits

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry

section BasicOpenLift

variable {T X : Scheme.{u}}

lemma range_subset_range_basicOpen_ι (g : T ⟶ X) (b : Γ(X, ⊤)) (h : IsUnit (g.appTop b)) :
    Set.range g ⊆ Set.range (X.basicOpen b).ι := by
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hy : y ∈ g ⁻¹ᵁ X.basicOpen b := by
    rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ h]
    trivial
  exact hy

/-- A morphism on which the global section `b` becomes a unit factors through the basic open
of `b`. -/
def basicOpenLift (g : T ⟶ X) (b : Γ(X, ⊤)) (h : IsUnit (g.appTop b)) : T ⟶ X.basicOpen b :=
  IsOpenImmersion.lift (X.basicOpen b).ι g (range_subset_range_basicOpen_ι g b h)

@[reassoc (attr := simp)]
lemma basicOpenLift_ι (g : T ⟶ X) (b : Γ(X, ⊤)) (h : IsUnit (g.appTop b)) :
    basicOpenLift g b h ≫ (X.basicOpen b).ι = g :=
  IsOpenImmersion.lift_fac _ _ _

end BasicOpenLift

section Ring

variable {k : Type*} [Field k] [Fintype k] {R : Type*} [CommRing R] [Algebra k R]

omit [Algebra k R] in
lemma pow_card_sub_one_mul_self (x : R) : x ^ (Fintype.card k - 1) * x = x ^ Fintype.card k := by
  rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]

/-- The `q`-th power of a polynomial expression over `k` is the expression in the `q`-th power. -/
lemma aeval_pow_card (P : Polynomial k) (x : R) :
    Polynomial.aeval x P ^ Fintype.card k = Polynomial.aeval (x ^ Fintype.card k) P := by
  rw [← map_pow, ← FiniteField.Polynomial.expand_card, Polynomial.expand_aeval]

lemma one_add_mul_pow_card (a : k) (x : R) :
    (1 + algebraMap k R a * x) ^ Fintype.card k = 1 + algebraMap k R a * x ^ Fintype.card k := by
  have h := aeval_pow_card (1 + Polynomial.C a * Polynomial.X) x
  simpa [Polynomial.aeval_def, Algebra.smul_def] using h

/-- For `a ≠ 0`, `1 + a x` divides `1 - x ^ (q - 1)`. -/
lemma one_add_mul_mul_geom_sum {a : k} (ha : a ≠ 0) (x : R) :
    (1 + algebraMap k R a * x) * ∑ i ∈ Finset.range (Fintype.card k - 1),
        (-(algebraMap k R a * x)) ^ i = 1 - x ^ (Fintype.card k - 1) := by
  have h := mul_neg_geom_sum (-(algebraMap k R a * x)) (Fintype.card k - 1)
  rw [sub_neg_eq_add] at h
  rw [h, ← neg_mul, mul_pow, ← map_neg, ← map_pow,
    FiniteField.pow_card_sub_one_eq_one _ (neg_ne_zero.mpr ha), map_one, one_mul]

lemma isUnit_one_add_mul_of_isUnit (a : k) {x : R} (hx : IsUnit (1 - x ^ (Fintype.card k - 1))) :
    IsUnit (1 + algebraMap k R a * x) := by
  by_cases ha : a = 0
  · simp [ha]
  · exact isUnit_of_mul_isUnit_left ((one_add_mul_mul_geom_sum ha x).symm ▸ hx)

/-- With `w = 1 + a x`: `w ^ q - x ^ (q - 1) w = 1 - x ^ (q - 1)`. -/
lemma one_add_mul_pow_card_sub (a : k) (x : R) :
    (1 + algebraMap k R a * x) ^ Fintype.card k -
        x ^ (Fintype.card k - 1) * (1 + algebraMap k R a * x) =
      1 - x ^ (Fintype.card k - 1) := by
  rw [one_add_mul_pow_card, ← pow_card_sub_one_mul_self x]
  ring

/-- If `y w = x` with `w = 1 + a x`, then `(1 - y ^ (q - 1)) w ^ q = 1 - x ^ (q - 1)`. -/
lemma one_sub_pow_mul_one_add_mul_pow_card {a : k} {x y : R}
    (h : y * (1 + algebraMap k R a * x) = x) :
    (1 - y ^ (Fintype.card k - 1)) * (1 + algebraMap k R a * x) ^ Fintype.card k =
      1 - x ^ (Fintype.card k - 1) := by
  rw [← one_add_mul_pow_card_sub a x]
  set w := 1 + algebraMap k R a * x
  rw [← pow_card_sub_one_mul_self (k := k) w]
  have h' : (y * w) ^ (Fintype.card k - 1) = x ^ (Fintype.card k - 1) := by rw [h]
  rw [mul_pow] at h'
  linear_combination (-w) * h'

/-- The function `r = x ^ q / (1 - x ^ (q - 1))` is invariant under `x ↦ x / (1 + a x)`. -/
lemma mul_one_sub_pow_of_mul_one_add_mul_eq {a : k} {x y r : R}
    (h : y * (1 + algebraMap k R a * x) = x) (hw : IsUnit (1 + algebraMap k R a * x))
    (hr : r * (1 - x ^ (Fintype.card k - 1)) = x ^ Fintype.card k) :
    r * (1 - y ^ (Fintype.card k - 1)) = y ^ Fintype.card k := by
  refine (hw.pow (Fintype.card k)).mul_right_cancel ?_
  rw [mul_assoc, one_sub_pow_mul_one_add_mul_pow_card h, hr, ← mul_pow, h]

omit [Fintype k] in
/-- The substitutions `x ↦ x / (1 + a x)` compose additively. -/
lemma mul_one_add_add_mul_eq {a b : k} {x y z : R} (hy : y * (1 + algebraMap k R a * x) = x)
    (hz : z * (1 + algebraMap k R b * y) = y) : z * (1 + algebraMap k R (a + b) * x) = x := by
  rw [map_add]
  linear_combination (1 + algebraMap k R a * x) * hz + (1 - algebraMap k R b * z) * hy

omit [Algebra k R] in
/-- With `t = 1 / u` and `r = u ^ q / (1 - u ^ (q - 1))`: `t ^ q - t = 1 / r`. -/
lemma pow_card_sub_self_eq_of_mul_eq_one {t u r ρ : R} (htu : t * u = 1)
    (hr : r * (1 - u ^ (Fintype.card k - 1)) = u ^ Fintype.card k) (hρ : ρ * r = 1) :
    t ^ Fintype.card k - t = ρ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  rw [hn] at hr ⊢
  rw [Nat.add_sub_cancel] at hr
  have h1 : t ^ n * u ^ n = 1 := by rw [← mul_pow, htu, one_pow]
  linear_combination (ρ + t) * h1 + ρ * t ^ n * u ^ n * htu + ρ * t ^ n * t * hr -
    t ^ n * t * (1 - u ^ n) * hρ

omit [Algebra k R] in
/-- A solution `t` of `t ^ q - t = ρ` with `ρ` a unit is a unit. -/
lemma isUnit_of_pow_card_sub_self_eq {t ρ : R} (ht : t ^ Fintype.card k - t = ρ)
    (hρ : IsUnit ρ) : IsUnit t := by
  refine isUnit_of_mul_isUnit_left (y := t ^ (Fintype.card k - 1) - 1) ?_
  rw [mul_sub, mul_one, mul_comm, pow_card_sub_one_mul_self, ht]
  exact hρ

omit [Algebra k R] in
/-- With `u = 1 / t` and `t ^ q - t = 1 / r`, the function `1 - u ^ (q - 1)` is a unit. -/
lemma isUnit_one_sub_pow_of_pow_card_sub_self_eq {t u ρ : R} (ht : t ^ Fintype.card k - t = ρ)
    (hρ : IsUnit ρ) (hut : u * t = 1) : IsUnit (1 - u ^ (Fintype.card k - 1)) := by
  have h₁ : IsUnit (t ^ (Fintype.card k - 1) - 1) := by
    refine isUnit_of_mul_isUnit_right (x := t) ?_
    rw [mul_sub, mul_one, mul_comm, pow_card_sub_one_mul_self, ht]
    exact hρ
  refine isUnit_of_mul_isUnit_left (y := t ^ (Fintype.card k - 1)) ?_
  have h₂ : u ^ (Fintype.card k - 1) * t ^ (Fintype.card k - 1) = 1 := by
    rw [← mul_pow, hut, one_pow]
  rw [sub_mul, one_mul, h₂]
  exact h₁

omit [Algebra k R] in
/-- With `u = 1 / t` and `t ^ q - t = 1 / r`: `r (1 - u ^ (q - 1)) = u ^ q`. -/
lemma mul_one_sub_pow_of_pow_card_sub_self_eq {t u r ρ : R} (ht : t ^ Fintype.card k - t = ρ)
    (hρ : ρ * r = 1) (hut : u * t = 1) :
    r * (1 - u ^ (Fintype.card k - 1)) = u ^ Fintype.card k := by
  have htu : IsUnit (t ^ Fintype.card k) := (IsUnit.of_mul_eq_one_right u hut).pow _
  refine htu.mul_right_cancel ?_
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  rw [hn] at ht ⊢
  rw [Nat.add_sub_cancel]
  have h1 : u ^ n * t ^ n = 1 := by rw [← mul_pow, hut, one_pow]
  have h2 : u ^ (n + 1) * t ^ (n + 1) = 1 := by rw [← mul_pow, hut, one_pow]
  linear_combination r * ht - r * t * h1 - h2 + hρ

end Ring

section Cover

variable (k : Type u) [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The ring map `k → Γ(T, ⊤)` given by a morphism `T ⟶ Spec k`. -/
def constantsHom {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) : k →+* Γ(T, ⊤) :=
  t.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

omit [Fintype k] in
lemma appTop_constantsHom {T T' : Scheme.{u}} (g : T' ⟶ T) (t : T ⟶ Spec (.of k)) (a : k) :
    g.appTop (constantsHom k t a) = constantsHom k (g ≫ t) a := by
  simp only [constantsHom, RingHom.coe_comp, Function.comp_apply, Scheme.Hom.comp_appTop,
    CommRingCat.hom_comp]

/-- The coordinate `u` of `𝔸¹_k`. -/
abbrev lineCoord : Γ(𝔸¹[k], ⊤) := AffineSpace.coord (Spec (.of k)) PUnit.unit

/-- The function `v = 1 - u ^ (q - 1)` on `𝔸¹_k`, `q = #k`. -/
def infinityCoverUnit : Γ(𝔸¹[k], ⊤) := 1 - lineCoord k ^ (Fintype.card k - 1)

/-- The open `E ⊆ 𝔸¹_k` where `v = 1 - u ^ (q - 1)` is invertible. -/
abbrev infinityCoverSource : (𝔸¹[k]).Opens := (𝔸¹[k]).basicOpen (infinityCoverUnit k)

/-- The finite covering `β : E ⟶ 𝔸¹_k`, `r = u ^ q / (1 - u ^ (q - 1))`. -/
def infinityCoverMap : (infinityCoverSource k).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector ((infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))
    fun _ ↦ (𝔸¹[k]).divBasicOpen (lineCoord k ^ Fintype.card k) (infinityCoverUnit k)

@[reassoc (attr := simp)]
lemma infinityCoverMap_over :
    infinityCoverMap k ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) :=
  AffineSpace.homOfVector_over _ _

variable {k}

lemma appTop_infinityCoverUnit {T : Scheme.{u}} (g : T ⟶ 𝔸¹[k]) :
    g.appTop (infinityCoverUnit k) = 1 - g.appTop (lineCoord k) ^ (Fintype.card k - 1) := by
  rw [infinityCoverUnit, map_sub, map_one, map_pow]

lemma isUnit_appTop_infinityCoverUnit {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverSource k).toScheme) :
    IsUnit ((g ≫ (infinityCoverSource k).ι).appTop (infinityCoverUnit k)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact (Scheme.isUnit_ι_appTop_basicOpen _ _).map g.appTop.hom

lemma isUnit_one_sub_pow_infinityCoverSource {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverSource k).toScheme) :
    IsUnit (1 - (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ (Fintype.card k - 1)) := by
  rw [← appTop_infinityCoverUnit]
  exact isUnit_appTop_infinityCoverUnit g

/-- The defining relation of `β` at a point `g` of `E`: `r (1 - u ^ (q - 1)) = u ^ q`. -/
lemma comp_infinityCoverMap_appTop_mul {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverSource k).toScheme) :
    (g ≫ infinityCoverMap k).appTop (lineCoord k) *
        (1 - (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ (Fintype.card k - 1)) =
      (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ Fintype.card k := by
  have h := congrArg (fun s ↦ g.appTop s)
    ((𝔸¹[k]).divBasicOpen_mul_self (lineCoord k ^ Fintype.card k) (infinityCoverUnit k))
  simp only [map_mul, map_pow] at h
  rw [← appTop_infinityCoverUnit]
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityCoverMap,
    AffineSpace.homOfVector_appTop_coord] using h

/-- A point of `𝔸¹_k` on which `1 - u ^ (q - 1)` is a unit, as a point of `E`. -/
def infinityCoverSourceLift {T : Scheme.{u}} (g : T ⟶ 𝔸¹[k])
    (h : IsUnit (1 - g.appTop (lineCoord k) ^ (Fintype.card k - 1))) :
    T ⟶ (infinityCoverSource k).toScheme :=
  basicOpenLift g (infinityCoverUnit k) (by rwa [appTop_infinityCoverUnit])

@[reassoc (attr := simp)]
lemma infinityCoverSourceLift_ι {T : Scheme.{u}} (g : T ⟶ 𝔸¹[k])
    (h : IsUnit (1 - g.appTop (lineCoord k) ^ (Fintype.card k - 1))) :
    infinityCoverSourceLift g h ≫ (infinityCoverSource k).ι = g :=
  basicOpenLift_ι _ _ _

/-- Two points of `E` over the same point of `Spec k` with the same coordinate are equal. -/
lemma infinityCoverSource_hom_ext {T : Scheme.{u}} {g g' : T ⟶ (infinityCoverSource k).toScheme}
    (h₁ : g ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) =
      g' ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))
    (h₂ : (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k) =
      (g' ≫ (infinityCoverSource k).ι).appTop (lineCoord k)) : g = g' := by
  rw [← cancel_mono (infinityCoverSource k).ι]
  refine AffineSpace.hom_ext (by simpa only [Category.assoc] using h₁) fun _ ↦ h₂

/-- The constants of `E`. -/
abbrev infinityCoverConstants : k →+* Γ((infinityCoverSource k).toScheme, ⊤) :=
  constantsHom k ((infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))

/-- The coordinate `u / (1 + a u)` on `E`. -/
def infinityCoverActionCoord (a : k) : Γ((infinityCoverSource k).toScheme, ⊤) :=
  Ring.inverse (1 + infinityCoverConstants a * (infinityCoverSource k).ι.appTop (lineCoord k)) *
    (infinityCoverSource k).ι.appTop (lineCoord k)

lemma isUnit_one_add_infinityCoverConstants_mul (a : k) :
    IsUnit (1 + infinityCoverConstants a * (infinityCoverSource k).ι.appTop (lineCoord k)) := by
  let _ := (infinityCoverConstants (k := k)).toAlgebra
  have h := isUnit_one_sub_pow_infinityCoverSource (𝟙 (infinityCoverSource k).toScheme)
  rw [Category.id_comp] at h
  exact isUnit_one_add_mul_of_isUnit (R := Γ((infinityCoverSource k).toScheme, ⊤)) a h

lemma infinityCoverActionCoord_mul (a : k) :
    infinityCoverActionCoord a *
        (1 + infinityCoverConstants a * (infinityCoverSource k).ι.appTop (lineCoord k)) =
      (infinityCoverSource k).ι.appTop (lineCoord k) := by
  rw [infinityCoverActionCoord, mul_right_comm,
    Ring.inverse_mul_cancel _ (isUnit_one_add_infinityCoverConstants_mul a), one_mul]

/-- The point `u / (1 + a u)` of `𝔸¹_k` on `E`. -/
def infinityCoverActionPoint (a : k) : (infinityCoverSource k).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector ((infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))
    fun _ ↦ infinityCoverActionCoord a

lemma isUnit_infinityCoverActionPoint (a : k) :
    IsUnit (1 - (infinityCoverActionPoint a).appTop (lineCoord k) ^ (Fintype.card k - 1)) := by
  let _ := (infinityCoverConstants (k := k)).toAlgebra
  rw [infinityCoverActionPoint, AffineSpace.homOfVector_appTop_coord]
  have h := isUnit_one_sub_pow_infinityCoverSource (𝟙 (infinityCoverSource k).toScheme)
  rw [Category.id_comp] at h
  refine isUnit_of_mul_isUnit_left (y := (1 + algebraMap k _ a *
    (infinityCoverSource k).ι.appTop (lineCoord k)) ^ Fintype.card k) ?_
  rw [one_sub_pow_mul_one_add_mul_pow_card (infinityCoverActionCoord_mul a)]
  exact h

variable (k) in
/-- The action of `a ∈ k` on `E`, `u ↦ u / (1 + a u)`; in the coordinate `t = 1 / u` it is the
translation `t ↦ t + a`. -/
def infinityCoverAction (a : k) :
    (infinityCoverSource k).toScheme ⟶ (infinityCoverSource k).toScheme :=
  infinityCoverSourceLift (infinityCoverActionPoint a) (isUnit_infinityCoverActionPoint a)

@[reassoc (attr := simp)]
lemma infinityCoverAction_ι_over (a : k) :
    infinityCoverAction k a ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) := by
  rw [infinityCoverAction, infinityCoverSourceLift_ι_assoc, infinityCoverActionPoint,
    AffineSpace.homOfVector_over]

/-- The action at a point `g` of `E`: the coordinate `y` of the translate satisfies
`y (1 + a u) = u`. -/
lemma comp_infinityCoverAction_appTop_mul {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverSource k).toScheme) (a : k) :
    (g ≫ infinityCoverAction k a ≫ (infinityCoverSource k).ι).appTop (lineCoord k) *
        (1 + constantsHom k (g ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k)) a *
          (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k)) =
      (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k) := by
  rw [infinityCoverAction, infinityCoverSourceLift_ι, ← appTop_constantsHom]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityCoverActionPoint,
    AffineSpace.homOfVector_appTop_coord]
  have h := congrArg (fun s ↦ g.appTop s) (infinityCoverActionCoord_mul a)
  simp only [map_mul, map_add, map_one] at h
  exact h

/-- The action fixes `β`: `r` is invariant under `u ↦ u / (1 + a u)`. -/
@[reassoc (attr := simp)]
lemma infinityCoverAction_comp_infinityCoverMap (a : k) :
    infinityCoverAction k a ≫ infinityCoverMap k = infinityCoverMap k := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, infinityCoverMap_over, infinityCoverAction_ι_over]
  · have h₁ := comp_infinityCoverMap_appTop_mul (infinityCoverAction k a)
    have h₂ := comp_infinityCoverMap_appTop_mul (𝟙 (infinityCoverSource k).toScheme)
    have h₃ := comp_infinityCoverAction_appTop_mul (𝟙 (infinityCoverSource k).toScheme) a
    simp only [Category.id_comp] at h₂ h₃
    let _ := (infinityCoverConstants (k := k)).toAlgebra
    have h₄ := mul_one_sub_pow_of_mul_one_add_mul_eq (k := k) h₃
      (isUnit_one_add_infinityCoverConstants_mul a) h₂
    exact (isUnit_one_sub_pow_infinityCoverSource (infinityCoverAction k a)).mul_right_cancel
      (h₁.trans h₄.symm)

/-- The action is additive. -/
lemma infinityCoverAction_add (a b : k) :
    infinityCoverAction k (a + b) = infinityCoverAction k a ≫ infinityCoverAction k b := by
  refine infinityCoverSource_hom_ext ?_ ?_
  · simp only [Category.assoc, infinityCoverAction_ι_over]
  · have h₁ := comp_infinityCoverAction_appTop_mul (𝟙 (infinityCoverSource k).toScheme) (a + b)
    have h₂ := comp_infinityCoverAction_appTop_mul (𝟙 (infinityCoverSource k).toScheme) a
    have h₃ := comp_infinityCoverAction_appTop_mul (infinityCoverAction k a) b
    simp only [Category.id_comp, infinityCoverAction_ι_over] at h₁ h₂ h₃
    let _ := (infinityCoverConstants (k := k)).toAlgebra
    have h₄ := mul_one_add_add_mul_eq (k := k) h₂ h₃
    rw [Category.assoc]
    exact (isUnit_one_add_infinityCoverConstants_mul (a + b)).mul_right_cancel (h₁.trans h₄.symm)

end Cover

section AffineLineGeneration

variable {n : Type u} {S : Scheme.{u}}

/-- Over an affine base, the global sections of affine space are polynomials in the
coordinates. -/
lemma AffineSpace.surjective_eval₂Hom_coord [IsAffine S] :
    Function.Surjective
      (MvPolynomial.eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (AffineSpace.coord S)) := by
  intro f
  have e := congrArg (fun g ↦ g.appTop f) (AffineSpace.isoOfIsAffine n S).hom_inv_id
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
    CommRingCat.id_apply, AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.hom_ofHom] at e
  exact ⟨_, e⟩

end AffineLineGeneration

section Finite

variable {k : Type u} [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

lemma two_le_card : 2 ≤ Fintype.card k := Fintype.one_lt_card

/-- The coordinate `u` of `E` is integral over the coordinate ring of the target of `β`: it is
a root of `X ^ q + r X ^ (q - 1) - r`. -/
lemma isIntegralElem_infinityCoverMap_coord :
    (infinityCoverMap k).appTop.hom.IsIntegralElem
      ((infinityCoverSource k).ι.appTop (lineCoord k)) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card k = n + 2 := ⟨_, (Nat.sub_add_cancel two_le_card).symm⟩
  have h := comp_infinityCoverMap_appTop_mul (𝟙 (infinityCoverSource k).toScheme)
  simp only [Category.id_comp] at h
  rw [show Fintype.card k - 1 = n + 1 by omega, hn] at h
  refine ⟨Polynomial.X ^ (n + 2) + (Polynomial.C (lineCoord k) * Polynomial.X ^ (n + 1) -
    Polynomial.C (lineCoord k)), Polynomial.monic_X_pow_add ?_, ?_⟩
  · refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    linear_combination (-1 : Γ((infinityCoverSource k).toScheme, ⊤)) * h

/-- The map `β` on global sections is integral: `Γ(E)` is generated over `k[r]` by `u` and
`1 / (1 - u ^ (q - 1)) = 1 + u ^ (q - 2) (r + u)`, both integral. -/
lemma isIntegral_infinityCoverMap_appTop : (infinityCoverMap k).appTop.hom.IsIntegral := by
  have hloc : ∀ z : Γ((infinityCoverSource k).toScheme, ⊤), ∃ (x : Γ(𝔸¹[k], ⊤)) (m : ℕ),
      z * (infinityCoverSource k).ι.appTop (infinityCoverUnit k) ^ m =
        (infinityCoverSource k).ι.appTop x := by
    intro z
    obtain ⟨⟨x, ⟨_, m, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Submonoid.powers (infinityCoverUnit k)) z
    refine ⟨x, m, ?_⟩
    rw [map_pow] at hz
    exact hz
  let _ := (infinityCoverMap k).appTop.hom.toAlgebra
  set u := (infinityCoverSource k).ι.appTop (lineCoord k) with hu_def
  set r := (infinityCoverMap k).appTop (lineCoord k) with hr_def
  have hu : IsIntegral Γ(𝔸¹[k], ⊤) u := isIntegralElem_infinityCoverMap_coord
  have hr : IsIntegral Γ(𝔸¹[k], ⊤) r := isIntegral_algebraMap (x := lineCoord k)
  have hc (a : Γ(Spec (.of k), ⊤)) : IsIntegral Γ(𝔸¹[k], ⊤)
      ((infinityCoverSource k).ι.appTop ((𝔸¹[k] ↘ Spec (.of k)).appTop a)) := by
    have e := congrArg (fun g ↦ g.appTop a) (infinityCoverMap_over k)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e
    rw [← e]
    exact isIntegral_algebraMap
  have hι (f : Γ(𝔸¹[k], ⊤)) : IsIntegral Γ(𝔸¹[k], ⊤) ((infinityCoverSource k).ι.appTop f) := by
    obtain ⟨P, rfl⟩ := AffineSpace.surjective_eval₂Hom_coord f
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]; exact hc a
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | mul_X p i hp =>
      cases i
      rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
      exact hp.mul hu
  have hw : IsIntegral Γ(𝔸¹[k], ⊤) (1 + u ^ (Fintype.card k - 2) * (r + u)) :=
    isIntegral_one.add ((hu.pow _).mul (hr.add hu))
  have hvw : (infinityCoverSource k).ι.appTop (infinityCoverUnit k) *
      (1 + u ^ (Fintype.card k - 2) * (r + u)) = 1 := by
    have h := comp_infinityCoverMap_appTop_mul (𝟙 (infinityCoverSource k).toScheme)
    simp only [Category.id_comp] at h
    rw [appTop_infinityCoverUnit]
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card k = n + 2 := ⟨_, (Nat.sub_add_cancel two_le_card).symm⟩
    rw [show Fintype.card k - 1 = n + 1 by omega, hn] at h
    rw [show Fintype.card k - 1 = n + 1 by omega, show Fintype.card k - 2 = n by omega]
    linear_combination u ^ n * h
  intro z
  obtain ⟨x, m, hz⟩ := hloc z
  have e : z = (infinityCoverSource k).ι.appTop x *
      (1 + u ^ (Fintype.card k - 2) * (r + u)) ^ m := by
    rw [← hz, mul_assoc, ← mul_pow, hvw, one_pow, mul_one]
  rw [e]
  exact (hι x).mul (hw.pow m)

set_option backward.isDefEq.respectTransparency.types false in
instance isFinite_infinityCoverMap : IsFinite (infinityCoverMap k) := by
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  refine ⟨?_, ?_⟩
  · rw [HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)]
    exact ⟨inferInstance, isIntegral_infinityCoverMap_appTop⟩
  · have : LocallyOfFiniteType (infinityCoverMap k ≫ 𝔸¹[k] ↘ Spec (.of k)) := by
      rw [infinityCoverMap_over]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (𝔸¹[k] ↘ Spec (.of k))

end Finite

section ArtinSchreierSquare

variable {k : Type u} [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The Artin–Schreier map `x ↦ x ^ q - x` of `𝔸¹_k`. -/
local notation "AS[" k "]" =>
  AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)

lemma isUnit_comp_basicOpen_ι_appTop {X T : Scheme.{u}} (b : Γ(X, ⊤))
    (g : T ⟶ (X.basicOpen b).toScheme) : IsUnit ((g ≫ (X.basicOpen b).ι).appTop b) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact (Scheme.isUnit_ι_appTop_basicOpen _ _).map g.appTop.hom

variable (k) in
/-- The open `r ≠ 0` of the target of `β`. -/
abbrev infinityCoverBase : (𝔸¹[k]).Opens := (𝔸¹[k]).basicOpen (lineCoord k)

variable (k) in
/-- The open `E' = β⁻¹(r ≠ 0)` of `E`. -/
abbrev infinityCoverOpen : (infinityCoverSource k).toScheme.Opens :=
  infinityCoverMap k ⁻¹ᵁ infinityCoverBase k

variable (k) in
/-- The restriction `β' : E' ⟶ (r ≠ 0)` of `β`. -/
abbrev infinityCoverRestrict :
    (infinityCoverOpen k).toScheme ⟶ (infinityCoverBase k).toScheme :=
  infinityCoverMap k ∣_ infinityCoverBase k

/-- `β'` is the base change of `β` to the open `r ≠ 0`. -/
lemma isPullback_infinityCoverRestrict :
    IsPullback (infinityCoverOpen k).ι (infinityCoverRestrict k) (infinityCoverMap k)
      (infinityCoverBase k).ι :=
  (isPullback_morphismRestrict _ _).flip

@[reassoc]
lemma infinityCoverRestrict_over :
    infinityCoverRestrict k ≫ (infinityCoverBase k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) := by
  rw [← Category.assoc, ← isPullback_infinityCoverRestrict.w, Category.assoc,
    infinityCoverMap_over]

variable (k) in
/-- The function `w = 1 / r` on `r ≠ 0`. -/
def infinityCoverBaseInv : (infinityCoverBase k).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector ((infinityCoverBase k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))
    fun _ ↦ Ring.inverse ((infinityCoverBase k).ι.appTop (lineCoord k))

omit [Fintype k] in
@[reassoc (attr := simp)]
lemma infinityCoverBaseInv_over :
    infinityCoverBaseInv k ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityCoverBase k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) :=
  AffineSpace.homOfVector_over _ _

omit [Fintype k] in
/-- At a point `b` of `r ≠ 0`: `w r = 1`. -/
lemma comp_infinityCoverBaseInv_appTop_mul {T : Scheme.{u}}
    (b : T ⟶ (infinityCoverBase k).toScheme) :
    (b ≫ infinityCoverBaseInv k).appTop (lineCoord k) *
      (b ≫ (infinityCoverBase k).ι).appTop (lineCoord k) = 1 := by
  have h := congrArg (fun s ↦ b.appTop s)
    (Ring.inverse_mul_cancel _ (Scheme.isUnit_ι_appTop_basicOpen (𝔸¹[k]) (lineCoord k)))
  simp only [map_mul, map_one] at h
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityCoverBaseInv,
    AffineSpace.homOfVector_appTop_coord] using h

omit [Fintype k] in
lemma isUnit_comp_infinityCoverBaseInv_appTop {T : Scheme.{u}}
    (b : T ⟶ (infinityCoverBase k).toScheme) :
    IsUnit ((b ≫ infinityCoverBaseInv k).appTop (lineCoord k)) :=
  IsUnit.of_mul_eq_one _ (comp_infinityCoverBaseInv_appTop_mul b)

variable (k) in
/-- The coordinate `t = 1 / u` on `E'`. -/
def infinityCoverOpenInv : (infinityCoverOpen k).toScheme ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector
    ((infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))
    fun _ ↦ Ring.inverse
      (((infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι).appTop (lineCoord k))

@[reassoc (attr := simp)]
lemma infinityCoverOpenInv_over :
    infinityCoverOpenInv k ≫ 𝔸¹[k] ↘ Spec (.of k) =
      (infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) :=
  AffineSpace.homOfVector_over _ _

/-- The coordinate `u` is a unit on `E'`. -/
lemma isUnit_comp_infinityCoverOpen_ι_appTop {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverOpen k).toScheme) :
    IsUnit ((g ≫ (infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι).appTop (lineCoord k)) := by
  have h₁ := comp_infinityCoverMap_appTop_mul (g ≫ (infinityCoverOpen k).ι)
  have hv := isUnit_one_sub_pow_infinityCoverSource (g ≫ (infinityCoverOpen k).ι)
  have h₂ : IsUnit ((g ≫ (infinityCoverOpen k).ι ≫ infinityCoverMap k).appTop (lineCoord k)) := by
    rw [isPullback_infinityCoverRestrict.w, ← Category.assoc]
    exact isUnit_comp_basicOpen_ι_appTop _ _
  simp only [Category.assoc] at h₁ hv
  rw [← isUnit_pow_iff (Fintype.card_pos.ne' : Fintype.card k ≠ 0), ← h₁]
  exact h₂.mul hv

/-- At a point `g` of `E'`: `t u = 1`. -/
lemma comp_infinityCoverOpenInv_appTop_mul {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverOpen k).toScheme) :
    (g ≫ infinityCoverOpenInv k).appTop (lineCoord k) *
      (g ≫ (infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι).appTop (lineCoord k) = 1 := by
  have hu := isUnit_comp_infinityCoverOpen_ι_appTop (𝟙 (infinityCoverOpen k).toScheme)
  rw [Category.id_comp] at hu
  have h := congrArg (fun s ↦ g.appTop s) (Ring.inverse_mul_cancel _ hu)
  simp only [map_mul, map_one] at h
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityCoverOpenInv,
    AffineSpace.homOfVector_appTop_coord] using h

/-- The Artin–Schreier square commutes: `t ^ q - t = 1 / r` on `E'`. -/
lemma infinityCoverOpenInv_comp_artinSchreierMap :
    infinityCoverOpenInv k ≫ AS[k] = infinityCoverRestrict k ≫ infinityCoverBaseInv k := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, AffineSpace.artinSchreierMap_over, infinityCoverOpenInv_over,
      Category.assoc, infinityCoverBaseInv_over, infinityCoverRestrict_over]
  · have htu := comp_infinityCoverOpenInv_appTop_mul (𝟙 (infinityCoverOpen k).toScheme)
    have hr := comp_infinityCoverMap_appTop_mul (infinityCoverOpen k).ι
    have hρ := comp_infinityCoverBaseInv_appTop_mul (infinityCoverRestrict k)
    rw [← isPullback_infinityCoverRestrict.w] at hρ
    simp only [Category.id_comp] at htu
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.artinSchreierMap_appTop_coord, map_sub, map_pow]
    exact pow_card_sub_self_eq_of_mul_eq_one htu hr hρ

section Lift

variable {T : Scheme.{u}} {a : T ⟶ 𝔸¹[k]} {b : T ⟶ (infinityCoverBase k).toScheme}

lemma artinSchreierSquare_coord (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    a.appTop (lineCoord k) ^ Fintype.card k - a.appTop (lineCoord k) =
      (b ≫ infinityCoverBaseInv k).appTop (lineCoord k) := by
  rw [← h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.artinSchreierMap_appTop_coord, map_sub, map_pow]

lemma artinSchreierSquare_over (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    a ≫ 𝔸¹[k] ↘ Spec (.of k) = b ≫ (infinityCoverBase k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) := by
  have e := congrArg (· ≫ 𝔸¹[k] ↘ Spec (.of k)) h
  simpa only [Category.assoc, AffineSpace.artinSchreierMap_over, infinityCoverBaseInv_over]
    using e

lemma isUnit_appTop_of_artinSchreierSquare (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    IsUnit (a.appTop (lineCoord k)) :=
  isUnit_of_pow_card_sub_self_eq (artinSchreierSquare_coord h)
    (isUnit_comp_infinityCoverBaseInv_appTop b)

variable (a b) in
/-- The point `u = 1 / t` of `𝔸¹_k` attached to a point `(t, r)` of the Artin–Schreier
pullback. -/
def infinityCoverPullbackPoint : T ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector (b ≫ (infinityCoverBase k).ι ≫ 𝔸¹[k] ↘ Spec (.of k))
    fun _ ↦ Ring.inverse (a.appTop (lineCoord k))

lemma infinityCoverPullbackPoint_appTop_mul (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    (infinityCoverPullbackPoint a b).appTop (lineCoord k) * a.appTop (lineCoord k) = 1 := by
  rw [infinityCoverPullbackPoint, AffineSpace.homOfVector_appTop_coord]
  exact Ring.inverse_mul_cancel _ (isUnit_appTop_of_artinSchreierSquare h)

lemma isUnit_infinityCoverPullbackPoint (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    IsUnit (1 - (infinityCoverPullbackPoint a b).appTop (lineCoord k) ^ (Fintype.card k - 1)) :=
  isUnit_one_sub_pow_of_pow_card_sub_self_eq (artinSchreierSquare_coord h)
    (isUnit_comp_infinityCoverBaseInv_appTop b) (infinityCoverPullbackPoint_appTop_mul h)

/-- The point of `E` attached to a point of the Artin–Schreier pullback. -/
def infinityCoverPullbackSourcePoint (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    T ⟶ (infinityCoverSource k).toScheme :=
  infinityCoverSourceLift (infinityCoverPullbackPoint a b) (isUnit_infinityCoverPullbackPoint h)

@[reassoc]
lemma infinityCoverPullbackSourcePoint_ι (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    infinityCoverPullbackSourcePoint h ≫ (infinityCoverSource k).ι =
      infinityCoverPullbackPoint a b :=
  infinityCoverSourceLift_ι _ _

lemma infinityCoverPullbackSourcePoint_comp (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    infinityCoverPullbackSourcePoint h ≫ infinityCoverMap k = b ≫ (infinityCoverBase k).ι := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, infinityCoverMap_over, ← Category.assoc,
      infinityCoverPullbackSourcePoint_ι, infinityCoverPullbackPoint,
      AffineSpace.homOfVector_over, Category.assoc]
  · have h₁ := comp_infinityCoverMap_appTop_mul (infinityCoverPullbackSourcePoint h)
    rw [infinityCoverPullbackSourcePoint_ι] at h₁
    have h₂ := mul_one_sub_pow_of_pow_card_sub_self_eq (artinSchreierSquare_coord h)
      (comp_infinityCoverBaseInv_appTop_mul b) (infinityCoverPullbackPoint_appTop_mul h)
    exact (isUnit_infinityCoverPullbackPoint h).mul_right_cancel (h₁.trans h₂.symm)

/-- The point of `E'` attached to a point of the Artin–Schreier pullback. -/
def infinityCoverPullbackLift (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    T ⟶ (infinityCoverOpen k).toScheme :=
  isPullback_infinityCoverRestrict.lift (infinityCoverPullbackSourcePoint h) b
    (infinityCoverPullbackSourcePoint_comp h)

lemma infinityCoverPullbackLift_ι (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    infinityCoverPullbackLift h ≫ (infinityCoverOpen k).ι = infinityCoverPullbackSourcePoint h :=
  IsPullback.lift_fst _ _ _ _

lemma infinityCoverPullbackLift_comp_infinityCoverRestrict
    (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    infinityCoverPullbackLift h ≫ infinityCoverRestrict k = b :=
  IsPullback.lift_snd _ _ _ _

lemma infinityCoverPullbackLift_comp_infinityCoverOpenInv
    (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k) :
    infinityCoverPullbackLift h ≫ infinityCoverOpenInv k = a := by
  have hι : infinityCoverPullbackLift h ≫ (infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι =
      infinityCoverPullbackPoint a b := by
    rw [← Category.assoc, infinityCoverPullbackLift_ι, infinityCoverPullbackSourcePoint_ι]
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, infinityCoverOpenInv_over, reassoc_of% hι, infinityCoverPullbackPoint,
      AffineSpace.homOfVector_over, artinSchreierSquare_over h]
  · have h₁ := comp_infinityCoverOpenInv_appTop_mul (infinityCoverPullbackLift h)
    rw [hι] at h₁
    have h₂ := infinityCoverPullbackPoint_appTop_mul h
    linear_combination a.appTop (lineCoord k) * h₁ -
      (infinityCoverPullbackLift h ≫ infinityCoverOpenInv k).appTop (lineCoord k) * h₂

lemma eq_infinityCoverPullbackLift (h : a ≫ AS[k] = b ≫ infinityCoverBaseInv k)
    (m : T ⟶ (infinityCoverOpen k).toScheme) (h₁ : m ≫ infinityCoverOpenInv k = a)
    (h₂ : m ≫ infinityCoverRestrict k = b) : m = infinityCoverPullbackLift h := by
  refine isPullback_infinityCoverRestrict.hom_ext ?_ ?_
  · rw [infinityCoverPullbackLift_ι]
    refine infinityCoverSource_hom_ext ?_ ?_
    · rw [infinityCoverPullbackSourcePoint_ι_assoc, infinityCoverPullbackPoint,
        AffineSpace.homOfVector_over, Category.assoc, ← infinityCoverOpenInv_over, ← Category.assoc, h₁,
        artinSchreierSquare_over h]
    · rw [infinityCoverPullbackSourcePoint_ι]
      have e₁ := comp_infinityCoverOpenInv_appTop_mul m
      rw [h₁] at e₁
      have e₂ := infinityCoverPullbackPoint_appTop_mul h
      rw [Category.assoc]
      linear_combination (infinityCoverPullbackPoint a b).appTop (lineCoord k) * e₁ -
        (m ≫ (infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι).appTop (lineCoord k) * e₂
  · rw [h₂, infinityCoverPullbackLift_comp_infinityCoverRestrict]

end Lift

/-- **The Artin–Schreier square.** Over `r ≠ 0` the covering `β` is the Artin–Schreier
covering pulled back along `w = 1 / r`, with `t = 1 / u` as the Artin–Schreier coordinate. -/
lemma isPullback_infinityCoverOpenInv :
    IsPullback (infinityCoverOpenInv k) (infinityCoverRestrict k) AS[k]
      (infinityCoverBaseInv k) :=
  ⟨⟨infinityCoverOpenInv_comp_artinSchreierMap⟩,
    ⟨PullbackCone.IsLimit.mk infinityCoverOpenInv_comp_artinSchreierMap
      (fun s ↦ infinityCoverPullbackLift s.condition)
      (fun s ↦ infinityCoverPullbackLift_comp_infinityCoverOpenInv s.condition)
      (fun s ↦ infinityCoverPullbackLift_comp_infinityCoverRestrict s.condition)
      (fun s m h₁ h₂ ↦ eq_infinityCoverPullbackLift s.condition m h₁ h₂)⟩⟩

end ArtinSchreierSquare

section Action

variable {k : Type u} [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

variable (k) in
/-- The action of `a ∈ k` on `E'`, the restriction of `σ_a`. -/
def infinityCoverOpenAction (a : k) :
    (infinityCoverOpen k).toScheme ⟶ (infinityCoverOpen k).toScheme :=
  isPullback_infinityCoverRestrict.lift ((infinityCoverOpen k).ι ≫ infinityCoverAction k a)
    (infinityCoverRestrict k)
    (by rw [Category.assoc, infinityCoverAction_comp_infinityCoverMap,
      isPullback_infinityCoverRestrict.w])

@[reassoc (attr := simp)]
lemma infinityCoverOpenAction_ι (a : k) :
    infinityCoverOpenAction k a ≫ (infinityCoverOpen k).ι =
      (infinityCoverOpen k).ι ≫ infinityCoverAction k a :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma infinityCoverOpenAction_comp_infinityCoverRestrict (a : k) :
    infinityCoverOpenAction k a ≫ infinityCoverRestrict k = infinityCoverRestrict k :=
  IsPullback.lift_snd _ _ _ _

/-- On `E'` the action is the translation `t ↦ t + a` in the coordinate `t = 1 / u`. -/
lemma infinityCoverOpenAction_comp_infinityCoverOpenInv (a : k) :
    infinityCoverOpenAction k a ≫ infinityCoverOpenInv k =
      infinityCoverOpenInv k ≫ Etale.artinSchreierTranslation k a := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · simp only [Category.assoc, infinityCoverOpenInv_over, infinityCoverOpenAction_ι_assoc,
      infinityCoverAction_ι_over, Etale.artinSchreierTranslation]
    rw [AffineSpace.translation_over, infinityCoverOpenInv_over]
  · have hy := comp_infinityCoverAction_appTop_mul (infinityCoverOpen k).ι a
    have ht := comp_infinityCoverOpenInv_appTop_mul (𝟙 (infinityCoverOpen k).toScheme)
    simp only [Category.id_comp] at ht
    have ht' := comp_infinityCoverOpenInv_appTop_mul (infinityCoverOpenAction k a)
    rw [infinityCoverOpenAction_ι_assoc] at ht'
    have hc : (infinityCoverOpenInv k ≫ Etale.artinSchreierTranslation k a).appTop (lineCoord k) =
        (infinityCoverOpenInv k).appTop (lineCoord k) + constantsHom k
          ((infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k)) a := by
      rw [← infinityCoverOpenInv_over, ← appTop_constantsHom, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, Etale.artinSchreierTranslation_appTop_coord, map_add]
      rfl
    have key : (infinityCoverOpenAction k a ≫ infinityCoverOpenInv k).appTop (lineCoord k) =
        (infinityCoverOpenInv k).appTop (lineCoord k) + constantsHom k
          ((infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k)) a := by
      linear_combination ((infinityCoverOpenInv k).appTop (lineCoord k) + constantsHom k
          ((infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k)) a) * ht' -
        (infinityCoverOpenAction k a ≫ infinityCoverOpenInv k).appTop (lineCoord k) *
          ((infinityCoverOpenInv k).appTop (lineCoord k) * hy +
            (1 - constantsHom k
              ((infinityCoverOpen k).ι ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k)) a *
              ((infinityCoverOpen k).ι ≫ infinityCoverAction k a ≫
                (infinityCoverSource k).ι).appTop (lineCoord k)) * ht)
    exact key.trans hc.symm

end Action

section Fibre

variable {k : Type u} [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

variable (k) in
/-- The point `u = 0` of `E` over a point `x` of `Spec k`. -/
def infinityCoverZeroPoint {T : Scheme.{u}} (x : T ⟶ Spec (.of k)) :
    T ⟶ (infinityCoverSource k).toScheme :=
  infinityCoverSourceLift (AffineSpace.homOfVector x fun _ ↦ 0) (by
    rw [AffineSpace.homOfVector_appTop_coord,
      zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card), sub_zero]
    exact isUnit_one)

lemma infinityCoverZeroPoint_ι {T : Scheme.{u}} (x : T ⟶ Spec (.of k)) :
    infinityCoverZeroPoint k x ≫ (infinityCoverSource k).ι =
      AffineSpace.homOfVector x fun _ ↦ 0 :=
  infinityCoverSourceLift_ι _ _

/-- A point of `E` above `r = 0` has `u ^ q = 0`. -/
lemma pow_card_eq_zero_of_comp_infinityCoverMap {T : Scheme.{u}}
    (g : T ⟶ (infinityCoverSource k).toScheme)
    (h : (g ≫ infinityCoverMap k).appTop (lineCoord k) = 0) :
    (g ≫ (infinityCoverSource k).ι).appTop (lineCoord k) ^ Fintype.card k = 0 := by
  rw [← comp_infinityCoverMap_appTop_mul g, h, zero_mul]

/-- **Total ramification of `β` over `r = 0`.** Above a geometric point of `𝔸¹_k` outside the
open `r ≠ 0`, the covering `β` has exactly one geometric point, `u = 0`. -/
lemma infinityCover_unique_geometricFiber (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ 𝔸¹[k])
    (hx : x.base (IsLocalRing.closedPoint Ω) ∉ Set.range (infinityCoverBase k).ι.base) :
    Nonempty (Unique (Scheme.Hom.GeometricFiber (infinityCoverMap k) x)) := by
  have hF : IsField Γ(Spec (.of Ω), ⊤) := Scheme.isField_Γ_Spec (Field.toIsField Ω)
  have := hF.isDomain
  have hx0 : x.appTop (lineCoord k) = 0 := by
    by_contra hne
    refine hx ?_
    rw [Scheme.Opens.range_ι]
    exact (Scheme.Hom.appTop_ne_zero_iff_mem_basicOpen hF x _ _).1 hne
  have hq : Fintype.card k ≠ 0 := Fintype.card_pos.ne'
  have h₀ : infinityCoverZeroPoint k (x ≫ 𝔸¹[k] ↘ Spec (.of k)) ≫ infinityCoverMap k = x := by
    refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
    · rw [Category.assoc, infinityCoverMap_over, ← Category.assoc, infinityCoverZeroPoint_ι,
        AffineSpace.homOfVector_over]
    · have h₁ := comp_infinityCoverMap_appTop_mul
        (infinityCoverZeroPoint k (x ≫ 𝔸¹[k] ↘ Spec (.of k)))
      rw [infinityCoverZeroPoint_ι, AffineSpace.homOfVector_appTop_coord,
        zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card), zero_pow hq, sub_zero,
        mul_one] at h₁
      exact h₁.trans hx0.symm
  refine ⟨{ default := ⟨_, h₀⟩, uniq := fun y ↦ Subtype.ext ?_ }⟩
  refine infinityCoverSource_hom_ext ?_ ?_
  · show y.1 ≫ (infinityCoverSource k).ι ≫ 𝔸¹[k] ↘ Spec (.of k) =
      infinityCoverZeroPoint k (x ≫ 𝔸¹[k] ↘ Spec (.of k)) ≫ (infinityCoverSource k).ι ≫
        𝔸¹[k] ↘ Spec (.of k)
    rw [← infinityCoverMap_over, reassoc_of% y.2, reassoc_of% h₀]
  · show (y.1 ≫ (infinityCoverSource k).ι).appTop (lineCoord k) =
      (infinityCoverZeroPoint k (x ≫ 𝔸¹[k] ↘ Spec (.of k)) ≫
        (infinityCoverSource k).ι).appTop (lineCoord k)
    rw [infinityCoverZeroPoint_ι, AffineSpace.homOfVector_appTop_coord]
    refine pow_eq_zero_iff hq |>.1 (pow_card_eq_zero_of_comp_infinityCoverMap y.1 ?_)
    rw [y.2, hx0]

end Fibre

section ExtensionByZero

open _root_.AlgebraicGeometry.Etale

variable {k : Type u} [Field k] [Fintype k] {Λ : Type (u + 1)} [CommRing Λ]
  [Invertible (Fintype.card k : Λ)]

/-- The Artin–Schreier map `x ↦ x ^ q - x` of `𝔸¹_k`. -/
local notation "AS[" k "]" =>
  AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)

/-- **The extension by zero of `ℒ_ψ(1 / r)` across `r = 0`.** Let `ψ` be a character of `k` with
`ψ(c) - 1` a unit for some `c`. The extension by zero along the open `r ≠ 0` of `𝔸¹_k` of the
Artin–Schreier sheaf `w^* ℒ_ψ` of `w = 1 / r` is isomorphic to the `ψ`-isotypic component of
`β_* Λ` for the finite covering `β : E ⟶ 𝔸¹_k`, `r = u ^ q / (1 - u ^ (q - 1))`, with `k` acting by
`u ↦ u / (1 + a u)`. -/
theorem nonempty_iso_lowerShriek_artinSchreierSheaf_infinityCoverBaseInv (ψ : AddChar k Λ)
    {c : k} (hc : IsUnit (ψ c - 1)) :
    Nonempty (((infinityCoverBase k).ι)_!open[ModuleCat.{u + 1} Λ].obj
        ((infinityCoverBaseInv k)^*[ModuleCat.{u + 1} Λ].obj (artinSchreierSheaf ψ)) ≅
      image (isotypicIdempotent (infinityCoverMap k) (infinityCoverAction k)
        infinityCoverAction_comp_infinityCoverMap ψ)) := by
  have : IsFinite AS[k] := AffineSpace.isFinite_artinSchreierMap _ _ Fintype.one_lt_card.ne'
  exact nonempty_iso_openImmersionLowerShriek_image_isotypicIdempotent_of_iso
    (infinityCoverMap k) (infinityCoverBase k).ι (infinityCoverRestrict k)
    (infinityCoverOpen k).ι isPullback_infinityCoverRestrict (infinityCoverAction k)
    infinityCoverAction_comp_infinityCoverMap ψ (infinityCoverOpenAction k)
    infinityCoverOpenAction_comp_infinityCoverRestrict infinityCoverOpenAction_ι
    infinityCoverAction_add hc infinityCover_unique_geometricFiber
    (upperStarImageIsotypicIdempotentIso AS[k] (infinityCoverBaseInv k)
      (infinityCoverRestrict k) (infinityCoverOpenInv k) isPullback_infinityCoverOpenInv
      (artinSchreierTranslation k) (artinSchreierTranslation_comp_artinSchreierMap k)
      (infinityCoverOpenAction k) infinityCoverOpenAction_comp_infinityCoverRestrict
      infinityCoverOpenAction_comp_infinityCoverOpenInv ψ)

end ExtensionByZero

end Langlands.AlgebraicGeometry
