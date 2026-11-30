import Langlands.AbelianScheme.Tate.PrimeAdic
import Mathlib.RingTheory.Flat.Localization

/-! # Prime-adic Tate maps induced by homomorphisms of point groups -/

set_option maxHeartbeats 800000

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Tate
universe u v
variable {S : Scheme.{u}} {G : Grp (Over S)} [IsCommMonObj G.X] {T : Over S}
variable {S' : Scheme.{v}} {H : Grp (Over S')} [IsCommMonObj H.X] {T' : Over S'}

/-- A homomorphism of point groups restricts to the `n`-torsion levels. -/
def pointLevelMap (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) (n : ℕ) : Level G T n →+ Level H T' n :=
  MonoidHom.toAdditive {
    toFun := fun x => ⟨φ x.val, by
      rw [mem_levelGroup, ← map_pow, (mem_levelGroup G T n x.val).mp x.property, map_one]⟩
    map_one' := by apply Subtype.ext; exact map_one φ
    map_mul' := fun x y => by apply Subtype.ext; exact _root_.map_mul φ x.val y.val }

@[simp]
lemma toSection_pointLevelMap (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) (n : ℕ) (x : Level G T n) :
    (Additive.toMul (pointLevelMap φ n x)).val = φ (Additive.toMul x).val := rfl

lemma pointLevelMap_transition (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) {n m : ℕ} (h : n ∣ m)
    (x : Level G T m) :
    pointLevelMap φ n (transition G T h x) = transition H T' h (pointLevelMap φ m x) := by
  apply toSection_injective H T' n
  exact map_pow φ _ _

lemma pointLevelMap_injective {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Injective φ)
    (n : ℕ) : Function.Injective (pointLevelMap φ n) := fun _ _ h =>
  Subtype.ext (hφ (congrArg (fun z : Level H T' n => (Additive.toMul z).val) h))

/-- A homomorphism of point groups which is injective on `n`-torsion and maps the `n`-torsion
onto the `n`-torsion of the target induces a bijection of `n`-torsion levels. -/
lemma pointLevelMap_bijective {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} {n : ℕ}
    (hinj : ∀ x : T ⟶ G.X, x ^ n = 1 → φ x = 1 → x = 1)
    (hsurj : ∀ y : T' ⟶ H.X, y ^ n = 1 → ∃ x : T ⟶ G.X, x ^ n = 1 ∧ φ x = y) :
    Function.Bijective (pointLevelMap φ n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha => ?_, fun b => ?_⟩
  · have h1 : φ (Additive.toMul a).val = 1 :=
      congrArg (fun z : Level H T' n => (Additive.toMul z).val) ha
    have h2 := hinj _ ((mem_levelGroup G T n _).mp (Additive.toMul a).property) h1
    exact toSection_injective G T n h2
  · obtain ⟨x, hx, hφx⟩ := hsurj (Additive.toMul b).val
      ((mem_levelGroup H T' n _).mp (Additive.toMul b).property)
    exact ⟨Additive.ofMul ⟨x, (mem_levelGroup G T n x).mpr hx⟩, toSection_injective H T' n hφx⟩

namespace PrimeAdic
variable (p : ℕ) [Fact p.Prime]

/-- The torsion-level map is linear for the residue scalar actions of `ℤ_[p]`. -/
def pointLevelMapLinear (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) (n : ℕ) :
    Level G T (p ^ n) →ₗ[ℤ_[p]] Level H T' (p ^ n) where
  toAddHom := pointLevelMap φ (p ^ n)
  map_smul' a x := by
    change pointLevelMap φ (p ^ n) (PadicInt.toZModPow n a • x) =
      PadicInt.toZModPow n a • pointLevelMap φ (p ^ n) x
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n a)
    rw [← hb]
    simp only [Int.cast_smul_eq_zsmul, map_zsmul]

/-- The prime-adic Tate map induced by a homomorphism of point groups, coordinatewise. -/
def pointMap (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) : Integral G T p →ₗ[ℤ_[p]] Integral H T' p :=
  lift H T' p (fun n => (pointLevelMapLinear p φ n).comp (evaluation G T p n)) (by
    intro n x
    change transition H T' _ (pointLevelMap φ (p ^ (n + 1)) (x.val (n + 1))) =
      pointLevelMap φ (p ^ n) (x.val n)
    rw [← pointLevelMap_transition, x.property n])

@[simp]
lemma evaluation_pointMap (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) (n : ℕ) (x : Integral G T p) :
    evaluation H T' p n (pointMap p φ x) = pointLevelMap φ (p ^ n) (evaluation G T p n x) :=
  rfl

lemma pointMap_injective {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Injective φ) :
    Function.Injective (pointMap p φ) := by
  intro x y h
  apply Subtype.ext
  funext n
  exact pointLevelMap_injective hφ (p ^ n)
    (congrArg (fun z => evaluation H T' p n z) h)

/-- For an injective homomorphism of point groups, a coherent family lies in the image of the
induced Tate map as soon as every coordinate is the image of a point. -/
lemma mem_range_pointMap {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Injective φ)
    (y : Integral H T' p)
    (hy : ∀ n, ∃ x : T ⟶ G.X, φ x = (Additive.toMul (evaluation H T' p n y)).val) :
    y ∈ LinearMap.range (pointMap p φ) := by
  choose x hx using hy
  have hxl : ∀ n, x n ∈ levelGroup G T (p ^ n) := by
    intro n
    rw [mem_levelGroup]
    apply hφ
    rw [map_pow, hx n, map_one]
    exact (mem_levelGroup H T' (p ^ n) _).mp (Additive.toMul (evaluation H T' p n y)).property
  let z : ∀ n : ℕ, Level G T (p ^ n) := fun n => Additive.ofMul ⟨x n, hxl n⟩
  have hz : z ∈ coherent G T p := by
    intro n
    apply pointLevelMap_injective hφ (p ^ n)
    rw [pointLevelMap_transition]
    have e : ∀ m, pointLevelMap φ (p ^ m) (z m) = evaluation H T' p m y := by
      intro m
      apply toSection_injective H T' (p ^ m)
      exact hx m
    rw [e, e]
    exact evaluation_transition H T' p n y
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Subtype.ext
  funext n
  apply toSection_injective H T' (p ^ n)
  exact hx n

/-- If every point of the target is the image of a point and the homomorphism is injective,
the induced Tate map is a linear equivalence. -/
def pointMapEquiv {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Bijective φ) :
    Integral G T p ≃ₗ[ℤ_[p]] Integral H T' p :=
  LinearEquiv.ofBijective (pointMap p φ)
    ⟨pointMap_injective p hφ.1, fun y => mem_range_pointMap p hφ.1 y (fun _ => hφ.2 _)⟩

/-- The rational prime-adic Tate map induced by a homomorphism of point groups. -/
def rationalPointMap (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) :
    Rational G T p →ₗ[ℚ_[p]] Rational H T' p :=
  (pointMap p φ).baseChange ℚ_[p]

@[simp]
lemma rationalPointMap_tmul (φ : (T ⟶ G.X) →* (T' ⟶ H.X)) (a : ℚ_[p]) (x : Integral G T p) :
    rationalPointMap p φ (a ⊗ₜ[ℤ_[p]] x) = a ⊗ₜ[ℤ_[p]] pointMap p φ x :=
  LinearMap.baseChange_tmul _ _ _

instance : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])

lemma rationalPointMap_injective {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Injective φ) :
    Function.Injective (rationalPointMap p φ) := by
  change Function.Injective ((pointMap p φ).baseChange ℚ_[p])
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (pointMap_injective p hφ)

/-- For an injective homomorphism of point groups, the rational Tate map is surjective when a
fixed positive power of every point of the target is the image of a point. -/
lemma rationalPointMap_surjective {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Injective φ)
    {e : ℕ} (he : 0 < e) (hs : ∀ y : T' ⟶ H.X, ∃ x : T ⟶ G.X, φ x = y ^ e) :
    Function.Surjective (rationalPointMap p φ) := by
  have hrange : ∀ y : Integral H T' p, e • y ∈ LinearMap.range (pointMap p φ) := by
    intro y
    apply mem_range_pointMap p hφ
    intro n
    obtain ⟨x, hx⟩ := hs (Additive.toMul (evaluation H T' p n y)).val
    exact ⟨x, hx⟩
  have he' : (e : ℚ_[p]) ≠ 0 := by exact_mod_cast he.ne'
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨x, hx⟩ := hrange y
    refine ⟨(a * (e : ℚ_[p])⁻¹) ⊗ₜ[ℤ_[p]] x, ?_⟩
    have ha : (e : ℤ_[p]) • (a * (e : ℚ_[p])⁻¹) = a := by
      rw [Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul]
      field_simp
    rw [rationalPointMap_tmul, hx, ← Nat.cast_smul_eq_nsmul ℤ_[p] e y,
      ← TensorProduct.smul_tmul, ha]
  | add w₁ w₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂

/-- An injective homomorphism of point groups whose image contains a fixed positive power
of every point induces a linear equivalence of rational prime-adic Tate modules. -/
def rationalPointMapEquiv {φ : (T ⟶ G.X) →* (T' ⟶ H.X)} (hφ : Function.Injective φ)
    {e : ℕ} (he : 0 < e) (hs : ∀ y : T' ⟶ H.X, ∃ x : T ⟶ G.X, φ x = y ^ e) :
    Rational G T p ≃ₗ[ℚ_[p]] Rational H T' p :=
  LinearEquiv.ofBijective (rationalPointMap p φ)
    ⟨rationalPointMap_injective p hφ, rationalPointMap_surjective p hφ he hs⟩

/-- A homomorphism of point groups inducing bijections on all `p`-power torsion levels induces
a bijective Tate map. -/
lemma pointMap_bijective_of_level {φ : (T ⟶ G.X) →* (T' ⟶ H.X)}
    (h : ∀ n, Function.Bijective (pointLevelMap φ (p ^ n))) :
    Function.Bijective (pointMap p φ) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    exact (h n).1 (congrArg (fun z => evaluation H T' p n z) hxy)
  · intro y
    choose z hz using fun n => (h n).2 (evaluation H T' p n y)
    have hc : z ∈ coherent G T p := by
      intro n
      apply (h n).1
      rw [pointLevelMap_transition, hz, hz]
      exact evaluation_transition H T' p n y
    exact ⟨⟨z, hc⟩, Subtype.ext (funext hz)⟩

lemma rationalPointMap_bijective_of_level {φ : (T ⟶ G.X) →* (T' ⟶ H.X)}
    (h : ∀ n, Function.Bijective (pointLevelMap φ (p ^ n))) :
    Function.Bijective (rationalPointMap p φ) := by
  have hb := pointMap_bijective_of_level p h
  change Function.Bijective ((pointMap p φ).baseChange ℚ_[p])
  rw [LinearMap.baseChange_eq_lTensor]
  exact ⟨Module.Flat.lTensor_preserves_injective_linearMap _ hb.1,
    LinearMap.lTensor_surjective _ hb.2⟩

/-- A homomorphism of point groups inducing bijections on all `p`-power torsion levels induces
a linear equivalence of rational prime-adic Tate modules. -/
def rationalPointMapEquivOfLevel {φ : (T ⟶ G.X) →* (T' ⟶ H.X)}
    (h : ∀ n, Function.Bijective (pointLevelMap φ (p ^ n))) :
    Rational G T p ≃ₗ[ℚ_[p]] Rational H T' p :=
  LinearEquiv.ofBijective (rationalPointMap p φ) (rationalPointMap_bijective_of_level p h)

end PrimeAdic
end Langlands.GroupScheme.Tate
