import Langlands.Covering.GenuineAutomorphicForms
import Langlands.Covering.GenuineConstantTerms
import Langlands.Covering.GenuineCutArchimedeanRepresentatives

/-! # Finite and archimedean parts of lifted cut elements -/

noncomputable section

universe u v

open Langlands.Automorphic Langlands.GeneralLinear Langlands.Global NumberField
  Filter Set Topology Multiplicative

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r a b : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

local notation "Mf" => Matrix (Fin a) (Fin b) (FiniteAdeles K)
local notation "Mi" => Matrix (Fin a) (Fin b) (mixedEmbedding.mixedSpace K)
local notation "Ma" => Matrix (Fin a) (Fin b) (Adeles K)
local notation "coord" => InfiniteAdeleRing.ringEquiv_mixedSpace K

/-- The archimedean entries of an adelic cut matrix in mixed coordinates. -/
def cutArchimedeanPart : Ma →ₜ+ Mi where
  toFun X := X.map (fun x => coord x.1)
  map_zero' := Matrix.ext fun _ _ => map_zero coord
  map_add' _ _ := Matrix.ext fun _ _ => map_add coord _ _
  continuous_toFun := continuous_id.matrix_map ((continuous_infiniteAdeleCoordinates K).comp continuous_fst)

/-- Insert finite cut entries with zero archimedean entries, then lift. -/
def cutFiniteLift (U : UnipotentLiftFamily p s) (h : a + b = r) : Multiplicative Mf →ₜ* E where
  toFun X := U.lift h (Multiplicative.ofAdd (X.toAdd.map (fun y => (0, y))))
  map_one' := by
    change U.lift h (Multiplicative.ofAdd ((0 : Mf).map (fun y => (0, y)))) = 1
    change U.lift h 1 = 1
    exact map_one (U.lift h)
  map_mul' X Y := by
    rw [← map_mul]
    congr 2
    exact Matrix.ext fun _ _ => Prod.ext (zero_add _).symm rfl
  continuous_toFun := (U.continuous_lift h).comp
    (continuous_id.matrix_map (continuous_const.prodMk continuous_id))

/-- Insert a cut in mixed archimedean coordinates with zero finite entries, then lift. -/
def cutArchimedeanLift (U : UnipotentLiftFamily p s) (h : a + b = r) : Multiplicative Mi →ₜ* E where
  toFun X := U.lift h (Multiplicative.ofAdd (X.toAdd.map (fun y => ((coord).symm y, 0))))
  map_one' := by
    change U.lift h (Multiplicative.ofAdd ((0 : Mi).map (fun y => ((coord).symm y, 0)))) = 1
    have he : (0 : Mi).map (fun y => (((coord).symm y, 0) : Adeles K)) = 0 := by
      apply Matrix.ext
      intro i j
      exact Prod.ext (map_zero (coord).symm) rfl
    rw [he, ofAdd_zero, map_one]
  map_mul' X Y := by
    rw [← map_mul]
    congr 2
    apply Matrix.ext
    intro i j
    exact Prod.ext (map_add (coord).symm _ _) (zero_add _).symm
  continuous_toFun := (U.continuous_lift h).comp
    (continuous_id.matrix_map ((continuous_infiniteAdeleCoordinates_symm K).prodMk continuous_const))

/-- The two local parts multiply to the original lift. -/
theorem cutArchimedeanLift_mul_cutFiniteLift (U : UnipotentLiftFamily p s) (h : a + b = r)
    (X : Ma) : cutArchimedeanLift U h (Multiplicative.ofAdd (cutArchimedeanPart X)) *
      cutFiniteLift U h (Multiplicative.ofAdd (cutFinitePart X)) = U.lift h (Multiplicative.ofAdd X) := by
  change U.lift h _ * U.lift h _ = _
  rw [← map_mul]
  congr 2
  apply Matrix.ext
  intro i j
  change (((coord).symm (coord (X i j).1), 0) + (0, (X i j).2) : Adeles K) = X i j
  rw [(coord).symm_apply_apply]
  exact Prod.ext (add_zero _) (zero_add _)

@[simp]
theorem infinite_projection_cutFiniteLift (U : UnipotentLiftFamily p s) (h : a + b = r)
    (X : Multiplicative Mf) : AdelicGL.infinite K r (p (cutFiniteLift U h X)) = 1 := by
  change AdelicGL.infinite K r (p (U.lift h (Multiplicative.ofAdd _))) = 1
  rw [U.isUnipotentLift h]
  change Matrix.GeneralLinearGroup.map _ (blockUnipotent h _) = _
  rw [map_blockUnipotent]
  exact blockUnipotent_zero (R := InfiniteAdeleRing K) h

@[simp]
theorem finite_projection_cutArchimedeanLift (U : UnipotentLiftFamily p s) (h : a + b = r)
    (X : Multiplicative Mi) : AdelicGL.finite K r (p (cutArchimedeanLift U h X)) = 1 := by
  change AdelicGL.finite K r (p (U.lift h (Multiplicative.ofAdd _))) = 1
  rw [U.isUnipotentLift h]
  change Matrix.GeneralLinearGroup.map _ (blockUnipotent h _) = _
  rw [map_blockUnipotent]
  exact blockUnipotent_zero (R := FiniteAdeles K) h

theorem infinite_coordinates_projection_cutArchimedeanLift (U : UnipotentLiftFamily p s)
    (h : a + b = r) (X : Mi) : archimedeanGLCoordinates K r
      (AdelicGL.infinite K r (p (cutArchimedeanLift U h (Multiplicative.ofAdd X)))) =
      blockUnipotent h X := by
  change archimedeanGLCoordinates K r (AdelicGL.infinite K r (p (U.lift h (Multiplicative.ofAdd _)))) = _
  rw [U.isUnipotentLift h]
  change Matrix.GeneralLinearGroup.map (coord).toRingHom
    (Matrix.GeneralLinearGroup.map _ (blockUnipotent h _)) = _
  rw [map_blockUnipotent, map_blockUnipotent]
  congr 1
  exact Matrix.ext fun i j => (coord).apply_symm_apply (X i j)

omit [TopologicalSpace E] in
/-- Homomorphisms from an additive vector space into a cover with finite-exponent central
kernel are determined by their projection. -/
theorem eq_of_comp_eq_on_divisible {V : Type*} [AddCommGroup V] [Module K V]
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) {f g : Multiplicative V →* E}
    (hfg : ∀ x, p (f x) = p (g x)) : f = g := by
  let q (x : V) := f (Multiplicative.ofAdd x) * (g (Multiplicative.ofAdd x))⁻¹
  have hq (x : V) : p (q x) = 1 := by simp [q, hfg]
  have hadd (x y : V) : q (x + y) = q y * q x := by
    have hc := hcent (q y) (hq y) (f (Multiplicative.ofAdd x))
    calc
      q (x + y) = f (Multiplicative.ofAdd x) * q y * (g (Multiplicative.ofAdd x))⁻¹ := by
        simp only [q, ofAdd_add, map_mul, mul_inv_rev, mul_assoc]
      _ = q y * q x := by rw [← hc]; simp only [q, mul_assoc]
  ext x
  exact mul_inv_eq_one.mp (eq_one_of_divisible (K := K) hm q hadd (by simp [q])
    (fun y => hker _ (hq y)) x)

omit [TopologicalSpace E] in
/-- A lift of a purely archimedean point commutes with divisible families of finite lifts. -/
theorem commute_of_finite_family {V : Type*} [AddCommGroup V] [Module K V]
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (g : E) (hg : AdelicGL.finite K r (p g) = 1)
    (u : Multiplicative V →* E) (hu : ∀ Y, AdelicGL.infinite K r (p (u Y)) = 1)
    (X : Multiplicative V) : Commute g (u X) := by
  have hcomm (Y : Multiplicative V) : Commute (p g) (p (u Y)) := by
    apply (AdelicGL.split K r).injective
    simp only [map_mul]
    change (AdelicGL.infinite K r (p g) * AdelicGL.infinite K r (p (u Y)),
      AdelicGL.finite K r (p g) * AdelicGL.finite K r (p (u Y))) =
      (AdelicGL.infinite K r (p (u Y)) * AdelicGL.infinite K r (p g),
      AdelicGL.finite K r (p (u Y)) * AdelicGL.finite K r (p g))
    simp [hg, hu Y]
  have he : (MulAut.conj g).toMonoidHom.comp u = u := by
    apply eq_of_comp_eq_on_divisible hcent hm hker
    intro Y
    change p (g * u Y * g⁻¹) = p (u Y)
    rw [map_mul, map_mul, map_inv, (hcomm Y).eq, mul_inv_cancel_right]
  have hx : g * u X * g⁻¹ = u X := DFunLike.congr_fun he X
  exact mul_inv_eq_iff_eq_mul.mp hx

variable [IsTopologicalGroup E] {φ : E → ℂ}

/-- Near zero, the finite part of a cut can be moved to the right of a product with compact
outer factors and a purely archimedean middle factor, where it fixes a finite-level function. -/
theorem eventually_cutFiniteLift_rightInvariant (U : UnipotentLiftFamily p s) (h : a + b = r)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (hφ : HasFiniteLevel p φ)
    {L R : Set E} (hL : IsCompact L) (hR : IsCompact R) :
    ∀ᶠ X : Mf in 𝓝 0, ∀ l ∈ L, ∀ k ∈ R, ∀ d : E,
      AdelicGL.finite K r (p d) = 1 → ∀ j : ℕ, ∀ e : E,
        φ (e * (cutFiniteLift U h (Multiplicative.ofAdd X)) ^ j * (l * d * k)) =
          φ (e * (l * d * k)) := by
  let u := cutFiniteLift U h
  let T (X : Mf) (lk : E × E) := lk.2⁻¹ * (lk.1⁻¹ * u (Multiplicative.ofAdd X) * lk.1) * lk.2
  have hT : Continuous (fun z : Mf × (E × E) => T z.1 z.2) := by
    unfold T
    have hu : Continuous (fun z : Mf × (E × E) => u (Multiplicative.ofAdd z.1)) :=
      u.continuous.comp continuous_fst
    exact ((continuous_snd.snd.inv.mul ((continuous_snd.fst.inv.mul hu).mul
      continuous_snd.fst)).mul continuous_snd.snd)
  have hT0 (lk : E × E) : T 0 lk = 1 := by simp [T, u]
  have hnear (lk : E × E) (_ : lk ∈ L ×ˢ R) :
      ∀ᶠ z : Mf × (E × E) in 𝓝 (0, lk), ∀ e, φ (e * T z.1 z.2) = φ e := by
    have ht : Tendsto (fun z : Mf × (E × E) => T z.1 z.2) (𝓝 (0, lk)) (𝓝 1) := by
      simpa only [ContinuousAt, hT0] using hT.continuousAt (x := (0, lk))
    filter_upwards [ht.eventually hφ] with z hz
    exact hz (by simp [T, u])
  have hnear' : ∀ᶠ X : Mf in 𝓝 0, ∀ lk ∈ L ×ˢ R, ∀ e, φ (e * T X lk) = φ e :=
    (hL.prod hR).eventually_forall_of_forall_eventually (P := fun X lk => ∀ e, φ (e * T X lk) = φ e) hnear
  filter_upwards [hnear'] with X hX l hl k hk d hd j e
  let f := u (Multiplicative.ofAdd X)
  let t := T X (l, k)
  have hfix := hX (l, k) ⟨hl, hk⟩
  have hc : Commute d (l⁻¹ * f * l) := by
    let c := (MulAut.conj l⁻¹).toMonoidHom.comp u.toMonoidHom
    have hfin (Y : Multiplicative Mf) : AdelicGL.infinite K r (p (c Y)) = 1 := by
      change AdelicGL.infinite K r (p (l⁻¹ * u Y * l⁻¹⁻¹)) = 1
      simp [u]
    change Commute d (l⁻¹ * u.toMonoidHom (Multiplicative.ofAdd X) * l)
    simpa only [c, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      using commute_of_finite_family hcent hm hker d hd c hfin (Multiplicative.ofAdd X)
  have hmove : f * (l * d * k) = (l * d * k) * t := by
    calc
      _ = l * ((l⁻¹ * f * l) * d) * k := by group
      _ = l * (d * (l⁻¹ * f * l)) * k := by rw [← hc.eq]
      _ = _ := by change _ = _ * (k⁻¹ * (l⁻¹ * f * l) * k); group
  have hpow (j : ℕ) : f ^ j * (l * d * k) = (l * d * k) * t ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' f, pow_succ' t, mul_assoc, ih, ← mul_assoc f, hmove, mul_assoc]
  have hpowfix (j : ℕ) (g : E) : φ (g * t ^ j) = φ g := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, hfix, ih]
  calc
    _ = φ ((e * (l * d * k)) * t ^ j) := by
      change φ (e * f ^ j * (l * d * k)) = _
      rw [mul_assoc, hpow, ← mul_assoc]
    _ = _ := hpowfix j _

end Langlands.Covering.GenuineAutomorphic
