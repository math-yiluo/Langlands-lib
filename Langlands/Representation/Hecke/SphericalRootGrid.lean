import Langlands.Representation.Hecke.SphericalPositiveSum
import Langlands.Representation.Hecke.SphericalAffineGallery
import Langlands.Geometry.Building.AffineDerivativeRootPairing
import Langlands.Geometry.Building.AffineChamberTransitivity

/-! # Integral affine roots and a regular dominant translation -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open Geometry.Building Geometry.Building.AffineRootSystem
open Geometry.Building.AffineRootSystem.GalleryGeometry

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} {x : A}

/-- The affine roots are all the integral shifts at `x` of a nonempty reduced system. -/
structure RootGrid (Ψ : Set (A →ᵃ[ℝ] ℝ)) (x : A) : Prop where
  sys : IsAffineRootSystemWithRankZero Ψ
  red : sys.derivativePairing.IsReduced
  ne : (derivativeRoots Ψ).Nonempty
  mem : ∀ ψ : A →ᵃ[ℝ] ℝ, ψ ∈ Ψ ↔ ψ.linear ∈ derivativeRoots Ψ ∧ ∃ n : ℤ, ψ x = n

/-- A base, a dominant translation, and a small displacement into the chamber at `x`. -/
structure Sector (Ψ : Set (A →ᵃ[ℝ] ℝ)) (x : A) where
  grid : RootGrid Ψ x
  base : grid.sys.derivativePairing.Base
  list : List base.support
  two : ∀ i : base.support, i.val.val (list.map fun j => grid.sys.derivativeCoroot j.val).sum = 2
  d : V
  small : ∀ a : derivativeRoots Ψ, base.IsPos a → 0 < a.val d ∧ a.val d < 1

namespace Sector

private theorem pos_eval {h : IsAffineRootSystemWithRankZero Ψ}
    (_hr : h.derivativePairing.IsReduced) {b : h.derivativePairing.Base} (v : V)
    (hv : ∀ i : b.support, i.val.val v = 2) {a : derivativeRoots Ψ} (ha : b.IsPos a) :
    2 ≤ a.val v := by
  let := h.finite_derivativeRoots.to_subtype
  apply ha.induction_on_add (p := fun a => 2 ≤ a.val v)
  · exact fun i hi => (hv ⟨i, hi⟩).ge
  intro i j k he hi hj
  change k.val = i.val + j.val at he
  rw [he, LinearMap.add_apply, hv ⟨j, hj⟩]
  linarith

theorem nonempty (g : RootGrid Ψ x) : Nonempty (Sector Ψ x) := by
  let := g.sys.finite_derivativeRoots.to_subtype
  let := g.red
  obtain ⟨b⟩ := g.sys.derivativePairing.nonempty_base
  obtain ⟨L, hL⟩ := exists_simple_list b.flip
  let v := (L.map fun j => g.sys.derivativeCoroot j.val).sum
  change ∀ i : b.support, i.val.val v = 2 at hL
  obtain ⟨m, hm⟩ := (Set.finite_range fun a : derivativeRoots Ψ => a.val v).bddAbove
  let := g.ne.to_subtype
  obtain ⟨i, hi⟩ := b.support_nonempty
  have hm' (a : derivativeRoots Ψ) : a.val v ≤ m := hm (Set.mem_range_self a)
  have hm0 : 0 < m + 1 := by linarith [hm' i, hL ⟨i, hi⟩]
  refine ⟨g, b, L, hL, (m + 1)⁻¹ • v, ?_⟩
  intro a ha
  rw [map_smul, smul_eq_mul, inv_mul_eq_div]
  exact ⟨div_pos (by linarith [pos_eval g.red v hL ha]) hm0,
    (div_lt_one hm0).mpr (by linarith [hm' a])⟩

variable (C : Sector Ψ x)

abbrev cor (a : derivativeRoots Ψ) : V := C.grid.sys.derivativeCoroot a

def ray : V := (C.list.map fun j => C.cor j.val).sum

theorem ray_eval {a : derivativeRoots Ψ} (ha : C.base.IsPos a) : 2 ≤ a.val C.ray :=
  pos_eval C.grid.red _ C.two ha

theorem simple_ne : Nonempty C.base.support := by
  let := C.grid.ne.to_subtype
  exact C.base.support_nonempty.to_subtype

theorem ray_ne : C.ray ≠ 0 := by
  obtain ⟨i⟩ := C.simple_ne
  have hi : i.val.val C.ray = 2 := C.two i
  intro h
  rw [h, map_zero] at hi
  norm_num at hi

def point : A := C.d +ᵥ x

abbrev arr : IsLocallyFiniteReflectionArrangement Ψ :=
  C.grid.sys.isLocallyFiniteReflectionArrangement

def form (x : A) (a : derivativeRoots Ψ) (n : ℤ) : A →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun y => a.val (y -ᵥ x) - n) a.val x (by intro y; simp [sub_eq_add_neg])

@[simp] theorem form_apply (a : derivativeRoots Ψ) (n : ℤ) (v : V) :
    form x a n (v +ᵥ x) = a.val v - n := by
  change a.val (_ -ᵥ x) - _ = _
  rw [vadd_vsub]

include C in
theorem form_mem (a : derivativeRoots Ψ) (n : ℤ) : form x a n ∈ Ψ := by
  refine (C.grid.mem _).mpr ⟨a.property, -n, ?_⟩
  change a.val (x -ᵥ x) - n = _
  simp

theorem coroot (a : derivativeRoots Ψ) (n : ℤ) : IsCoroot Ψ (form x a n) (C.cor a) := by
  refine ⟨C.grid.sys.derivative_apply_coroot a, ?_⟩
  intro ψ hψ
  have he := (C.grid.sys.isCoroot_derivativeCoroot a).2 ψ hψ
  obtain ⟨m, hm⟩ := ((C.grid.mem _).mp hψ).2
  obtain ⟨k, hk⟩ := C.grid.sys.coroot_integral _ hψ _ (C.grid.sys.derivativeRootLift_mem a)
    _ (C.grid.sys.isCoroot_derivativeCoroot a)
  apply (C.grid.mem _).mpr
  constructor
  · have hh := linear_mem_derivativeRoots he
    rw [AffineMap.sub_linear, AffineMap.smul_linear, C.grid.sys.linear_derivativeRootLift] at hh
    exact hh
  · refine ⟨m - k * (-n), ?_⟩
    have h0 : form x a n x = -n := by change a.val (x -ᵥ x) - n = _; simp
    change ψ x - ψ.linear (C.grid.sys.derivativeCoroot a) * form x a n x = _
    rw [h0, hk, hm]; push_cast; rfl

def refl (a : derivativeRoots Ψ) (n : ℤ) : affineWeylGroup Ψ :=
  ⟨affineReflection (form x a n) (C.coroot a n).1,
    affineReflection_mem_affineWeylGroup (C.form_mem a n) (C.coroot a n)⟩

theorem refl_apply (a : derivativeRoots Ψ) (n : ℤ) (y : A) :
    (C.refl a n).val y = (-form x a n y) • C.cor a +ᵥ y := rfl

theorem refl_sq (a : derivativeRoots Ψ) (n : ℤ) : C.refl a n * C.refl a n = 1 :=
  Subtype.ext (affineReflection_mul_self _ _)

theorem oriented {ψ : A →ᵃ[ℝ] ℝ} (hψ : ψ ∈ Ψ) :
    ∃ a : derivativeRoots Ψ, C.base.IsPos a ∧ ∃ n : ℤ,
      ψ = form x a n ∨ ψ = -form x a n := by
  obtain ⟨h, m, hm⟩ := (C.grid.mem ψ).mp hψ
  let P := C.grid.sys.derivativePairing
  let := P.indexNeg
  let a : derivativeRoots Ψ := ⟨ψ.linear, h⟩
  have he (y : A) : ψ y = a.val (y -ᵥ x) + m := by
    calc
      _ = ψ ((y -ᵥ x) +ᵥ x) := by rw [vsub_vadd]
      _ = _ := by rw [AffineMap.map_vadd, hm]; rfl
  rcases RootPairing.Base.IsPos.or_neg C.base a with ha | ha
  · refine ⟨a, ha, -m, Or.inl ?_⟩
    ext y
    change ψ y = a.val (y -ᵥ x) - ↑(-m)
    rw [he, Int.cast_neg, sub_neg_eq_add]
  · refine ⟨-a, ha, m, Or.inr ?_⟩
    have hn : (-a).val = -a.val := (P.root_eq_neg_iff (i := -a) (j := a)).mpr rfl
    ext y
    change ψ y = -((-a).val (y -ᵥ x) - ↑m)
    rw [he, hn, LinearMap.neg_apply]
    ring

private theorem signs {u : ℝ} (hu : 0 < u ∧ u < 1) (n : ℤ) (r : ℝ) (hr : r ≠ 0) :
    r * (u - n) ≠ 0 ∧ (SignType.sign (r * (0 - n)) = 0 ∨
      SignType.sign (r * (0 - n)) = SignType.sign (r * (u - n))) := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have h : (n : ℝ) < 0 := by exact_mod_cast hn
    have hs := (show 0 < u - n by linarith [hu.1])
    refine ⟨mul_ne_zero hr hs.ne', Or.inr ?_⟩
    rw [sign_mul, sign_mul, sign_pos hs, sign_pos (show 0 < (0 : ℝ) - n by linarith)]
  · subst n
    simp [hr, hu.1.ne']
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hs := (show u - n < 0 by linarith [hu.2])
    refine ⟨mul_ne_zero hr hs.ne, Or.inr ?_⟩
    rw [sign_mul, sign_mul, sign_neg hs, sign_neg (show (0 : ℝ) - n < 0 by linarith)]

theorem point_sign {ψ : A →ᵃ[ℝ] ℝ} (hψ : ψ ∈ Ψ) : ψ C.point ≠ 0 ∧
    (SignType.sign (ψ x) = 0 ∨ SignType.sign (ψ x) = SignType.sign (ψ C.point)) := by
  obtain ⟨a, ha, n, h⟩ := C.oriented hψ
  have h0 : form x a n x = 0 - n := by change a.val (x -ᵥ x) - n = _; simp
  rcases h with rfl | rfl
  · simpa only [point, form_apply, h0, one_mul] using signs (C.small a ha) n 1 one_ne_zero
  · have neg (y : A) : (-form x a n) y = -(form x a n y) := rfl
    simpa only [point, neg, form_apply, h0, neg_one_mul] using
      signs (C.small a ha) n (-1) (by norm_num)

theorem regular : IsRegular Ψ C.point := fun _ hψ => (C.point_sign hψ).1

theorem incident : x ∈ facetClosure Ψ C.point := fun _ hψ => (C.point_sign hψ).2

abbrev gal := affineGallery C.arr C.regular

def coord (a : derivativeRoots Ψ) (g : affineWeylGroup Ψ) : ℝ :=
  a.val (g.val C.point -ᵥ x)

@[simp] theorem coord_one (a : derivativeRoots Ψ) : C.coord a 1 = a.val C.d := by
  change a.val ((C.d +ᵥ x) -ᵥ x) = _
  rw [vadd_vsub]

theorem cross_iff (a : derivativeRoots Ψ) (n : ℤ) (g h : affineWeylGroup Ψ) :
    C.refl a n ∈ C.gal.cross g h ↔ (C.coord a g - n) * (C.coord a h - n) < 0 :=
  separates_iff C.arr (C.form_mem a n) (C.coroot a n) _ _

theorem cross_repr {g h r : affineWeylGroup Ψ} (hr : r ∈ C.gal.cross g h) :
    ∃ a : derivativeRoots Ψ, C.base.IsPos a ∧ ∃ n : ℤ, r = C.refl a n := by
  obtain ⟨ψ, hψ, v, hv, he, _⟩ := hr
  obtain ⟨a, ha, n, h⟩ := C.oriented hψ
  refine ⟨a, ha, n, Subtype.ext (he.trans ?_)⟩
  rcases h with h | h
  · exact affineReflection_eq_of_eq_smul C.arr (C.coroot a n) hv
      (c := 1) (by rw [one_smul, h])
  · exact affineReflection_eq_of_eq_smul C.arr (C.coroot a n) hv
      (c := -1) (by rw [neg_one_smul, h])

end Sector

end Langlands.Hecke.SphericalTranslation
