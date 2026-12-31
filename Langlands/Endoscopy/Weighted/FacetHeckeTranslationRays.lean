import Langlands.Endoscopy.Weighted.FacetHeckeRays
import Langlands.Endoscopy.Weighted.FacetHeckeFactor
import Langlands.Endoscopy.Weighted.FacetHeckeMotion
import Langlands.Endoscopy.Weighted.FacetHeckeWallParam
import Langlands.Endoscopy.Weighted.FacetHeckeLength

/-! # Opposite-ray decomposition for translations of an alcove -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ c₀ p l : ToralPoint D ℚ} {a : t.iwahoriWeyl v₀}

namespace Transport

omit [Finite k] in
theorem translation_pow (ha : t.IsTranslation a l) (m : ℕ) :
    t.IsTranslation (a ^ m : t.iwahoriWeyl v₀) (m • l) := by
  intro v hv
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change a.val ((a ^ m : t.iwahoriWeyl v₀).val v) = _
    rw [ha _ (position_iwahoriWeyl _ hv), ih, succ_nsmul, add_assoc]

omit [Finite k] in
/-- Powers in a common direction traverse disjoint families of walls on
opposite sides of a starting point. -/
theorem disjoint_translation_powers (ha : t.IsTranslation a l) (hc : t.Position c₀) (m n : ℕ) :
    Disjoint (t.crossingWalls (((a ^ m)⁻¹ : t.iwahoriWeyl v₀).val c₀) c₀)
      (t.crossingWalls c₀ ((a ^ n : t.iwahoriWeyl v₀).val c₀)) := by
  apply Set.disjoint_left.mpr
  intro H hx hy
  obtain ⟨j, c, rfl, -, -⟩ := hx.1
  have hp := position_iwahoriWeyl ((a ^ m)⁻¹ : t.iwahoriWeyl v₀) hc
  have h₁ := (separates_rootLevel_iff hp hc j c).mp hx.2
  have h₂ := (separates_rootLevel_iff hc (position_iwahoriWeyl (a ^ n) hc) j c).mp hy.2
  have hi : c₀ = ((a ^ m)⁻¹ : t.iwahoriWeyl v₀).val c₀ + m • l :=
    ((a ^ m : t.iwahoriWeyl v₀).val.apply_symm_apply c₀).symm.trans (translation_pow ha m _ hp)
  have he := LinearMap.congr_fun hi (D.datum.root j)
  rw [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul] at he
  rw [translation_pow ha n _ hc, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul] at h₂
  rcases le_total 0 (l (D.datum.root j)) with h | h
  · have hm := mul_nonneg (Nat.cast_nonneg (α := ℚ) m) h
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℚ) n) h
    rcases h₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · have hm := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) m) h
    have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) n) h
    rcases h₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

omit [Finite k] in
/-- The inverse conjugate of a translation again acts by a translation. -/
theorem conj_translation (ha : t.IsTranslation a l) (w : t.iwahoriWeyl v₀) :
    ∃ l', t.IsTranslation (w⁻¹ * a * w : t.iwahoriWeyl v₀) l' := by
  obtain ⟨u, -, hu⟩ := iwahoriWeyl_linearPart w⁻¹
  refine ⟨toralMotion u l, fun v hv => ?_⟩
  have hv' := position_iwahoriWeyl w hv
  have h := hu _ _ (position_iwahoriWeyl a hv') hv'
  rw [ha _ hv', add_sub_cancel_left] at h
  change w.val.symm (a.val (w.val v)) = _
  rw [ha _ hv']
  change w.val.symm (w.val v + l) - w.val.symm (w.val v) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact (sub_eq_iff_eq_add'.mp h)

end Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

namespace Chart.Realizes

theorem param_translation_powers (ht : C.Realizes t) (hc : t.Regular c₀)
    (hLift : ∀ w : t.iwahoriWeyl v₀, ∃ y, C.Lifts t w y)
    (ha : t.IsTranslation a l) (m n : ℕ) :
    t.param c₀ (a ^ (m + n) : t.iwahoriWeyl v₀) =
      t.param c₀ (a ^ m : t.iwahoriWeyl v₀) * t.param c₀ (a ^ n : t.iwahoriWeyl v₀) := by
  have hfin (v z) (hv : t.Position v) (hz : t.Position z) : (t.crossingWalls v z).Finite :=
    ht.finite_separating_walls hv hz
  have hwall (w : t.iwahoriWeyl v₀) H (hH : t.IsWall H) : t.IsWall (w.val '' H) := by
    obtain ⟨y, hy⟩ := hLift w
    exact hy.isWall_image ht ht.coordinates hH
  have hmin (j : R) (hj : j.val ∈ t.minimalRoots) (v z) (hv : t.Position v)
      (hz : t.Position z) : v (D.datum.root j) = z (D.datum.root j) := by
    obtain ⟨d, hd, he⟩ := ht.exists_direction_sub hv hz
    exact sub_eq_zero.mp ((he j).symm.trans (hj.2 d hd))
  have hpar (w : t.iwahoriWeyl v₀) H (hH : t.IsWall H) : t.wallParam (w.val '' H) = t.wallParam H := by
    obtain ⟨y, hy⟩ := hLift w
    have hW := hH
    obtain ⟨j, c, rfl, ⟨v, hv, -⟩, -⟩ := hW
    obtain ⟨σ, hσ⟩ := hy.sends ht ht.coordinates hv.1
    exact Transport.wallParam_image hmin hH (hwall w _ hH) hv σ hσ
  rw [pow_add]
  exact Transport.param_mul_of_length_add hfin hwall hc hpar _ _
    (Transport.length_mul_of_disjoint hfin hwall hc _ _
      (Transport.disjoint_translation_powers ha hc.1 m n))

end Chart.Realizes

namespace Chart

variable [TopologicalSpace (rationalPoints C.G)] [IsTopologicalGroup (rationalPoints C.G)]

/-- The index formula at the base alcove implies factorization for every
translation of that alcove, without a dominance hypothesis. -/
theorem factor_translation (ht : C.Realizes t) (hc : t.Regular c₀)
    (hLift : ∀ w : t.iwahoriWeyl v₀, ∃ y, C.Lifts t w y)
    (ho : IsOpen (C.alcoveFixer t c₀ : Set (rationalPoints C.G)))
    (hk : IsCompact (C.alcoveFixer t c₀ : Set (rationalPoints C.G)))
    (hind : ∀ (w : t.iwahoriWeyl v₀) y, C.Lifts t w y →
      (((C.alcoveFixer t c₀).map (MulAut.conj y).toMonoidHom).relIndex
        (C.alcoveFixer t c₀) : ℝ) = t.param c₀ w)
    (ha : t.IsTranslation a l) {x g : rationalPoints C.G} (hx : C.Lifts t a x)
    (hg : g ∈ C.alcoveFixer t c₀) :
    ∃ b d : rationalPoints C.G, (∀ n : ℕ, x ^ n * b * (x ^ n)⁻¹ ∈ C.alcoveFixer t c₀) ∧
      (∀ n : ℕ, (x ^ n)⁻¹ * d * x ^ n ∈ C.alcoveFixer t c₀) ∧ g = b * d := by
  have hl (m : ℕ) : C.Lifts t (a ^ m : t.iwahoriWeyl v₀) (x ^ m) := by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact fun v _ => carries_self_iff.mpr (C.fixer v).one_mem
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact ih.mul hx
  refine HeckeRays.factor_conj _ ho hk x ?_ hg
  intro m n
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, hind _ _ (hl (m + n)), hind _ _ (hl n), hind _ _ (hl m), mul_comm]
  exact ht.param_translation_powers hc hLift ha m n

/-- The translated alcove needs no separate index formula. We conjugate the
translation and the element of the fixer back to the base alcove. -/
theorem factor_translation_at (ht : C.Realizes t) (hc : t.Regular c₀)
    (hLift : ∀ w : t.iwahoriWeyl v₀, ∃ y, C.Lifts t w y)
    (ho : IsOpen (C.alcoveFixer t c₀ : Set (rationalPoints C.G)))
    (hk : IsCompact (C.alcoveFixer t c₀ : Set (rationalPoints C.G)))
    (hind : ∀ (w : t.iwahoriWeyl v₀) y, C.Lifts t w y →
      (((C.alcoveFixer t c₀).map (MulAut.conj y).toMonoidHom).relIndex
        (C.alcoveFixer t c₀) : ℝ) = t.param c₀ w)
    {w : t.iwahoriWeyl v₀} {y : rationalPoints C.G} (hy : C.Lifts t w y)
    (hp : t.Position p) (hwp : t.SameAlcove (w.val c₀) p)
    (ha : t.IsTranslation a l) {x g : rationalPoints C.G} (hx : C.Lifts t a x)
    (hg : g ∈ C.alcoveFixer t p) :
    ∃ b d : rationalPoints C.G, (∀ n : ℕ, x ^ n * b * (x ^ n)⁻¹ ∈ C.alcoveFixer t p) ∧
      (∀ n : ℕ, (x ^ n)⁻¹ * d * x ^ n ∈ C.alcoveFixer t p) ∧ g = b * d := by
  have h := hy.conj_mem_alcoveFixer_iff ht ht.coordinates hc.1 hp hwp
  have hg' : y⁻¹ * g * y ∈ C.alcoveFixer t c₀ := (h _).mp (by simpa [mul_assoc] using hg)
  obtain ⟨l', ha'⟩ := Transport.conj_translation ha w
  obtain ⟨b, d, hb, hd, he⟩ := factor_translation ht hc hLift ho hk hind ha'
    ((hy.inverse.mul hx).mul hy) hg'
  let f := MulAut.conj y
  have hf (z) (hz : z ∈ C.alcoveFixer t c₀) : f z ∈ C.alcoveFixer t p := (h z).mpr hz
  have hfx : f (y⁻¹ * x * y) = x := by simp [f, MulAut.conj_apply, mul_assoc]
  refine ⟨f b, f d, fun n => ?_, fun n => ?_, ?_⟩
  · have hn := hf _ (hb n)
    rw [map_mul, map_mul, map_pow, map_inv, map_pow, hfx] at hn
    exact hn
  · have hn := hf _ (hd n)
    rw [map_mul, map_mul, map_inv, map_pow, hfx] at hn
    exact hn
  · rw [← map_mul, ← he]
    simp [f, MulAut.conj_apply, mul_assoc]

end Chart
end Langlands.Endoscopy.Weighted.Facet
