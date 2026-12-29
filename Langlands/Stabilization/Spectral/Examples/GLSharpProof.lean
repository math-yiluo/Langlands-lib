import Langlands.Stabilization.Spectral.Examples.GLSharp
import Langlands.Stabilization.Spectral.SharpPointsProof

/-! # Descent of the scalar square root and the quadratic character -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Matrix Classical

namespace Langlands.Stabilization.Spectral.Examples

open GroupScheme TwistedElliptic Sharp Shimura.KottwitzDual

namespace GLChart

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {θ : G ≅ G} {n : ℕ} (C : GLChart θ n)

local notation "K" => AlgebraicClosure k
local notation "ι" => algebraMap k (AlgebraicClosure k)

private theorem matrix_scalar (r : Kˣ) :
    C.matrix (C.scalar r) = Matrix.GeneralLinearGroup.scalar (Fin n) r :=
  C.matrix.apply_symm_apply _

private theorem scalar_inj (hn : 0 < n) : Function.Injective C.scalar := by
  intro r s he
  have h := congrArg C.matrix he
  rw [C.matrix_scalar, C.matrix_scalar] at h
  have h' := congrArg (fun g : GL (Fin n) K => g.val ⟨0, hn⟩ ⟨0, hn⟩) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h'
  exact Units.ext h'

private theorem central (r : Kˣ) : C.scalar r ∈ Subgroup.center (Geom G) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply C.matrix.injective
  rw [map_mul, map_mul, C.matrix_scalar]
  exact Subgroup.mem_center_iff.mp (by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨r, rfl⟩) _

private theorem twist_scalar (r : Kˣ) :
    G.affinePointsTarget θ.hom _ (C.scalar r) = C.scalar r⁻¹ := by
  apply C.matrix.injective
  rw [C.pinned, C.matrix_scalar, C.matrix_scalar, twist_apply]
  have h : transposeInv n K (Matrix.GeneralLinearGroup.scalar (Fin n) r) =
      Matrix.GeneralLinearGroup.scalar (Fin n) r⁻¹ := by
    ext : 1
    rw [transposeInv_val, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.scalar_apply]
  rw [h, ← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

private theorem fixed (hn : 0 < n) (x : Geom G) :
    x ∈ fixedCenter θ ↔ x = 1 ∨ x = C.scalar (-1) := by
  constructor
  · intro hx
    have hm : C.matrix x ∈ Subgroup.center (GL (Fin n) K) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨g, rfl⟩ := C.matrix.surjective y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx.1 g]
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hm
    obtain ⟨r, hr⟩ := hm
    have he : x = C.scalar r := C.matrix.injective (hr.symm.trans (C.matrix_scalar r).symm)
    subst x
    have hi := C.scalar_inj hn ((C.twist_scalar r).symm.trans hx.2)
    have h2 : (r : K) * r = 1 := congrArg Units.val (inv_eq_iff_mul_eq_one.mp hi)
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · rw [show r = 1 from Units.ext h, map_one]
      exact Or.inl rfl
    · exact Or.inr (congrArg C.scalar (Units.ext h))
  · rintro (rfl | rfl)
    · exact (fixedCenter θ).one_mem
    · exact ⟨C.central _, by rw [C.twist_scalar]; simp⟩

private theorem signs (hn : 0 < n) {x y : Geom G} (h : quotient θ x = quotient θ y) :
    ∃ e : Kˣ, (e : K) ^ 2 = 1 ∧ x = C.scalar e * y := by
  have hxy : x * y⁻¹ ∈ fixedCenter θ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change quotient θ (x * y⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (C.fixed hn _).mp hxy with he | he
  · exact ⟨1, by simp, by rw [map_one, one_mul, mul_inv_eq_one.mp he]⟩
  · exact ⟨-1, by simp, by rw [← he, inv_mul_cancel_right]⟩

private theorem same_square {r s : Kˣ} (h : (r : K) ^ 2 = (s : K) ^ 2) :
    quotient θ (C.scalar r) = quotient θ (C.scalar s) := by
  have he : (r * s⁻¹)⁻¹ = r * s⁻¹ := by
    apply inv_eq_iff_mul_eq_one.mpr
    apply Units.ext
    change ((r : K) * ↑s⁻¹) * ((r : K) * ↑s⁻¹) = 1
    rw [← pow_two, mul_pow, h, Units.val_inv_eq_inv_val, inv_pow, mul_inv_cancel₀ (by simp)]
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨C.central _, by rw [C.twist_scalar, he]⟩

private theorem conjugate_scalar (σ : Gal k) (r : Kˣ) :
    σ • C.scalar r = C.scalar (Units.map σ.toMonoidHom r) := by
  apply C.matrix.injective
  ext i j
  rw [C.galois, C.matrix_scalar, C.matrix_scalar]
  by_cases h : i = j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h]

private theorem root_of_square {r : Kˣ} {z : kˣ} (h : (r : K) ^ 2 = ι (z : k)) :
    ∃ a : Points θ, C.Root z a ∧ quotient θ (C.scalar r) = a.val := by
  have hl : C.scalar r ∈ lifts θ := by
    intro σ
    rw [C.conjugate_scalar]
    apply C.same_square
    change (σ (r : K)) ^ 2 = _
    rw [← map_pow, h, σ.commutes]
  exact ⟨⟨_, C.scalar r, hl, rfl⟩, ⟨r, h, rfl⟩, rfl⟩

theorem root_unique (z : kˣ) : ∃! a, C.Root z a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (ι (z : k)) two_pos
  have hne : x ≠ 0 := by
    intro h
    simp [h] at hx
    exact z.ne_zero ((algebraMap k K).injective (hx.symm.trans (map_zero _).symm))
  obtain ⟨a, ha, he⟩ := C.root_of_square (r := Units.mk0 x hne) (z := z) hx
  refine ⟨a, ha, ?_⟩
  rintro b ⟨s, hs, hb⟩
  exact Subtype.ext (hb.symm.trans ((C.same_square (s := Units.mk0 x hne)
    (hs.trans hx.symm)).trans he))

variable [CharZero k] [IsAffine G.X.left]

private theorem descends (x : Geom G) (h : ∀ σ : Gal k, σ • x = x) :
    ∃ p : rationalPoints G, geometricPoint p = x := by
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic k K G x).mpr h
  obtain ⟨p, rfl⟩ := (GaloisPointComparison.rationalCoeffEquiv k G).surjective z
  exact ⟨p, hz⟩

theorem scalar_exists (z : kˣ) : ∃ b, C.IsScalar z b := by
  apply descends
  intro σ
  rw [C.conjugate_scalar]
  exact congrArg C.scalar (Units.ext (σ.commutes (z : k)))

omit [IsAffine G.X.left] in
private theorem rational_unit (r : K) (hr : r ≠ 0) (h : ∀ σ : Gal k, σ r = r) :
    ∃ z : kˣ, r = ι (z : k) := by
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr h
  have hne : b ≠ 0 := fun he => hr (by rw [← hb, he, map_zero])
  exact ⟨Units.mk0 b hne, hb.symm⟩

theorem generate (hn : 0 < n) (x : Points θ) :
    ∃ (z : kˣ) (a : Points θ) (p : rationalPoints G), C.Root z a ∧ x = a * rational θ p := by
  obtain ⟨g, hg, he⟩ := x.property
  obtain ⟨i, j, hij⟩ : ∃ i j, (C.matrix g).val i j ≠ 0 := by
    have : NeZero n := ⟨hn.ne'⟩
    by_contra! h
    exact (C.matrix g).ne_zero (Matrix.ext h)
  let r := Units.mk0 _ hij
  have hs (σ : Gal k) : ∃ e : Kˣ, (e : K) ^ 2 = 1 ∧
      σ • g = C.scalar e * g ∧ Units.map σ.toMonoidHom r = e * r := by
    obtain ⟨e, h2, he'⟩ := C.signs hn (hg σ)
    refine ⟨e, h2, he', Units.ext ?_⟩
    change σ ((C.matrix g).val i j) = (e : K) * (C.matrix g).val i j
    rw [← C.galois, he', map_mul, C.matrix_scalar, Units.val_mul,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]
  obtain ⟨z, hz⟩ := rational_unit ((r : K) ^ 2) (by simp) (by
    intro σ
    obtain ⟨e, h2, _, hr⟩ := hs σ
    rw [map_pow, show σ (r : K) = (e : K) * ↑r from congrArg Units.val hr,
      mul_pow, h2, one_mul])
  obtain ⟨a, ha, he'⟩ := C.root_of_square hz
  obtain ⟨p, hp⟩ := descends ((C.scalar r)⁻¹ * g) (by
    intro σ
    obtain ⟨e, _, hσ, hr⟩ := hs σ
    rw [smul_mul', smul_inv', C.conjugate_scalar, hr, map_mul, hσ, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left])
  refine ⟨z, a, p, ha, Subtype.ext ?_⟩
  change x.val = a.val * quotient θ (geometricPoint p)
  rw [← he, ← he', hp, ← map_mul, mul_inv_cancel_left]

theorem root_action {z : kˣ} {b : rationalPoints G} {a : Points θ}
    (hb : C.IsScalar z b) (ha : C.Root z a) (p : rationalPoints G) :
    Conjugates θ a p (b⁻¹ * p) := by
  obtain ⟨r, hr, he⟩ := ha
  obtain ⟨q, hq, _⟩ := (sharpPoints θ).1 a p
  have hp : endpoint θ p (C.scalar r) = geometricPoint (b⁻¹ * p) := by
    have h2 : C.scalar r * C.scalar r = geometricPoint b := by
      rw [← map_mul, hb]
      exact congrArg C.scalar (Units.ext (by rw [pow_two] at hr; exact hr))
    have hcomm := Subgroup.mem_center_iff.mp (C.central r⁻¹) (geometricPoint p)
    rw [endpoint, C.twist_scalar, mul_assoc, hcomm, map_inv, ← mul_assoc]
    simp only [TwistedElliptic.geometricPoint, map_mul, map_inv] at h2 ⊢
    rw [← h2, mul_inv_rev]
  exact fun x hx => (hq x hx).trans ((hq _ he).symm.trans hp)

omit [CharZero k] [IsAffine G.X.left] in
private theorem root_one : C.Root 1 1 :=
  ⟨1, by simp, by rw [map_one, map_one]; rfl⟩

omit [CharZero k] [IsAffine G.X.left] in
private theorem root_mul {z w : kˣ} {a b : Points θ} (ha : C.Root z a) (hb : C.Root w b) :
    C.Root (z * w) (a * b) := by
  obtain ⟨r, hr, he⟩ := ha
  obtain ⟨s, hs, hf⟩ := hb
  exact ⟨r * s, by rw [Units.val_mul, mul_pow, hr, hs, Units.val_mul, map_mul],
    by rw [map_mul, map_mul, he, hf]; rfl⟩

omit [CharZero k] [IsAffine G.X.left] in
private theorem root_commute {z : kˣ} {a : Points θ} (ha : C.Root z a) (x : Points θ) :
    x * a = a * x := by
  obtain ⟨r, _, he⟩ := ha
  obtain ⟨g, _, hg⟩ := x.property
  apply Subtype.ext
  change x.val * a.val = a.val * x.val
  rw [← hg, ← he, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (C.central r) g]

omit [IsAffine G.X.left] in
private theorem root_rational (hn : 0 < n) {z : kˣ} {a : Points θ} (ha : C.Root z a)
    (p : rationalPoints G) (hp : a = rational θ p) : ∃ b : kˣ, z = b ^ 2 := by
  obtain ⟨r, hr, he⟩ := ha
  subst a
  obtain ⟨e, h2, he'⟩ := C.signs hn (y := geometricPoint p) he
  have hg (σ : Gal k) : σ • C.scalar r = C.scalar r := by
    rw [he', smul_mul', C.conjugate_scalar,
      show σ • geometricPoint p = geometricPoint p from
        GaloisPoint.conjugate_extend _ _ _ σ _]
    have hσ : Units.map σ.toMonoidHom e = e := by
      apply Units.ext
      change σ (e : K) = (e : K)
      rw [pow_two] at h2
      rcases mul_self_eq_one_iff.mp h2 with h | h <;> simp [h]
    rw [hσ]
  obtain ⟨b, hb⟩ := rational_unit (r : K) r.ne_zero (by
    intro σ
    have h := hg σ
    rw [C.conjugate_scalar] at h
    exact congrArg Units.val (C.scalar_inj hn h))
  refine ⟨b, Units.ext ((algebraMap k K).injective ?_)⟩
  rw [Units.val_pow_eq_pow_val, map_pow, ← hb, hr]

private theorem character_exists (hn : 0 < n) (central : kˣ →* ℂˣ)
    (h2 : ∀ z, central z ^ 2 = 1) :
    ∃ ξ : Points θ →* ℂˣ, ξ.comp (rational θ) = 1 ∧ C.Corresponds ξ central := by
  choose z a p ha hx using C.generate hn
  have well (x : Points θ) (w : kˣ) (b : Points θ) (q : rationalPoints G)
      (hb : C.Root w b) (he : x = b * rational θ q) : central (z x) = central w := by
    have h : a x * b = rational θ (q * (p x)⁻¹) * (b * b) := by
      have e : a x = b * rational θ (q * (p x)⁻¹) := by
        rw [map_mul, map_inv, ← mul_assoc, ← he, eq_mul_inv_iff_mul_eq]
        exact (hx x).symm
      rw [e, ← C.root_commute hb, mul_assoc]
    obtain ⟨s, hs⟩ := C.scalar_exists w
    have hbb : b * b = rational θ s := by
      obtain ⟨r, hr, he'⟩ := hb
      apply Subtype.ext
      change b.val * b.val = quotient θ (geometricPoint s)
      rw [← he', ← map_mul, ← map_mul, hs]
      exact congrArg (fun u => quotient θ (C.scalar u)) (Units.ext (by rw [pow_two] at hr; exact hr))
    rw [hbb, ← map_mul] at h
    obtain ⟨v, hv⟩ := C.root_rational hn (C.root_mul (ha x) hb) _ h
    suffices central (z x) * central w = central w * central w from mul_right_cancel this
    rw [← map_mul, hv, map_pow, h2, ← pow_two, h2]
  let ξ : Points θ →* ℂˣ :=
    { toFun := fun x => central (z x)
      map_one' := (well 1 1 1 1 C.root_one (by simp)).trans (map_one _)
      map_mul' := by
        intro x y
        rw [← map_mul]
        refine well _ _ _ (p x * p y) (C.root_mul (ha x) (ha y)) ?_
        conv_lhs => rw [hx x, hx y]
        rw [map_mul, mul_assoc, ← mul_assoc (rational θ (p x)),
          C.root_commute (ha y), mul_assoc, mul_assoc] }
  refine ⟨ξ, MonoidHom.ext fun p => ?_, fun w b hb => ?_⟩
  · exact (well _ 1 1 p C.root_one (one_mul _).symm).trans (map_one _)
  · exact well b w b 1 hb (by simp)

end GLChart

theorem glSharp : GLSharpStatement := by
  intro k _ _ G _ θ n hn C
  refine ⟨C.fixed hn, C.scalar_exists, C.root_unique, C.generate hn,
    fun _ _ _ => C.root_action, ?_, C.character_exists hn⟩
  intro ξ χ central hξ hχ hx hy
  apply MonoidHom.ext
  intro x
  obtain ⟨z, a, p, ha, rfl⟩ := C.generate hn x
  rw [map_mul, map_mul, hx z a ha, hy z a ha,
    show ξ (rational θ p) = 1 from DFunLike.congr_fun hξ p,
    show χ (rational θ p) = 1 from DFunLike.congr_fun hχ p]

end Langlands.Stabilization.Spectral.Examples
