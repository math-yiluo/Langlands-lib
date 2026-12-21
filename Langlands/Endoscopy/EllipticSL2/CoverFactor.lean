import Langlands.Endoscopy.EllipticSL2.Genuine
import Langlands.Endoscopy.EllipticSL2.Classical

/-! # The pinned factor on the root cover in elliptic SL₂ coordinates -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]

omit [Fact (¬ IsSquare d)] in
theorem rootRepresentative {p : rootCover d} {x : (Extension d)ˣ}
    (hx : QuotientGroup.mk x = p.val.2) :
    ∃ u : Fˣ, x = (rootProjection d p).val * scalarUnits d u ∧
      rootSection d (rootProjection d p) * rootKernel d u = p := by
  have he : hilbertMap d x = rootProjection d p ^ 2 := by
    change orbitProjection d (QuotientGroup.mk x) = _
    rw [hx]; exact p.property
  obtain ⟨u, hu⟩ := (hilbertMap_eq_one_iff (d := d) (x / (rootProjection d p).val)).mp (by
    rw [map_div, hilbertMap_torus, he, div_self'])
  have e : (rootProjection d p).val * scalarUnits d u = x := by rw [hu, mul_div_cancel]
  refine ⟨u, e.symm, Subtype.ext (Prod.ext (mul_one p.val.1) ?_)⟩
  change QuotientGroup.mk ((rootProjection d p).val * scalarUnits d u) = p.val.2
  rw [e, hx]

omit [CharZero F] [Fact (¬ IsSquare d)] in
theorem im_mul_scalar (z : Torus d) (u : Fˣ) :
    (z.val * scalarUnits d u).val.im = z.val.val.im * (u : F) := by
  simp [scalarUnits_val]

omit [Fact (¬ IsSquare d)] in
theorem rootRepresentative_regular {p : rootCover d} {x : (Extension d)ˣ}
    (hx : QuotientGroup.mk x = p.val.2) (hz : (rootProjection d p).val.val.im ≠ 0) :
    x.val.im ≠ 0 := by
  obtain ⟨u, rfl, _⟩ := rootRepresentative hx
  rw [im_mul_scalar]
  exact mul_ne_zero hz u.ne_zero

omit [CharZero F] in
theorem coverDatum (x : Extension d) :
    2 * ω * algebraMap F (Extension d) x.im = x - star x := by
  have hw : star (ω : Extension d) = -ω := by ext <;> simp
  rw [QuadraticAlgebra.sub_star, hw, sub_neg_eq_add, ← two_mul, Algebra.smul_def, mul_comm]

/-- For the a-datum of a lift, the ΔII argument is the inverse conjugate. -/
theorem rootRatio_of_representative {p : rootCover d} {x : (Extension d)ˣ}
    (hx : QuotientGroup.mk x = p.val.2) (hz : (rootProjection d p).val.val.im ≠ 0) :
    rootRatio (Units.mk0 _ (rootRepresentative_regular hx hz)) (rootProjection d p) =
      ((star x)⁻¹).val := by
  have he : hilbertMap d x = rootProjection d p ^ 2 := by
    change orbitProjection d (QuotientGroup.mk x) = _
    rw [hx]; exact p.property
  have h : x.val / (star x).val = (rootProjection d p).val.val ^ 2 := by
    have h' := congrArg (fun z : Torus d => z.val.val) he
    change (x / star x).val = ((rootProjection d p).val ^ 2).val at h'
    simpa only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] using h'
  have hw : (ω : Extension d) ≠ 0 := eval_omega_ne_zero (AlgHom.id F (Extension d))
  have ha := (map_ne_zero_iff _ (algebraMap F (Extension d)).injective).mpr
    (rootRepresentative_regular hx hz)
  rw [Units.val_inv_eq_inv_val, rootRatio, Units.val_mk0]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hw) ha), coverDatum, ← h]
  have hs : (star x).val ≠ 0 := (star x).ne_zero
  change x.val / (star x).val - 1 = (star x).val⁻¹ * (x.val - (star x).val)
  field_simp

theorem deltaII_of_representative {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    {p : rootCover d} {x : (Extension d)ˣ} (hx : QuotientGroup.mk x = p.val.2)
    (hz : (rootProjection d p).val.val.im ≠ 0) :
    deltaII χ (Units.mk0 _ (rootRepresentative_regular hx hz)) (rootProjection d p) hz =
      rootChi hχ p := by
  have he : Units.mk0 _ (rootRatio_ne_zero (Units.mk0 _ (rootRepresentative_regular hx hz)) hz) =
      (star x)⁻¹ := Units.ext (rootRatio_of_representative hx hz)
  rw [deltaII, he, map_inv, hχ.conjugate, inv_inv]
  simp only [rootChi, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_snd]
  rw [← hx]; rfl

open Classical in
/-- The splitting sign for the a-datum `x - star x`, times the relative matrix sign.
Here `x` represents the second coordinate of the root lift. -/
def pinnedRoot (t : Fˣ) (p : rootCover d) (δ : SL(2, F)) : ℂ :=
  if Matches (rootProjection d p) δ then
    normWeight d (4 * d * (p.val.2.out.val.im * (t : F))) * classSign (rootProjection d p) δ
  else 0

variable (hl : LocalClasses d)

include hl in
theorem pinnedRoot_representative (t : Fˣ) {p : rootCover d} {x : (Extension d)ˣ}
    (hx : QuotientGroup.mk x = p.val.2) {δ : SL(2, F)} (h : Matches (rootProjection d p) δ) :
    pinnedRoot t p δ = normWeight d (4 * d * (x.val.im * (t : F))) *
      classSign (rootProjection d p) δ := by
  rw [pinnedRoot, ite_eq_left h]
  have eq : ∀ y : (Extension d)ˣ, QuotientGroup.mk y = p.val.2 →
      normWeight d (4 * d * (y.val.im * (t : F))) =
        normWeight d (4 * d * ((rootProjection d p).val.val.im * (t : F))) * (liftSign hl p : ℂ) := by
    intro y hy
    obtain ⟨u, rfl, hu⟩ := rootRepresentative hy
    have he := liftSign_section_mul hl (rootProjection d p) u
    rw [hu] at he
    rw [im_mul_scalar, he, ← normWeight_mul hl]
    congr 1; ring
  rw [eq _ (QuotientGroup.out_eq' _), eq _ hx]

theorem pinnedRoot_eq (t : Fˣ) {p : rootCover d} {δ : SL(2, F)}
    (h : Matches (rootProjection d p) δ) :
    pinnedRoot t p δ = normWeight d (-1) * normWeight d (t : F) *
      normWeight d (rootProjection d p).val.val.im * classSign (rootProjection d p) δ *
        (liftSign hl p : ℂ) := by
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  have hx : QuotientGroup.mk (z.val * scalarUnits d u) = (rootSection d z * rootKernel d u).val.2 := rfl
  rw [pinnedRoot_representative hl t hx h, liftSign_section_mul, im_mul_scalar, map_mul,
    rootProjection_section, rootProjection_kernel, mul_one, normWeight_splitting hl,
    normWeight_mul hl, normWeight_mul hl]
  ring

include hl in
theorem pinnedRoot_genuine (t : Fˣ) (δ : SL(2, F)) :
    (fun p : rootCover d => pinnedRoot t p δ) ∈ genuineSpace d := by
  rw [genuineSpace_iff]
  intro p u
  have he : rootProjection d (p * rootKernel d u) = rootProjection d p := by simp
  by_cases h : Matches (rootProjection d p) δ
  · rw [pinnedRoot_eq hl t (show Matches (rootProjection d (p * rootKernel d u)) δ by rwa [he]),
      he, pinnedRoot_eq hl t h, map_mul, Units.val_mul, liftSign_kernel, ← mul_assoc]
  · simp [pinnedRoot, he, h]

theorem pinnedRoot_comparison {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    {θ : Torus d →* ℂˣ} (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (s t : Fˣ) (p : rootCover d) (δ : SL(2, F)) :
    pinnedClassical χ θ s t (rootProjection d p) δ = pinnedRoot t p δ * (liftSign hl p : ℂ) := by
  by_cases h : Matches (rootProjection d p) δ
  · rw [pinnedClassical_eq χ θ hl hχ hθ _ _ h, pinnedRoot_eq hl t h, mul_assoc _ (↑(liftSign hl p) : ℂ),
      ← sq, liftSign_sq, mul_one]
  · simp [pinnedClassical, pinnedRoot, h]

/-- Changing the internal lift has no effect after multiplying by the two lift signs. -/
theorem pinnedRoot_two_lifts (t : Fˣ) {p q : rootCover d}
    (hpq : rootProjection d p = rootProjection d q) (δ : SL(2, F)) :
    pinnedRoot t q δ * ((liftSign hl q : ℂ) * (liftSign hl p : ℂ)) = pinnedRoot t p δ := by
  rw [genuine_eval hl (pinnedRoot_genuine hl t δ) q, genuine_eval hl (pinnedRoot_genuine hl t δ) p,
    hpq, mul_assoc, ← mul_assoc (↑(liftSign hl q) : ℂ), ← sq, liftSign_sq, one_mul]

include hl in
theorem pinnedRoot_change (t u : Fˣ) (p : rootCover d) (δ : SL(2, F)) :
    pinnedRoot (u * t) p δ = normWeight d (u : F) * pinnedRoot t p δ := by
  by_cases h : Matches (rootProjection d p) δ
  · rw [pinnedRoot_eq hl (u * t) h, pinnedRoot_eq hl t h, Units.val_mul, normWeight_mul hl]
    ring
  · simp [pinnedRoot, h]

/-- Whittaker normalization, with the discriminant kept separate. -/
def whittakerRoot (L : ℂ) (t : Fˣ) (p : rootCover d) (δ : SL(2, F)) : ℂ :=
  L⁻¹ * pinnedRoot t p δ

theorem whittakerRoot_mul_rootFactor (v : AbsoluteValue F ℝ) {L : ℂ}
    (hL : L ^ 2 = normWeight d (-1)) (t : Fˣ) (p : rootCover d) (δ : SL(2, F)) :
    whittakerRoot L t p δ * rootFactor v δ =
      normWeight d (t : F) * (genuineEquiv hl (fun z => factor v L z δ)).val p := by
  rw [whittakerRoot, genuineEquiv_apply]
  by_cases h : Matches (rootProjection d p) δ
  · have hL' : L ≠ 0 := by
      intro he
      have hn := normWeight_sq (d := d) (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
      rw [← hL, he] at hn
      norm_num at hn
    have hr : rootFactor v δ = rootFactor v (embed d (rootProjection d p)) := by
      rw [rootFactor, rootFactor, h.2]
    rw [pinnedRoot_eq hl t h, ← hL, factor, ite_eq_left h, baseFactor, hr]
    field_simp
  · simp [pinnedRoot, factor, h]

end Langlands.Endoscopy.EllipticSL2
