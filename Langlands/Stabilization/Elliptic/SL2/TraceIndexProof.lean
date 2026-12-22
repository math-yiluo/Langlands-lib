import Langlands.Stabilization.Elliptic.SL2.TraceIndex
import Langlands.Endoscopy.EllipticSL2.ConjugacyProof

/-! # Proof of the trace index for the regular elliptic torus points of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Endoscopy.EllipticSL2
open scoped MatrixGroups IntermediateField CategoryTheory.MonObj

set_option autoImplicit false

section Algebra

variable {F : Type} [Field F]

/-- A root of `X² - tX + 1` in `F[η]/(η² - d)` has real part `t / 2`, nonzero
imaginary part and norm one when `t² - 4` is not a square. -/
private theorem root_spec {d t : F} (ht : ¬ IsSquare (t ^ 2 - 4)) {w : Extension d}
    (hw : w * w - algebraMap F (Extension d) t * w + 1 = 0) :
    2 * w.re = t ∧ w.im ≠ 0 ∧ QuadraticAlgebra.norm w = 1 := by
  have h1 := congrArg QuadraticAlgebra.re hw
  have h2 := congrArg QuadraticAlgebra.im hw
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_one,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, QuadraticAlgebra.im_zero] at h1 h2
  have him : w.im ≠ 0 := by
    intro h0
    apply ht
    refine ⟨2 * w.re - t, ?_⟩
    rw [h0] at h1
    linear_combination (-4) * h1
  have hre : 2 * w.re = t := by
    have h3 : w.im * (2 * w.re - t) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h him
    · linear_combination h
  refine ⟨hre, him, ?_⟩
  rw [QuadraticAlgebra.norm_def]
  linear_combination (-1) * h1 + w.re * hre

private theorem norm_torus {d : F} (z : Torus d) : QuadraticAlgebra.norm z.val.val = 1 :=
  (norm_eq z.val.val).symm.trans (congrArg Units.val (MonoidHom.mem_ker.mp z.property))

private theorem re_sq_sub {d : F} (z : Torus d) :
    z.val.val.re * z.val.val.re - d * z.val.val.im * z.val.val.im = 1 := by
  have h := norm_torus z
  rw [QuadraticAlgebra.norm_def] at h
  linear_combination h

private theorem trace_embed {d : F} (z : Torus d) :
    (embed d z).val.trace = 2 * z.val.val.re := by
  rw [embed_val, matrix_apply, Matrix.trace_fin_two_of]
  ring

/-- Every norm-one point is a root of `X² - tX + 1` for its trace `t`. -/
private theorem torus_root {d : F} (z : Torus d) :
    z.val.val * z.val.val - algebraMap F (Extension d) (2 * z.val.val.re) * z.val.val + 1 = 0 := by
  have h := re_sq_sub z
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_one,
      QuadraticAlgebra.re_zero]
    linear_combination (-1) * h
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_one,
      QuadraticAlgebra.im_zero]
    ring

private theorem inv_torus {d : F} (z : Torus d) : (z⁻¹).val.val = star z.val.val := by
  change ((z.val)⁻¹ : (Extension d)ˣ).val = _
  apply Units.inv_eq_of_mul_eq_one_right
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_torus, map_one]

/-- The norm-one point with given coordinates. -/
private def mkTorus {d : F} (w : Extension d) (h : QuadraticAlgebra.norm w = 1) : Torus d :=
  ⟨⟨w, star w, by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one],
      by rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]⟩,
    MonoidHom.mem_ker.mpr (Units.ext (by
      change Algebra.norm F w = 1
      rw [norm_eq, h]))⟩

private theorem mkTorus_val {d : F} (w : Extension d) (h : QuadraticAlgebra.norm w = 1) :
    (mkTorus w h).val.val = w := rfl

private theorem trace_nonsquare [CharZero F] {d : F} (hd : ¬ IsSquare d) (z : Torus d)
    (hz : z.val.val.im ≠ 0) : ¬ IsSquare ((embed d z).val.trace ^ 2 - 4) := by
  rw [trace_embed]
  rintro ⟨r, hr⟩
  apply hd
  have h := re_sq_sub z
  have h2 : (2 * z.val.val.im) ≠ 0 := mul_ne_zero two_ne_zero hz
  refine ⟨r / (2 * z.val.val.im), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2 h2)]
  linear_combination hr - 4 * h

/-- The trace of a regular torus point, as a nonsplit trace. -/
private def traceOf [CharZero F] {d : F} (hd : ¬ IsSquare d) (z : RegularPoints d) : EllipticTrace F :=
  ⟨(embed d z.val).val.trace, trace_nonsquare hd z.val z.property⟩

/-- The inverse of a regular torus point. -/
private def invPoint {d : F} (z : RegularPoints d) : RegularPoints d :=
  ⟨z.val⁻¹, by
    rw [inv_torus, QuadraticAlgebra.im_star]
    exact neg_ne_zero.mpr z.property⟩

private theorem invPoint_val {d : F} (z : RegularPoints d) :
    (invPoint z).val.val.val = star z.val.val.val :=
  inv_torus z.val

private theorem regular_ext {d : F} {z z' : RegularPoints d}
    (h1 : z.val.val.val.re = z'.val.val.val.re) (h2 : z.val.val.val.im = z'.val.val.val.im) :
    z = z' :=
  Subtype.ext (Subtype.ext (Units.ext (QuadraticAlgebra.ext h1 h2)))

/-- The point `t / 2 + η / 2` of the torus of `t² - 4`, of trace `t`. -/
private def basePoint [CharZero F] (t : EllipticTrace F) : Torus (t.val ^ 2 - 4) :=
  mkTorus ⟨t.val / 2, 1 / 2⟩ (by rw [QuadraticAlgebra.norm_def]; ring)

private theorem basePoint_im [CharZero F] (t : EllipticTrace F) : (basePoint t).val.val.im ≠ 0 := by
  change (1 / 2 : F) ≠ 0
  norm_num

private theorem trace_basePoint [CharZero F] (t : EllipticTrace F) :
    (embed _ (basePoint t)).val.trace = t.val := by
  rw [trace_embed]
  change 2 * (t.val / 2) = t.val
  ring

end Algebra

section Fields

variable {F : Type} [Field F]

private theorem roots_eq {K : Type} [Field K] [Algebra F K] {t : F} {ζ ζ' : K}
    (h : ζ * ζ - algebraMap F K t * ζ + 1 = 0) (h' : ζ' * ζ' - algebraMap F K t * ζ' + 1 = 0) :
    ζ' = ζ ∨ ζ' = algebraMap F K t - ζ := by
  have h3 : (ζ' - ζ) * (ζ' - (algebraMap F K t - ζ)) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact Or.inl (sub_eq_zero.mp h4)
  · exact Or.inr (sub_eq_zero.mp h4)

private theorem root_not_mem_bot {K : Type} [Field K] [Algebra F K] {t : F}
    (ht : ¬ IsSquare (t ^ 2 - 4)) {ζ : K} (hζ : ζ * ζ - algebraMap F K t * ζ + 1 = 0) :
    ζ ∉ (⊥ : IntermediateField F K) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨c, rfl⟩
  apply ht
  refine ⟨2 * c - t, ?_⟩
  have h0 : algebraMap F K (c * c - t * c + 1) = algebraMap F K 0 := by
    rw [map_add, map_sub, map_mul, map_mul, map_one, map_zero]
    exact hζ
  have h := (algebraMap F K).injective h0
  linear_combination (-4) * h

/-- A degree-two intermediate field is generated by any of its elements outside the base. -/
private theorem adjoin_eq {K : Type} [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (E : IntermediateField F K) (hE : Module.finrank F E = 2) {x : K} (hx : x ∈ E)
    (hb : x ∉ (⊥ : IntermediateField F K)) : F⟮x⟯ = E := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hint : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h1 : Module.finrank F F⟮x⟯ ≠ 1 := by
    rw [Ne, IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff]
    exact hb
  have h0 : 0 < Module.finrank F F⟮x⟯ := by
    rw [IntermediateField.adjoin.finrank hint]
    exact minpoly.natDegree_pos hint
  refine IntermediateField.eq_of_le_of_finrank_le
    (IntermediateField.adjoin_simple_le_iff.mpr hx) ?_
  omega

private theorem quadratic_eq {E E' : Quadratics F} {x : AlgebraicClosure F} (hx : x ∈ E.val)
    (hx' : x ∈ E'.val) (hb : x ∉ (⊥ : IntermediateField F (AlgebraicClosure F))) : E = E' :=
  Subtype.ext ((adjoin_eq E.val E.property hx hb).symm.trans (adjoin_eq E'.val E'.property hx' hb))

/-- Two quadratic subfields with isomorphic underlying extensions coincide, since a
quadratic extension is normal. -/
private theorem eq_of_algEquiv {E₁ E₂ : Quadratics F} (g : E₁.val ≃ₐ[F] E₂.val) : E₁ = E₂ := by
  have : Algebra.IsQuadraticExtension F E₁.val := ⟨E₁.property⟩
  have : FiniteDimensional F E₂.val := Module.finite_of_finrank_pos (by rw [E₂.property]; norm_num)
  let h : E₁.val →ₐ[F] AlgebraicClosure F := E₂.val.val.comp g.toAlgHom
  have hr : h.fieldRange = E₁.val := AlgHom.fieldRange_of_normal h
  have hle : E₁.val ≤ E₂.val := by
    rw [← hr]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (g y).property
  exact Subtype.ext (IntermediateField.eq_of_le_of_finrank_le hle (by rw [E₁.property, E₂.property]))

private theorem exists_unique_quadratic (L : Type) [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] : ∃! E : Quadratics F, Nonempty (L ≃ₐ[F] E.val) := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F L]; norm_num)
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  let f : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let e : L ≃ₐ[F] f.fieldRange := AlgEquiv.ofInjectiveField f
  have hf : Module.finrank F f.fieldRange = 2 := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact Algebra.IsQuadraticExtension.finrank_eq_two F L
  refine ⟨⟨f.fieldRange, hf⟩, ⟨e⟩, ?_⟩
  rintro E' ⟨e'⟩
  exact eq_of_algEquiv (e'.symm.trans e)

private theorem exists_presentation [CharZero F] (E : Quadratics F) : Nonempty (Presentation E) := by
  have : Algebra.IsQuadraticExtension F E.val := ⟨E.property⟩
  obtain ⟨a, b, ⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := F) (A := E.val)
  obtain ⟨d, hd⟩ : ∃ d : F, d = a + b ^ 2 / 4 := ⟨_, rfl⟩
  let c : Extension d ≃ₐ[F] QuadraticAlgebra F a b :=
    QuadraticAlgebra.changeGeneratorEquiv a b 1 (-(b / 2))
      (by rw [hd]; simp only [Units.val_one]; ring) (by simp only [Units.val_one]; ring)
  let f : Extension d ≃ₐ[F] E.val := c.trans e.symm
  refine ⟨⟨d, ?_, f⟩⟩
  rintro ⟨r, hr⟩
  have hx : (QuadraticAlgebra.omega - algebraMap F (Extension d) r) *
      (QuadraticAlgebra.omega + algebraMap F (Extension d) r) = 0 := by
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_zero]
      rw [hr]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_zero]
      ring
  have h0 : f (QuadraticAlgebra.omega - algebraMap F (Extension d) r) *
      f (QuadraticAlgebra.omega + algebraMap F (Extension d) r) = 0 := by
    rw [← map_mul, hx, map_zero]
  rcases mul_eq_zero.mp h0 with h | h
  · have h' := congrArg QuadraticAlgebra.im (f.injective (h.trans (map_zero f).symm))
    simp at h'
  · have h' := congrArg QuadraticAlgebra.im (f.injective (h.trans (map_zero f).symm))
    simp at h'

end Fields

section Index

variable {F : Type} [Field F] [NumberField F]

private theorem isConj_symm {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (x y : H) :
    IsConj (e.symm x) (e.symm y) ↔ IsConj x y :=
  ⟨fun h => by simpa using e.toMonoidHom.map_isConj h,
    fun h => e.symm.toMonoidHom.map_isConj h⟩

private theorem geometric_iff (t : EllipticTrace F) (δ : SL(2, F)) :
    IsConj (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F))
        (embed _ (basePoint t)))
      (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) δ) ↔
      δ.val.trace = t.val := by
  have : Fact (¬ IsSquare (t.val ^ 2 - 4)) := ⟨t.property⟩
  have h := (conjugacy F (t.val ^ 2 - 4) (basePoint t) (basePoint_im t)).1
    (AlgebraicClosure F) δ
  dsimp only at h
  rw [h, trace_basePoint]

/-- The geometric class of the matrices of a nonsplit trace. -/
private def classOf (t : EllipticTrace F) : GeometricClass F (group F) :=
  geometric (basePoint t)

private theorem rational_iff (t : EllipticTrace F) (δ : SL(2, F)) :
    ConjClasses.mk ((coordinates F (AlgebraicClosure F)).symm
      (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) δ)) = classOf t ↔
        δ.val.trace = t.val := by
  unfold classOf geometric
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_symm, isConj_comm, geometric_iff]

private theorem classOf_injective : Function.Injective (classOf (F := F)) := by
  intro t t' h
  have h1 := (rational_iff t' (embed _ (basePoint t))).mp h
  rw [trace_basePoint] at h1
  exact Subtype.ext h1

private theorem fibre_spec (p : ∀ E : Quadratics F, Presentation E) (E : Quadratics F)
    (z : RegularPoints (p E).d) :
    ∃ w : RegularPoints (p E).d, w.val = z.val⁻¹ ∧ w ≠ z ∧
      ∀ v : TorusPoints p, (embed (p v.1).d v.2.val).val.trace =
        (embed (p E).d z.val).val.trace ↔ v = ⟨E, z⟩ ∨ v = ⟨E, w⟩ := by
  refine ⟨invPoint z, rfl, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun w : RegularPoints (p E).d => w.val.val.val.im) h
    simp only [invPoint_val, QuadraticAlgebra.im_star] at h1
    apply z.property
    have h2 : 2 * z.val.val.val.im = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro ⟨E', z'⟩
    constructor
    · intro h
      dsimp only at h
      rw [trace_embed, trace_embed] at h
      -- Both points give roots of `X² - tX + 1` in the algebraic closure.
      let emb : ∀ E : Quadratics F, Extension (p E).d →ₐ[F] AlgebraicClosure F :=
        fun E => E.val.val.comp (p E).equiv.toAlgHom
      have hroot : ∀ (E : Quadratics F) (w : Torus (p E).d),
          emb E w.val.val * emb E w.val.val -
            algebraMap F (AlgebraicClosure F) (2 * w.val.val.re) * emb E w.val.val + 1 = 0 := by
        intro E w
        have := congrArg (emb E) (torus_root w)
        rwa [map_add, map_sub, map_mul, map_mul, AlgHom.commutes, map_one, map_zero] at this
      have ht : ¬ IsSquare ((2 * z.val.val.val.re) ^ 2 - 4) := by
        have := trace_nonsquare (p E).nonsquare z.val z.property
        rwa [trace_embed] at this
      have hζ := hroot E z.val
      have hζ' := hroot E' z'.val
      rw [h] at hζ'
      have hmem : emb E' z'.val.val.val ∈ E.val := by
        rcases roots_eq hζ hζ' with h3 | h3
        · rw [h3]
          exact ((p E).equiv z.val.val.val).property
        · rw [h3]
          exact sub_mem (IntermediateField.algebraMap_mem _ _)
            ((p E).equiv z.val.val.val).property
      have hE : E' = E := quadratic_eq (((p E').equiv z'.val.val.val).property) hmem
        (root_not_mem_bot ht hζ')
      subst hE
      have hre : z'.val.val.val.re = z.val.val.val.re :=
        mul_left_cancel₀ two_ne_zero h
      have hd : (p E').d ≠ 0 := by
        intro h0
        exact (p E').nonsquare (h0 ▸ ⟨0, by simp⟩)
      have hn := re_sq_sub z.val
      have hn' := re_sq_sub z'.val
      have h4 : (p E').d * ((z'.val.val.val.im - z.val.val.val.im) *
          (z'.val.val.val.im + z.val.val.val.im)) = 0 := by
        rw [hre] at hn'
        linear_combination hn - hn'
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hd) with h5 | h5
      · left
        exact congrArg (Sigma.mk E') (regular_ext hre (sub_eq_zero.mp h5))
      · right
        refine congrArg (Sigma.mk E') (regular_ext ?_ ?_)
        · rw [invPoint_val, QuadraticAlgebra.re_star, hre]
          ring
        · rw [invPoint_val, QuadraticAlgebra.im_star]
          linear_combination h5
    · rintro (h | h)
      · rw [h]
      · rw [h]
        dsimp only
        rw [trace_embed, trace_embed, invPoint_val, QuadraticAlgebra.re_star]
        ring

private theorem exists_point (p : ∀ E : Quadratics F, Presentation E) (t : EllipticTrace F) :
    ∃ (E : Quadratics F) (z : RegularPoints (p E).d),
      (embed (p E).d z.val).val.trace = t.val := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (t.val ^ 2 - 4)) two_pos
  let ζ : AlgebraicClosure F := (algebraMap F (AlgebraicClosure F) t.val + s) / 2
  have hζ : ζ * ζ - algebraMap F (AlgebraicClosure F) t.val * ζ + 1 = 0 := by
    rw [map_sub, map_pow, map_ofNat] at hs
    simp only [ζ]
    linear_combination (1 / 4 : AlgebraicClosure F) * hs
  have hb := root_not_mem_bot t.property hζ
  have hfin : Module.finrank F F⟮ζ⟯ = 2 := by
    have hint : IsIntegral F ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
    rw [IntermediateField.adjoin.finrank hint]
    let q : Polynomial F := Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C (-t.val) * Polynomial.X + Polynomial.C 1
    have hq : q.degree = 2 := Polynomial.degree_quadratic one_ne_zero
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hq
      exact WithBot.bot_ne_coe hq
    have hqζ : Polynomial.aeval ζ q = 0 := by
      simp only [q, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one, map_neg,
        map_pow]
      linear_combination hζ
    have hle : (minpoly F ζ).natDegree ≤ 2 := Polynomial.natDegree_le_of_degree_le
      ((minpoly.degree_le_of_ne_zero (A := F) (x := ζ) hq0 hqζ).trans hq.le)
    have h1 : (minpoly F ζ).natDegree ≠ 1 := by
      rw [← IntermediateField.adjoin.finrank hint, Ne, IntermediateField.finrank_eq_one_iff,
        IntermediateField.adjoin_simple_eq_bot_iff]
      exact hb
    have h0 := minpoly.natDegree_pos hint
    omega
  let E : Quadratics F := ⟨F⟮ζ⟯, hfin⟩
  let w : Extension (p E).d := (p E).equiv.symm ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
  have hw : w * w - algebraMap F (Extension (p E).d) t.val * w + 1 = 0 := by
    apply (p E).equiv.injective
    apply Subtype.val_injective
    rw [map_add, map_sub, map_mul, map_mul, AlgEquiv.commutes, map_one, map_zero]
    simp only [w, AlgEquiv.apply_symm_apply]
    exact hζ
  obtain ⟨hre, him, hn⟩ := root_spec t.property hw
  refine ⟨E, ⟨mkTorus w hn, him⟩, ?_⟩
  rw [trace_embed, mkTorus_val, hre]

private theorem card_two {α β : Type*} (f : α → β) (t : β) (a b : α) (hab : a ≠ b)
    (ha : f a = t) (h : ∀ v, f v = t ↔ v = a ∨ v = b) : Nat.card {v // f v = t} = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨a, ha⟩, ⟨b, (h b).mpr (Or.inr rfl)⟩, fun e => hab (congrArg Subtype.val e), ?_⟩
  refine Set.eq_univ_of_forall fun u => ?_
  rcases (h u.val).mp u.property with h' | h'
  · exact Or.inl (Subtype.ext h')
  · exact Or.inr (Subtype.ext h')

/-- The trace index for the given presentations. -/
private def traceIndex (p : ∀ E : Quadratics F, Presentation E) : TraceIndex p where
  tr v := traceOf (p v.1).nonsquare v.2
  cl := ⟨classOf, classOf_injective⟩
  tr_spec _ _ := rfl
  cl_spec _ _ := ((rational_iff _ _).mpr rfl).symm
  rational := rational_iff
  fibre E z := by
    obtain ⟨w, h1, h2, h3⟩ := fibre_spec p E z
    exact ⟨w, h1, h2, fun v => Subtype.ext_iff.trans (h3 v)⟩
  card t := by
    obtain ⟨E, z, hz⟩ := exists_point p t
    obtain ⟨w, -, h2, h3⟩ := fibre_spec p E z
    have ht : traceOf (p E).nonsquare z = t := Subtype.ext hz
    refine card_two (fun v : TorusPoints p => traceOf (p v.1).nonsquare v.2) t ⟨E, z⟩ ⟨E, w⟩
      ?_ ht ?_
    · intro e
      exact h2 (eq_of_heq (Sigma.mk.inj e).2).symm
    · intro v
      rw [← ht]
      exact Subtype.ext_iff.trans (h3 v)

private theorem traceIndex_subsingleton (p : ∀ E : Quadratics F, Presentation E) :
    Subsingleton (TraceIndex p) := by
  refine ⟨fun T₁ T₂ => ?_⟩
  have htr : T₁.tr = T₂.tr := by
    funext v
    obtain ⟨E, z⟩ := v
    exact Subtype.ext ((T₁.tr_spec E z).trans (T₂.tr_spec E z).symm)
  have hcl : T₁.cl = T₂.cl := by
    ext t
    let δ := embed _ (basePoint t)
    have hδ : δ.val.trace = t.val := trace_basePoint t
    exact ((T₁.rational t δ).mpr hδ).symm.trans ((T₂.rational t δ).mpr hδ)
  obtain ⟨tr₁, cl₁, _, _, _, _, _⟩ := T₁
  obtain ⟨tr₂, cl₂, _, _, _, _, _⟩ := T₂
  dsimp only at htr hcl
  subst htr hcl
  rfl

end Index

/-- Quadratic subfields index quadratic extensions, presentations exist, and for any
presentations the trace index exists and is unique. -/
theorem traceIndexStatement : TraceIndexStatement := by
  intro F _ _
  refine ⟨fun L _ _ _ => exists_unique_quadratic L, ?_, fun p =>
    ⟨⟨traceIndex p⟩, traceIndex_subsingleton p⟩⟩
  exact ⟨fun E => Classical.choice (exists_presentation E)⟩

end Langlands.Stabilization.Elliptic.SL2
