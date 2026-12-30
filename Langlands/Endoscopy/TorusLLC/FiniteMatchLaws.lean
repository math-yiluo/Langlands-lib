import Langlands.Endoscopy.TorusLLC.FiniteMatch
import Langlands.Endoscopy.TorusLLC.TrivialProjection

/-! # Fibres, products and boundedness in finite splitting coordinates -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois NormalizedTwoCocycle GroupExtensionPushout
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hs : IsSplitTorus (baseChanged F K T).toGrp)
    {W : Type} [Group W] [TopologicalSpace W] (projW : W →ₜ* Gal(AlgebraicClosure F/F))
    {q : W →* Gal(K/F)}
    (hq : ∀ (w : W) (x : K), projW w (algebraMap K (AlgebraicClosure F) x) =
      algebraMap K (AlgebraicClosure F) (q w x))
    [FiniteDimensional F K] (s : Section q) (r : q.ker →* Kˣ)
    (hr : ∀ (w : W) (n : q.ker), r (conjugateKernel q w n) = q w • r n)

local notation "M" => cocharacterLattice (baseChanged F K T)
local notation "D" => latticeRepresentation F K T
local notation "ρ" => torusAction F (AlgebraicClosure F) T
local notation "Ω" => AlgebraicClosure F

variable [IsAffine T.X.left]
    {z z' : ordinaryCocycles (torusAction F (AlgebraicClosure F) T) projW}
    {χ χ' : TorusPoints F T →* ℂˣ}

lemma Matches.eq_iff (hz : Matches F K T hs projW s r z χ)
    (hz' : Matches F K T hs projW s r z' χ') :
    χ = χ' ↔ ∃ a : AnalyticDual ρ, ∀ w, z'.val w = a * z.val w * (projW w • a⁻¹) := by
  obtain ⟨φ, hφ⟩ := exists_point_extension F K T χ
  obtain ⟨b, hb⟩ := (hz φ).mp hφ
  constructor
  · rintro rfl
    obtain ⟨c, hc⟩ := (hz' φ).mp hφ
    refine ⟨c⁻¹ * b, fun w => ?_⟩
    have h := (hc w).symm.trans (hb w)
    rw [mul_inv, inv_inv, smul_mul']
    calc
      _ = c⁻¹ * (c * z'.val w * (projW w • c⁻¹)) * (projW w • c) := by
        rw [smul_inv']
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
      _ = _ := by rw [h]; ac_rfl
  · rintro ⟨a, ha⟩
    have e := (hz' φ).mpr (by
      refine ⟨b * a⁻¹, fun w => ?_⟩
      rw [hb, ha, mul_inv, inv_inv, smul_mul', smul_inv', smul_inv']
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
    exact MonoidHom.ext fun t => (hφ t).trans (e t).symm

lemma Matches.mul_eq (hz : Matches F K T hs projW s r z χ)
    (hz' : Matches F K T hs projW s r z' χ') {ψ : TorusPoints F T →* ℂˣ}
    (hm : Matches F K T hs projW s r (z * z') ψ) : ψ = χ * χ' := by
  obtain ⟨φ, hφ⟩ := exists_point_extension F K T χ
  obtain ⟨φ', hφ'⟩ := exists_point_extension F K T χ'
  obtain ⟨a, ha⟩ := (hz φ).mp hφ
  obtain ⟨b, hb⟩ := (hz' φ').mp hφ'
  have e := (hm (φ * φ')).mpr (by
    refine ⟨a * b, fun w => ?_⟩
    rw [factorDual_char_mul, ha, hb, mul_inv, smul_mul']
    change _ = a * b * (z.val w * z'.val w) * _
    ac_rfl)
  ext t : 1
  rw [e, MonoidHom.mul_apply, MonoidHom.mul_apply, hφ, hφ']

variable [IsGalois F K]

omit [TopologicalSpace W] in
include hr in
lemma factorDual_kernel (φ : Points F K T →* ℂˣ) (n : q.ker) (ν : M) :
    coord F K T (factorDual F K T hs s r φ n) ν =
      φ (GaloisPoint.extend F K T.toGrp (GaloisPoint.norm F K T (unitPoint F K T ν (r n)))) := by
  rw [coord_factorDual, factorProduct_kernel F K T hs s r hr]

include hq hr in
lemma Matches.kernel (hz : Matches F K T hs projW s r z χ) (n : q.ker) (ν : M) :
    coord F K T (z.val n) ν = χ (GaloisPoint.norm F K T (unitPoint F K T ν (r n))) := by
  obtain ⟨φ, hφ⟩ := exists_point_extension F K T χ
  obtain ⟨a, ha⟩ := (hz φ).mp hφ
  rw [hφ, ← factorDual_kernel F K T hs s r hr, ha, smul_kernel F K T hs projW q hq,
    mul_comm a, mul_assoc, mul_inv_cancel, mul_one]

omit [IsAffine T.X.left] [IsGalois F K] in
include hs hq in
lemma bounded_iff_kernel (z : ordinaryCocycles ρ projW) (t : Section q) :
    IsBoundedCochain z.val ↔ ∀ ν : M, ∀ n : q.ker, ‖(coord F K T (z.val n) ν : ℂ)‖ = 1 := by
  let u : ordinaryCocycles ρ (1 : q.ker →ₜ* Gal(Ω/F)) :=
    ⟨⟨fun n => z.val n, z.val.continuous.comp continuous_subtype_val⟩, by
      intro n m
      change z.val (n.val * m.val) = z.val n * ((1 : Gal(Ω/F)) • z.val m)
      rw [z.property, smul_kernel F K T hs projW q hq, one_smul]⟩
  have hu := bounded_iff_unitary_coordinates ρ u
  constructor
  · rintro ⟨U, hU, hz⟩ ν n
    exact hu.mp ⟨U, hU, fun n => hz n⟩ (cocharacterLattice.towerExtension F K Ω T ν) n
  · intro h
    obtain ⟨U, hU, hu'⟩ := hu.mpr (by
      intro m n
      obtain ⟨ν, rfl⟩ := (cocharacterLattice.towerExtension_bijective F K Ω T hs).2 m
      exact h ν n)
    refine ⟨⋃ g, (fun a => a * z.val (t g)) '' U,
      isCompact_iUnion fun g => hU.image (continuous_id.mul continuous_const), ?_⟩
    intro w
    let n : q.ker := ⟨w * (t (q w))⁻¹, by simp [t.right_inv]⟩
    refine Set.mem_iUnion.mpr ⟨q w, z.val n, hu' n, ?_⟩
    have e : n.val * t (q w) = w := inv_mul_cancel_right _ _
    exact (by rw [z.property, smul_kernel F K T hs projW q hq] :
      z.val (n.val * t (q w)) = z.val n * z.val (t (q w))).symm.trans (congrArg z.val e)

include hr hq in
theorem Matches.bounded_iff (hsurj : Function.Surjective r)
    (hz : Matches F K T hs projW s r z χ) :
    IsBoundedCochain z.val ↔ ∀ x, ‖(χ x : ℂ)‖ = 1 := by
  rw [bounded_iff_kernel F K T hs projW hq z s]
  simp only [Matches.kernel F K T hs projW hq s r hr hz]
  refine ⟨fun h x => ?_, fun h ν n => h _⟩
  have hn : ∀ t : tensors F K T,
      ‖(χ (GaloisPoint.norm F K T (tensorEquiv F K T hs t).toMul) : ℂ)‖ = 1 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, toMul_add, map_mul, Units.val_mul, norm_mul, ha, hb, mul_one]
    | tmul a ν =>
      obtain ⟨n, en⟩ := hsurj a.toMul
      have e := h ν n
      rw [en] at e
      exact e
  obtain ⟨t, ht⟩ := (tensorEquiv F K T hs).surjective
    (Additive.ofMul (GaloisPoint.extend F K T.toGrp x))
  have e := hn t
  rw [ht, toMul_ofMul, GaloisPoint.norm_extend, map_pow, Units.val_pow_eq_pow_val, norm_pow] at e
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Module.finrank_pos : 0 < Module.finrank F K).ne').mp
  rw [one_pow, e]

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
