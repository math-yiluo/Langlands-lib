import Langlands.Endoscopy.TorusLLC.FiniteDualCoordinates

/-! # Matching cocycles and characters at a finite splitting field -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois NormalizedTwoCocycle GroupExtensionPushout
open scoped CategoryTheory.MonObj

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

/-- The geometric dual cochain obtained from a character on coefficient points. -/
def factorDual (h : IsSplitTorus (baseChanged F K T).toGrp)
    (t : Section q) (a : q.ker →* Kˣ) (φ : Points F K T →* ℂˣ) (w : W) : AnalyticDual ρ :=
  writeDual F K T h (t.factorSum a D (pointForm F K T h φ) w).toAddMonoidHom

omit [TopologicalSpace W] in
lemma coord_factorDual (φ : Points F K T →* ℂˣ) (w : W) (ν : M) :
    coord F K T (factorDual F K T hs s r φ w) ν = factorProduct F K T s r φ w ν := by
  rw [factorDual, coord_writeDual]
  exact factorSum_toMul F K T hs s r φ w ν

include hq hr in
lemma factorDual_mul (φ : Points F K T →* ℂˣ) (w v : W) :
    factorDual F K T hs s r φ (w * v) =
      factorDual F K T hs s r φ w * (projW w • factorDual F K T hs s r φ v) := by
  apply coord_ext F K T hs
  intro ν
  rw [coord_mul, coord_smul F K T hs projW q hq, coord_factorDual, coord_factorDual,
    coord_factorDual, factorProduct_mul F K T hs s r hr]

omit [TopologicalSpace W] in
lemma factorDual_char_mul (φ ψ : Points F K T →* ℂˣ) (w : W) :
    factorDual F K T hs s r (φ * ψ) w =
      factorDual F K T hs s r φ w * factorDual F K T hs s r ψ w := by
  apply coord_ext F K T hs
  intro ν
  simp only [coord_mul, coord_factorDual, factorProduct, MonoidHom.mul_apply, Finset.prod_mul_distrib]

/-- Matching by extension of the character and conjugacy of the resulting
cochain. The equivalence is tested against every abstract extension candidate. -/
def Matches (h : IsSplitTorus (baseChanged F K T).toGrp)
    (p : W →ₜ* Gal(AlgebraicClosure F/F)) (t : Section q) (a : q.ker →* Kˣ)
    (z : ordinaryCocycles ρ p) (χ : TorusPoints F T →* ℂˣ) : Prop :=
  ∀ φ : Points F K T →* ℂˣ, (∀ x, χ x = φ (GaloisPoint.extend F K T.toGrp x)) ↔
    ∃ b : AnalyticDual ρ, ∀ w, factorDual F K T h t a φ w = b * z.val w * (p w • b⁻¹)

include hq in
lemma factorDual_conjugate_iff (z : ordinaryCocycles ρ projW) (φ : Points F K T →* ℂˣ) :
    (∃ a : AnalyticDual ρ, ∀ w, factorDual F K T hs s r φ w = a * z.val w * (projW w • a⁻¹)) ↔
      ∃ b : M →+ Additive ℂˣ, ∀ w (ν : M),
        (finiteValues F K T projW z w ν).toMul / factorProduct F K T s r φ w ν =
          (b (cocharacterLattice.galoisRepresentation F K T (q w)⁻¹ ν)).toMul / (b ν).toMul := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨readDual F K T a, fun w ν => ?_⟩
    change coord F K T (z.val w) ν / _ = _
    rw [← coord_factorDual F K T hs, ha, coord_mul, coord_mul, coord_smul F K T hs projW q hq,
      coord_inv, readDual_toMul, readDual_toMul]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_inv]
    abel
  · rintro ⟨b, hb⟩
    refine ⟨writeDual F K T hs b, fun w => ?_⟩
    apply coord_ext F K T hs
    intro ν
    rw [coord_factorDual, coord_mul, coord_mul, coord_smul F K T hs projW q hq,
      coord_inv, coord_writeDual, coord_writeDual]
    have h := hb w ν
    change coord F K T (z.val w) ν / _ = _ at h
    have e := congrArg Additive.ofMul h
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_inv] at e ⊢
    rw [sub_eq_iff_eq_add.mp e]
    abel

variable [IsGalois F K] [IsAffine T.X.left]

include hq in
lemma existsUnique_matches (hsurj : Function.Surjective r)
    (hc : Tate.IsTateClass (coefficientRepresentation Gal(K/F) Kˣ)
      (cohomologyClass (s.cocycle r hr)))
    (z : ordinaryCocycles ρ projW) (hk : ∀ n : q.ker, r n = 1 → z.val n = 1) :
    ∃! χ : TorusPoints F T →* ℂˣ, Matches F K T hs projW s r z χ := by
  have h := existsUnique_character F K T hs s r hr hsurj hc (finiteValues F K T projW z)
    (finiteValues_mul F K T hs projW q hq z) (by
      intro n hn
      apply LinearMap.ext
      intro ν
      apply Additive.toMul.injective
      change coord F K T (z.val n) ν = 1
      rw [hk n hn, coord_one])
  simp only [Matches, factorDual_conjugate_iff F K T hs projW hq]
  exact h

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
