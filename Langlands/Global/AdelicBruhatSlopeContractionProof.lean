import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicNestedExponentPairingProof
import Langlands.Global.AdelicStandardBruhatParameter
import Langlands.Global.StandardChamberWeylRealization
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.GroupScheme.Rational.LanglandsInvariantForm
import Langlands.Geometry.Building.FiniteRealTorusSpace
import Langlands.LinearAlgebra.ObtuseBasisCones
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Bruhat slopes are contractions for a Weyl-invariant Hermitian norm

This module proves `BruhatSlopeContractionStatement` (Lapid 2011, Corollary 2, p.323, for the
norm of a Weyl-invariant inner product). A Weyl-invariant inner product `B` on `𝔞_0^*` gives
complex coordinates on `𝔞_{0,ℂ}^*` with `‖z‖² = B(Re z, Re z) + B(Im z, Im z)`. Restricted to `T`,
the slope of a Bruhat cell is the Weyl image of `λ|_T` followed by the `B`-orthogonal projection
onto the coroot annihilator of the target, and both maps are contractions for `B`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.LinearAlgebra (positiveFormCore)
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.BruhatSlopeContraction

section HermitianNorm

variable {X : Type*} [AddCommGroup X]

/-- The real part `ℂ ⊗ X → ℝ ⊗ X` of the scalar factor. -/
abbrev reMap : ℂ ⊗[ℤ] X →ₗ[ℝ] ℝ ⊗[ℤ] X :=
  AlgebraTensorModule.map Complex.reLm (LinearMap.id : X →ₗ[ℤ] X)

/-- The imaginary part `ℂ ⊗ X → ℝ ⊗ X` of the scalar factor. -/
abbrev imMap : ℂ ⊗[ℤ] X →ₗ[ℝ] ℝ ⊗[ℤ] X :=
  AlgebraTensorModule.map Complex.imLm (LinearMap.id : X →ₗ[ℤ] X)

theorem reMap_I_smul (z : ℂ ⊗[ℤ] X) : reMap (Complex.I • z) = -imMap z := by
  induction z using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    change (Complex.I * s).re ⊗ₜ[ℤ] χ = -(s.im ⊗ₜ[ℤ] χ)
    rw [Complex.I_mul_re, TensorProduct.neg_tmul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, neg_add]

theorem reMap_tmul_eq_smul (s : ℂ) (χ : X) :
    reMap (s ⊗ₜ[ℤ] χ) = s.re • ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
  change s.re ⊗ₜ[ℤ] χ = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem imMap_tmul_eq_smul (s : ℂ) (χ : X) :
    imMap (s ⊗ₜ[ℤ] χ) = s.im • ((1 : ℝ) ⊗ₜ[ℤ] χ) := by
  change s.im ⊗ₜ[ℤ] χ = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A positive definite symmetric real form on `ℝ ⊗ X` gives complex coordinates on `ℂ ⊗ X`
in which the square of the Hermitian norm of `z` is `B(Re z, Re z) + B(Re iz, Re iz)`. -/
theorem exists_hermitianCoordinates [Module.Finite ℝ (ℝ ⊗[ℤ] X)]
    (B : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] X)) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ (m : ℕ) (e : ℂ ⊗[ℤ] X ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)), ∀ z,
      ‖e z‖ ^ 2 = B (reMap z) (reMap z) + B (reMap (Complex.I • z)) (reMap (Complex.I • z)) := by
  let := positiveFormCore B hsymm hpos
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := ℝ ⊗[ℤ] X)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (ℝ ⊗[ℤ] X))
  let m := Module.finrank ℝ (ℝ ⊗[ℤ] X)
  let b := stdOrthonormalBasis ℝ (ℝ ⊗[ℤ] X)
  let u := b.toBasis
  have hsum (w : ℝ ⊗[ℤ] X) : B w w = ∑ i, u.repr w i ^ 2 := by
    have hnorm : ‖w‖ ^ 2 = B w w := norm_sq_eq_re_inner (𝕜 := ℝ) w
    rw [← hnorm, ← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    simp only [u, OrthonormalBasis.coe_toBasis_repr_apply, Real.norm_eq_abs, sq_abs]
  let e : ℂ ⊗[ℤ] X ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    (AlgebraTensorModule.cancelBaseChange ℤ ℝ ℂ ℂ X).symm ≪≫ₗ (u.baseChange ℂ).equivFun ≪≫ₗ
      (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm
  have hcoord : ∀ z i, e z i =
      ((u.repr (reMap z) i : ℝ) : ℂ) + Complex.I * ((u.repr (imMap z) i : ℝ) : ℂ) := by
    intro z i
    induction z using TensorProduct.inductionOn with
    | tmul s χ =>
      have h1 : e (s ⊗ₜ[ℤ] χ) i = (u.baseChange ℂ).repr (s ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℤ] χ)) i := rfl
      rw [h1, Module.Basis.baseChange_repr_tmul, reMap_tmul_eq_smul, imMap_tmul_eq_smul,
        map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.real_smul]
      push_cast
      conv_lhs => rw [← Complex.re_add_im s]
      ring
    | add x y hx hy =>
      rw [map_add]
      change e x i + e y i = _
      rw [hx, hy, map_add, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
      push_cast
      ring
  refine ⟨m, e, fun z => ?_⟩
  have hneg : B (-imMap z) (-imMap z) = B (imMap z) (imMap z) := by simp
  rw [EuclideanSpace.norm_sq_eq, reMap_I_smul, hneg, hsum, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcoord, Complex.sq_norm, mul_comm Complex.I, Complex.normSq_add_mul_I]

end HermitianNorm

/-- If `b` is `B`-orthogonal to `S` and `a - b ∈ S`, then `B b b ≤ B a a`. -/
theorem bilin_le_of_sub_mem {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hsymm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (S : Submodule ℝ W) {a b : W} (hb : b ∈ B.orthogonal S) (hab : a - b ∈ S) :
    B b b ≤ B a a := by
  let := positiveFormCore B hsymm hpos
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := W)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ W)
  have hnorm (w : W) : ‖w‖ ^ 2 = B w w := norm_sq_eq_re_inner (𝕜 := ℝ) w
  have horth : inner ℝ (a - b) b = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp hb) _ hab
  rw [← hnorm b, ← hnorm a]
  calc
    ‖b‖ ^ 2 ≤ ‖a - b‖ ^ 2 + ‖b‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    _ = ‖a‖ ^ 2 := by
      simpa only [sub_add_cancel, pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_real horth).symm

section Family

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}

local notation "Idx" => StandardIndex F G fam.i fam.ν

omit [NumberField F] in
/-- On the annihilator of `Δ_0^P`, the restrictions to `T` of `z` and of its nested restriction
`[z]_P` pair equally. -/
theorem pair_nestedExponentRestrict {q p : Idx} (hQP : q ≤ p)
    (z : ComplexCharacterParameter F (fam.P q)) {H : V fam.T}
    (hH : H ∈ rootAnnihilator fam.T p.1) :
    pair fam.T (fam.realExponent p (fam.nestedExponentRestrict hQP z)) H =
      pair fam.T (fam.realExponent q z) H := by
  have hpair := congrArg Complex.re
    (fam.complexParameterPairing_nestedExponentRestrict hQP
      (fam.torus q ≫ fam.l q) (by rw [Category.assoc, fam.torus_comp])
      (fam.torus p ≫ fam.l p) (by rw [Category.assoc, fam.torus_comp]) z hH).symm
  rw [re_complexParameterPairing_cocharacterFunctional,
    re_complexParameterPairing_cocharacterFunctional] at hpair
  exact hpair

/-- For a Weyl-invariant inner product `B` on `𝔞_0^*`, the real part of the restriction to `T` of
the slope `[s λ]_J` of a Bruhat piece has `B`-length at most that of the restriction of `λ`. The
restriction of `s λ` to `T` is the Weyl image of the restriction of `λ`, and the passage to `J`
is the `B`-orthogonal projection onto the coroot annihilator of `Δ_0^J`. -/
theorem slope_realPart_le {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) {π : fam.P J₁ ⟶ fam.M J₁}
    (hπ : fam.l J₁ ≫ π = 𝟙 (fam.M J₁))
    (B : LinearMap.BilinForm ℝ (Vstar fam.T)) (hB : IsWeylInvariantInnerProduct fam.i B)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    B (fam.realExponent J (pc.exponentSlope hJ π lam))
        (fam.realExponent J (pc.exponentSlope hJ π lam)) ≤
      B (fam.realExponent I lam) (fam.realExponent I lam) := by
  let transported := weylParameter (fam.l I₁) pc.conjugation π
    (parameterRestrict pc.source.inclusion lam)
  let a := fam.realExponent J₁ transported
  let x := fam.realExponent I lam
  let y := fam.realExponent J (pc.exponentSlope hJ π lam)
  have hax : a = relativeWeylFullRealAction fam.i (QuotientGroup.mk n) x :=
    fam.standardBruhatParameter I I₁ J₁ pc.source.inclusion n pc.conjugation π
      pc.source.inclusion_comp hπ pc.weylLevi lam
  have hBa : B a a = B x x := by rw [hax]; exact hB.2.2 _ _ _
  have hJroots : J.1 ⊆ relativeRoots fam.i :=
    J.2.trans (simpleRelativeRoots_subset_relativeRoots fam.i fam.ν)
  have hy : y ∈ corootAnnihilator fam.i fam.coroots J.1 :=
    fam.realExponent_mem_corootAnnihilator_of_le J _
  rw [corootAnnihilator_eq_orthogonal fam.i fam.coroots B hB J.1 hJroots] at hy
  have hab : a - y ∈ fam.rootSpanReal J.1 := by
    have hspan : characterAnnihilator (rootAnnihilator fam.T J.1) = fam.rootSpanReal J.1 := by
      unfold rootSpanReal
      rw [rootAnnihilator_eq_cocharacterAnnihilator,
        characterAnnihilator_cocharacterAnnihilator fam.maximalSplit.isSplitSubtorus.1]
    rw [← hspan, mem_characterAnnihilator]
    intro H hH
    have hpair := pair_nestedExponentRestrict hJ transported hH
    change pair fam.T (a - fam.realExponent J (fam.nestedExponentRestrict hJ transported)) H = 0
    rw [map_sub, LinearMap.sub_apply, hpair, sub_self]
  exact (bilin_le_of_sub_mem B hB.1 hB.2.1 _ hy hab).trans_eq hBa

end Family

end Langlands.Global.BruhatSlopeContraction

namespace Langlands.Global

open BruhatSlopeContraction Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints ArthurParabolicSpaces StandardParabolicFamily

/-- **Proof of `BruhatSlopeContractionStatement`** (Lapid 2011, Corollary 2). The Hermitian norm
is built from a Weyl-invariant inner product on `𝔞_0^*`; for it, restriction to `T` of every slope
is a Weyl isometry followed by an orthogonal projection, applied to real and imaginary parts. -/
theorem bruhatSlopeContraction : BruhatSlopeContractionStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro 𝓕
  obtain ⟨B, hB⟩ := ArthurRelative.exists_isWeylInvariantInnerProduct hG hi
  have : Module.Finite ℝ (ℝ ⊗[ℤ] GroupScheme.rationalCharacters T.toGrp) :=
    hi.isSplitSubtorus.1.finite_realCharacterSpace
  obtain ⟨m, e0, he0⟩ := exists_hermitianCoordinates
    (X := GroupScheme.rationalCharacters T.toGrp) B hB.1 hB.2.1
  refine ⟨m, e0, fun I R b s lam => ?_⟩
  let t (S : StandardIndex F G i ν) : 𝓕.T.toGrp ⟶ 𝓕.P S := torusToParabolic F i ν S.1
  have hreal (S : StandardIndex F G i ν) (z : ComplexCharacterParameter F (𝓕.P S)) :
      𝓕.realExponent S z =
        parameterRealPart F 𝓕.T.toGrp (parameterRestrict (t S) z) := by
    have ht : t S = 𝓕.torus S ≫ 𝓕.l S := torusToParabolic_eq_leviTorusHom_comp i ν S.1
    calc
      𝓕.realExponent S z = parameterRealPart F 𝓕.T.toGrp
          (parameterRestrict (𝓕.torus S ≫ 𝓕.l S) z) :=
        (parameterRealPart_pullback (𝓕.torus S ≫ 𝓕.l S) z).symm
      _ = parameterRealPart F 𝓕.T.toGrp (parameterRestrict (t S) z) :=
        congrArg (fun p => parameterRealPart F 𝓕.T.toGrp (parameterRestrict p z)) ht.symm
  have key := slope_realPart_le (fam := 𝓕) (b.piece s) (b.targetIndex_le s)
    (b.targetLeviRetraction_comp s) B hB
  have h1 := key lam
  have h2 := key (Complex.I • lam)
  simp only [hreal] at h1 h2
  simp only [map_smul] at h2
  have e1 := he0 (parameterRestrict (t R)
    ((b.piece s).exponentSlope (b.targetIndex_le s) (b.targetLeviRetraction s) lam))
  have e2 := he0 (parameterRestrict (t I) lam)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  exact e1.trans_le ((add_le_add h1 h2).trans_eq e2.symm)

end Langlands.Global
