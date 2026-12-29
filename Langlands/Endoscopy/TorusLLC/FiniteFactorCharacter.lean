import Langlands.Endoscopy.TorusLLC.FiniteTensorPoints
import Langlands.Topology.ComplexCharacterExtension

/-! # Rational characters determined by products over a finite quotient -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover
open TorusPointsTensorGalois NormalizedTwoCocycle NormalizedTwoCocycle.SplittingModule
open GroupExtensionPushout
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "M" => cocharacterLattice (baseChanged F K T)
local notation "D" => latticeRepresentation F K T
local notation "U" => tensors F K T

/-- Evaluate a cocharacter over the splitting field and interpret the result
as an actual point of the original torus with coefficients in that field. -/
def unitPoint (ν : M) : Kˣ →* Points F K T where
  toFun a := (coefficientEvaluation F K T (Additive.ofMul a ⊗ₜ[ULift.{0} ℤ] ν)).toMul
  map_one' := by rw [ofMul_one, TensorProduct.zero_tmul, map_zero, toMul_zero]
  map_mul' a b := by rw [ofMul_mul, TensorProduct.add_tmul, map_add, toMul_add]

variable (hs : IsSplitTorus (baseChanged F K T).toGrp)

/-- Transport a complex character on coefficient points to an integral linear form. -/
def pointForm (h : IsSplitTorus (baseChanged F K T).toGrp) (φ : Points F K T →* ℂˣ) :
    U →ₗ[Scalars.{0}] Additive ℂˣ :=
  linearOfAdd (φ.toAdditive.comp (tensorEquiv F K T h).toAddMonoidHom)

variable [FiniteDimensional F K] [IsGalois F K] [IsAffine T.X.left]

/-- Transport a form on the invariant tensors to a rational character. -/
def baseCharacter (h : IsSplitTorus (baseChanged F K T).toGrp)
    (l : (U).ρ.invariants →ₗ[Scalars.{0}] Additive ℂˣ) : TorusPoints F T →* ℂˣ :=
  (l.toAddMonoidHom.comp (fixedPointEquiv F K T h).symm.toAddMonoidHom).toMultiplicative

lemma baseCharacter_fixedPoint (l : (U).ρ.invariants →ₗ[Scalars.{0}] Additive ℂˣ)
    (x : (U).ρ.invariants) :
    baseCharacter F K T hs l (fixedPoint F K T hs x).toMul = (l x).toMul := by
  change (l ((fixedPointEquiv F K T hs).symm (fixedPointEquiv F K T hs x))).toMul = _
  rw [AddEquiv.symm_apply_apply]

lemma baseCharacter_eq_iff (l : (U).ρ.invariants →ₗ[Scalars.{0}] Additive ℂˣ)
    (φ : Points F K T →* ℂˣ) :
    (∀ t, baseCharacter F K T hs l t = φ (GaloisPoint.extend F K T.toGrp t)) ↔
      ∀ t : (U).ρ.invariants, l t = pointForm F K T hs φ t.val := by
  constructor
  · intro h t
    have he := h (fixedPoint F K T hs t).toMul
    rw [baseCharacter_fixedPoint, extend_fixedPoint] at he
    exact Additive.toMul.injective he
  · intro h t
    obtain ⟨x, hx⟩ := (fixedPoint_bijective F K T hs).2 (Additive.ofMul t)
    rw [← show (fixedPoint F K T hs x).toMul = t from congrArg Additive.toMul hx,
      baseCharacter_fixedPoint, extend_fixedPoint]
    exact congrArg Additive.toMul (h x)

omit [IsGalois F K] [FiniteDimensional F K] in
lemma exists_point_extension (χ : TorusPoints F T →* ℂˣ) :
    ∃ φ : Points F K T →* ℂˣ, ∀ t, χ t = φ (GaloisPoint.extend F K T.toGrp t) := by
  obtain ⟨φ, hφ⟩ := Topology.exists_complex_character_extension (GaloisPoint.extend F K T.toGrp)
    (GaloisPoint.extend_injective F K T.toGrp) χ
  exact ⟨φ, fun t => (DFunLike.congr_fun hφ t).symm⟩

variable {W : Type} [Group W] {q : W →* Gal(K/F)} (s : Section q) (r : q.ker →* Kˣ)
    (hr : ∀ (w : W) (n : q.ker), r (conjugateKernel q w n) = q w • r n)

/-- Evaluate translated cocharacters at the section factors and multiply
character values over the finite Galois group. -/
def factorProduct (φ : Points F K T →* ℂˣ) (w : W) (ν : M) : ℂˣ :=
  ∏ g : Gal(K/F), φ (unitPoint F K T (cocharacterLattice.galoisRepresentation F K T g ν)
    (r (s.factor g w)))

omit [IsGalois F K] [IsAffine T.X.left] in
lemma factorSum_toMul (φ : Points F K T →* ℂˣ) (w : W) (ν : M) :
    (s.factorSum r D (pointForm F K T hs φ) w ν).toMul = factorProduct F K T s r φ w ν := by
  rw [Section.factorSum_apply, toMul_sum]
  rfl

include hs hr in
lemma factorProduct_kernel (φ : Points F K T →* ℂˣ) (n : q.ker) (ν : M) :
    factorProduct F K T s r φ n ν =
      φ (GaloisPoint.extend F K T.toGrp (GaloisPoint.norm F K T (unitPoint F K T ν (r n)))) := by
  rw [← factorSum_toMul F K T hs, s.factorSum_kernel r hr]
  let x : U := Additive.ofMul (r n) ⊗ₜ[ULift.{0} ℤ] ν
  have hn : GaloisPoint.extend F K T.toGrp (GaloisPoint.norm F K T (unitPoint F K T ν (r n))) =
      (tensorEquiv F K T hs ((U).ρ.norm x)).toMul := by
    change GaloisPoint.extend F K T.toGrp (GaloisPoint.norm F K T
      (tensorEquiv F K T hs x).toMul) = _
    rw [← fixedPoint_norm, extend_fixedPoint]
    rfl
  rw [hn]
  rfl

include hs hr in
omit [IsGalois F K] [IsAffine T.X.left] in
lemma factorProduct_mul (φ : Points F K T →* ℂˣ) (w v : W) (ν : M) :
    factorProduct F K T s r φ (w * v) ν =
      factorProduct F K T s r φ w ν *
        factorProduct F K T s r φ v (cocharacterLattice.galoisRepresentation F K T (q w)⁻¹ ν) := by
  rw [← factorSum_toMul F K T hs, s.factorSum_mul r hr, toMul_add, factorSum_toMul F K T hs]
  exact congrArg (_ * ·) (factorSum_toMul F K T hs s r φ v _)

include hs in
/-- The extension criterion on actual points. A cocycle, given on the finite
cocharacter lattice, determines exactly one rational character. -/
theorem existsUnique_character (hsurj : Function.Surjective r)
    (hc : Tate.IsTateClass (coefficientRepresentation Gal(K/F) Kˣ)
      (cohomologyClass (s.cocycle r hr)))
    (z : W → D →ₗ[Scalars.{0}] Additive ℂˣ)
    (hz : ∀ x y d, z (x * y) d = z x d + z y ((D).ρ (q x)⁻¹ d))
    (hk : ∀ n : q.ker, r n = 1 → z n = 0) :
    ∃! χ : TorusPoints F T →* ℂˣ, ∀ φ : Points F K T →* ℂˣ,
      (∀ t, χ t = φ (GaloisPoint.extend F K T.toGrp t)) ↔
      ∃ b : M →+ Additive ℂˣ, ∀ w (ν : M),
        (z w ν).toMul / factorProduct F K T s r φ w ν =
          (b (cocharacterLattice.galoisRepresentation F K T (q w)⁻¹ ν)).toMul / (b ν).toMul := by
  let : DivisibleBy (Additive ℂˣ) ℕ := Topology.complexUnitsDivisibleByNat
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let : Module.Free Scalars.{0} D := latticeRepresentation_free F K T hs
  obtain ⟨l, hl, -⟩ := s.existsUnique_factorSum_character r hr D hsurj hc z hz hk
  have he (φ : Points F K T →* ℂˣ) :
      (∀ t, baseCharacter F K T hs l t = φ (GaloisPoint.extend F K T.toGrp t)) ↔
      ∃ b : M →+ Additive ℂˣ, ∀ w (ν : M),
        (z w ν).toMul / factorProduct F K T s r φ w ν =
          (b (cocharacterLattice.galoisRepresentation F K T (q w)⁻¹ ν)).toMul / (b ν).toMul := by
    rw [baseCharacter_eq_iff, hl]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b.toAddMonoidHom, fun w ν => ?_⟩
      rw [← factorSum_toMul F K T hs]
      exact congrArg Additive.toMul (hb w ν)
    · rintro ⟨b, hb⟩
      refine ⟨linearOfAdd b, fun w ν => ?_⟩
      apply Additive.toMul.injective
      rw [toMul_sub, factorSum_toMul F K T hs]
      exact hb w ν
  refine ⟨baseCharacter F K T hs l, he, ?_⟩
  intro ψ hψ
  obtain ⟨φ, hφ⟩ := exists_point_extension F K T ψ
  have h := (he φ).mpr ((hψ φ).mp hφ)
  exact MonoidHom.ext fun t => (hφ t).trans (h t).symm

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
