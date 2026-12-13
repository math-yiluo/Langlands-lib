import Langlands.AbelianScheme.Tate.TwistPrimeMultiplier
import Langlands.AlgebraicGeometry.FiniteEtale.PointPrecompositionAut
import Langlands.Galois.Local.SpectralProof
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Inverse point loops on roots of unity -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.TateTwist.Geometry

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme Langlands.LocalGalois

universe u
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S) (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (p : ℕ) [Fact p.Prime]

private theorem affinePoint_precomp (m : ℕ) (φ : Ω →+* Ω)
    (x : Over.mk s ⟶ (mu S m).X) {s' : Spec (.of Ω) ⟶ S}
    (y : Over.mk s' ⟶ (mu S m).X) (hy : y.left = Spec.map (CommRingCat.ofHom φ) ≫ x.left) :
    mu.affinePointsEquiv m s' y = restrictRootsOfUnity φ m (mu.affinePointsEquiv m s x) := by
  have he : s' = Spec.map (CommRingCat.ofHom φ) ≫ s := by
    exact (Over.w y).symm.trans (by rw [hy, Category.assoc, Over.w x]; rfl)
  subst s'
  have he' : y = Gm.affineMap (CommRingCat.ofHom φ) s ≫ x := Over.OverMorphism.ext hy
  rw [he']
  exact mu.affinePointsEquiv_naturality m (CommRingCat.ofHom φ) s x

/-- The field endomorphism acts by the specified power on all roots
of unity of order dividing a power of `p`. -/
def HasRootPowerAction (p : ℕ) (φ : Ω →+* Ω) (q : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Ω), x ^ (p ^ n) = 1 → φ x = x ^ q

omit [Fact p.Prime] in
/-- Read the inverse point loop on roots of unity by its map of fields. -/
theorem hasTwistExponent_of_inv_pointPrecomposition
    {a : Spec (.of Ω) ≅ Spec (.of Ω)} (ha : a.hom ≫ s = s)
    (φ : Ω →+* Ω) (hφ : a.inv = Spec.map (CommRingCat.ofHom φ)) (q : ℕ)
    (hp : HasRootPowerAction p φ q) :
    HasTwistExponent s hs p (pointPrecompositionAut ha)⁻¹ q := by
  intro n _ _ z
  obtain ⟨x, rfl⟩ := (mu.levelEquiv (p ^ n) s).surjective z
  rw [levelMonodromy_kernel]
  let y := act s hs (mu S (p ^ n)).X (pointPrecompositionAut ha)⁻¹ x.toMul
  have hy : y.left = Spec.map (CommRingCat.ofHom φ) ≫ x.toMul.left := by rw [← hφ]; rfl
  let r := mu.affinePointsEquiv (p ^ n) s x.toMul
  change Additive.ofMul (mu.affinePointsEquiv (p ^ n) s y) = Additive.ofMul (r ^ q)
  rw [affinePoint_precomp s _ φ x.toMul y hy]
  apply congrArg Additive.ofMul
  apply rootsOfUnity.coe_injective
  apply hp n (r.val.val : Ω)
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val ((mem_rootsOfUnity _ _).mp r.property)

/-- Reduction detects the power action on prime-power roots of unity, including
in algebraic extensions of infinite degree. -/
theorem pow_of_residueHom (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (hp : IsUnit (p : extensionIntegers K Ω)) (σ : Gal(Ω/K)) (q : ℕ)
    (hσ : ∀ z, residueHom K Ω σ z = z ^ q) :
    HasRootPowerAction p σ.toRingHom q := by
  intro n x hx
  have hx' : x ∈ extensionIntegers K Ω := by
    rw [← integral_iff_mem_spectralIntegers]
    apply IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n)
    rw [hx]
    exact isIntegral_one
  let r : extensionIntegers K Ω := ⟨x, hx'⟩
  have hr : r ^ (p ^ n) = 1 := Subtype.ext hx
  have hu : IsUnit ((p ^ n : ℕ) : extensionIntegers K Ω) := by rw [Nat.cast_pow]; exact hp.pow _
  have he : integerAut K Ω σ r = r ^ q := by
    apply Separable.eq_of_pow_eq_one_of_sub_mem hu
    · rw [← map_pow, hr, map_one]
    · rw [← pow_mul, mul_comm, pow_mul, hr, one_pow]
    · rw [← residue_eq_zero_iff, map_sub, map_pow, ← residueHom_apply, hσ, sub_self]
  exact congrArg Subtype.val he

/-- A residue power for an inverse field action supplies the corresponding
exponent on the finite-level Tate twist. -/
theorem hasTwistExponent_of_inv_residueHom (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (hp : IsUnit (p : extensionIntegers K Ω)) {a : Spec (.of Ω) ≅ Spec (.of Ω)}
    (ha : a.hom ≫ s = s) (σ : Gal(Ω/K)) (hσ : a.inv = Spec.map (CommRingCat.ofHom σ.toRingHom))
    (q : ℕ) (hq : ∀ z, residueHom K Ω σ z = z ^ q) :
    HasTwistExponent s hs p (pointPrecompositionAut ha)⁻¹ q :=
  hasTwistExponent_of_inv_pointPrecomposition s hs p ha σ.toRingHom hσ q
    (pow_of_residueHom p K hp σ q hq)

end Langlands.TateTwist.Geometry
