import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianScheme.Tate.ConnectedTorsionDetection
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.AbelianScheme.Tate.PrimeAdicSeparation
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.AbelianScheme.Tate.RestrictedProductProof
import Mathlib.Data.Nat.Factorization.Basic

/-! # Reflection of prime-local integrality by the Tate module -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open GroupScheme.Tate.PrimeAdic (toRational_injective)

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime]

/-- If a rational homomorphism sends the integral `p`-adic Tate lattice into
the target lattice at one geometric point, it has an actual representative
with denominator coprime to `p`. -/
theorem exists_primeToP_integral_multiple
    (htor : TorsionFiniteEtaleStatement.{u})
    [IsLocallyNoetherian S] [ConnectedSpace S]
    (hpunit : IsUnit (p : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {A B : AbelianScheme S}
    (r : Hom0 A B)
    (hr : ∀ x : Integral A (Over.mk s) p, ∃ y : Integral B (Over.mk s) p,
      rationalHomMap (Over.mk s) p r (toRational A (Over.mk s) p x) =
        toRational B (Over.mk s) p y) :
    ∃ d : ℕ, d.Coprime p ∧ ∃ g : A ⟶ B, Rationalization.ofHom g = d • r := by
  obtain ⟨N, hN, f, hf⟩ := exists_positive_integral_multiple r
  let k := N.factorization p
  let d := N / p ^ k
  have hNd : p ^ k * d = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
  have hd : d.Coprime p := (Nat.coprime_ordCompl (Fact.out : p.Prime) hN.ne').symm
  have hk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos _
  have hku : IsUnit (↑(p ^ k : ℕ) : Γ(S, ⊤)) := by
    rw [Nat.cast_pow]
    exact hpunit.pow k
  have hmap (x : Integral A (Over.mk s) p) :
      ∃ y : Integral B (Over.mk s) p, map (Over.mk s) p f x = N • y := by
    obtain ⟨y, hy⟩ := hr x
    refine ⟨y, toRational_injective B.toGrp (Over.mk s) p ?_⟩
    calc
      toRational B (Over.mk s) p (map (Over.mk s) p f x) =
          rationalHomMap (Over.mk s) p (Rationalization.ofHom f)
            (toRational A (Over.mk s) p x) := by
              rw [rationalHomMap_ofHom]
              exact (rationalMap_tmul (Over.mk s) p f 1 x).symm
      _ = N • rationalHomMap (Over.mk s) p r (toRational A (Over.mk s) p x) := by
              rw [hf, map_nsmul]
              rfl
      _ = toRational B (Over.mk s) p (N • y) := by rw [hy, map_nsmul]
  have heval : Function.Surjective (GroupScheme.Tate.PrimeAdic.evaluation A.toGrp
      (Over.mk s) p k) := by
    apply GroupScheme.Tate.PrimeAdic.evaluation_surjective_of_pow
    intro y
    obtain ⟨x, hx⟩ := (multiplication_isIsogeny_of_isUnit A p hpunit).pointsHom_surjective s y
    refine ⟨x, ?_⟩
    change x ≫ (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom = y at hx
    simpa only [GroupScheme.points_multiplication, zpow_natCast] using hx
  have hz (z : GroupScheme.Tate.Level A.toGrp (Over.mk s) (p ^ k)) :
      GroupScheme.Tate.levelMap (Over.mk s) (groupHom f) (p ^ k) z = 0 := by
    obtain ⟨x, rfl⟩ := heval z
    obtain ⟨y, hy⟩ := hmap x
    rw [← GroupScheme.Tate.PrimeAdic.evaluation_map (Over.mk s) p (groupHom f), hy,
      map_nsmul, ← hNd, ← smul_smul]
    exact GroupScheme.Tate.level_nsmul_eq_zero B.toGrp (Over.mk s) (p ^ k) _
  have hker := kernel_comp_eq_one_of_levelMap_eq_zero htor s f (p ^ k) hk hku hz
  let hki := multiplication_isIsogeny_of_isUnit A (p ^ k) hku
  let g : A ⟶ B := Additive.ofMul
    (GroupScheme.IsogenyFactorization.lift hki (groupHom f) hker)
  have hfac : ((p ^ k) • 𝟙 A) ≫ g = f := by
    apply Additive.toMul.injective
    change groupHom ((p ^ k) • 𝟙 A) ≫ groupHom g = groupHom f
    rw [groupHom_nsmul_id]
    exact GroupScheme.IsogenyFactorization.fac hki (groupHom f) hker
  have hfg : p ^ k • g = f := by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using hfac
  have hg : p ^ k • Rationalization.ofHom g = p ^ k • (d • r) := by
    rw [← map_nsmul, hfg, hf, smul_smul, hNd]
  have hkr : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨d, hd, g, ?_⟩
  have hc := congrArg (fun t : Hom0 A B => ((p ^ k : ℕ) : ℚ)⁻¹ • t) hg
  simpa only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hkr,
    inv_mul_cancel_left₀ hkr, one_smul] using hc

/-- A rational homomorphism preserving the integral `p`-adic Tate lattices
comes from a prime-to-`p` localized homomorphism. -/
theorem exists_homPToHom0_eq_of_prime_image
    (htor : TorsionFiniteEtaleStatement.{u})
    [IsLocallyNoetherian S] [ConnectedSpace S]
    (hpunit : IsUnit (p : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {A B : AbelianScheme S}
    (r : Hom0 A B)
    (hr : ∀ x : Integral A (Over.mk s) p, ∃ y : Integral B (Over.mk s) p,
      rationalHomMap (Over.mk s) p r (toRational A (Over.mk s) p x) =
        toRational B (Over.mk s) p y) :
    ∃ g : HomP p A B, homPToHom0 p A B g = r := by
  obtain ⟨d, hd, g, hg⟩ := exists_primeToP_integral_multiple p htor hpunit s r hr
  obtain ⟨v, hv⟩ := PrimeLocalIntegers.isUnit_natCast p hd
  refine ⟨(↑v⁻¹ : PrimeLocalIntegers p) • homToHomP p g, ?_⟩
  rw [homPToHom0_smul, homPToHom0_homToHomP]
  change PrimeLocalIntegers.toRat p (↑v⁻¹ : PrimeLocalIntegers p) •
    Rationalization.ofHom g = r
  rw [hg, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    ← map_natCast (PrimeLocalIntegers.toRat p), ← hv, ← map_mul, Units.inv_mul, map_one,
    one_smul]

/-- The prime-to-`p` localized morphism obtained from preservation of the
integral Tate lattices at a geometric point. -/
def homPOfPrimeImage
    (htor : TorsionFiniteEtaleStatement.{u})
    [IsLocallyNoetherian S] [ConnectedSpace S]
    (hpunit : IsUnit (p : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {A B : AbelianScheme S}
    (r : Hom0 A B)
    (hr : ∀ x : Integral A (Over.mk s) p, ∃ y : Integral B (Over.mk s) p,
      rationalHomMap (Over.mk s) p r (toRational A (Over.mk s) p x) =
        toRational B (Over.mk s) p y) : HomP p A B :=
  (exists_homPToHom0_eq_of_prime_image p htor hpunit s r hr).choose

@[simp]
theorem homPToHom0_homPOfPrimeImage
    (htor : TorsionFiniteEtaleStatement.{u})
    [IsLocallyNoetherian S] [ConnectedSpace S]
    (hpunit : IsUnit (p : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {A B : AbelianScheme S}
    (r : Hom0 A B)
    (hr : ∀ x : Integral A (Over.mk s) p, ∃ y : Integral B (Over.mk s) p,
      rationalHomMap (Over.mk s) p r (toRational A (Over.mk s) p x) =
        toRational B (Over.mk s) p y) :
    homPToHom0 p A B (homPOfPrimeImage p htor hpunit s r hr) = r :=
  (exists_homPToHom0_eq_of_prime_image p htor hpunit s r hr).choose_spec

end Langlands.AbelianScheme.Tate.PrimeAdic
