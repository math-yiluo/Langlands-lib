import Langlands.AbelianScheme.IntegralInverseIsogeny
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree
import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.AbelianScheme.Tate.PrimeIntegralLatticeReflection
import Langlands.AbelianScheme.Tate.PrimeLocalizedHom
import Langlands.AbelianScheme.Tate.GeometricTorsionNativeRank
import Langlands.AbelianScheme.Tate.GeometricTorsionRankProof
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.AlgebraicGeometry.FiniteFlatConstantRankCompositionProof

/-! # Prime-to-`p` degree from integral inverse data -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale

universe u

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]

/-- Inverse maps up to multiplication by a positive integer coprime to `p`
give an actual isogeny of degree coprime to `p` over a connected base. -/
theorem isPrimeToPIsogeny_of_integralInverse (p : ℕ) [Fact p.Prime]
    {A B : AbelianScheme S} (f : A ⟶ B) (g : B ⟶ A)
    {n : ℕ} (hn : n.Coprime p) (hunit : IsUnit (n : Γ(S, ⊤)))
    (hfg : f ≫ g = n • 𝟙 A) (hgf : g ≫ f = n • 𝟙 B)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S) :
    IsPrimeToPIsogeny p f := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hp : p = 1 := by simpa using hn
    exact (Fact.out : p.Prime).ne_one hp
  let d : Rationalization.IntegralInverseData A B :=
    ⟨n, Nat.cast_ne_zero.mpr hn0, f, g, by simpa using hfg, by simpa using hgf⟩
  obtain ⟨hf, -, hg, -⟩ := integralInverseData_finiteEtaleIsogenies d
    (by
      change (0 : ℤ) < (n : ℤ)
      exact_mod_cast Nat.pos_of_ne_zero hn0) (by simpa [d] using hunit)
  change IsIsogeny f at hf
  change IsIsogeny g at hg
  let m : A ⟶ A := n • 𝟙 A
  have hm : IsIsogeny m := by
    rw [show m = f ≫ g from hfg.symm]
    exact hf.comp hg
  let A' := (baseChange s).obj A
  let z : A'.X.left := unitSection A' (IsLocalRing.closedPoint Ω)
  let x := pullback.fst A.X.hom s z
  obtain ⟨r, hr⟩ := exists_hasRelativeDimension_of_field A'
  have hcard := (Tate.geometricTorsionRank _ A' r hr n (Nat.pos_of_ne_zero hn0)
    (by simpa using hunit.map s.appTop.hom) Ω (𝟙 _)).2
  have hm' : (hom ((baseChange s).map m)).finrank z = n ^ (2 * r) := by
    rw [show (baseChange s).map m = n • 𝟙 A' by simp [m, A']]
    change (groupHom (n • 𝟙 A')).hom.hom.left.finrank z = _
    rw [Tate.groupHom_nsmul_id, ← Tate.natCard_level_eq_multiplicationFinrank
      A' n (Nat.cast_ne_zero.mpr hn0) z]
    exact hcard
  let : IsFinite (hom m) := hm.1
  let : Flat (hom m) := hm.2.1
  have hdeg : (hom m).finrank x = n ^ (2 * r) :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _
      (PolarizedFiniteLevel.hom_baseChange_isPullback s m) z).symm.trans hm'
  let : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace A.X.hom A.X.hom.isOpenMap
  let : ConnectedSpace B.X.left :=
    GeometricallyConnected.connectedSpace B.X.hom B.X.hom.isOpenMap
  let : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  let : IsFinite (hom g) := hg.1
  let : Flat (hom g) := hg.2.1
  refine ⟨hf, fun y => ?_⟩
  have hrankf := PolarizedFiniteLevel.isLocallyConstant_finrank_of_isIsogeny f hf
  have hrankg := PolarizedFiniteLevel.isLocallyConstant_finrank_of_isIsogeny g hg
  have hcomp := Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition
    _ _ _ (hom f) (hom g) ((hom f).finrank y) ((hom g).finrank x)
    (fun y' => hrankf.apply_eq_of_preconnectedSpace y' y)
    (fun x' => hrankg.apply_eq_of_preconnectedSpace x' x) x
  rw [← hom_comp, show f ≫ g = m from hfg, hdeg] at hcomp
  exact (hn.pow_left (2 * r)).coprime_dvd_left
    ⟨(hom g).finrank x, hcomp⟩

/-- A prime-local homomorphism expressed as an actual prime-to-`p` isogeny
divided by an integer coprime to the prime. -/
structure PrimeToPIsogenyPresentation (p : ℕ) [Fact p.Prime] {A B : AbelianScheme S}
    (f : HomP p A B) where
  denominator : ℕ
  numerator : A ⟶ B
  coprime : denominator.Coprime p
  isogeny : IsPrimeToPIsogeny p numerator
  relation : (denominator : PrimeLocalIntegers p) • f = homToHomP p numerator

/-- At an algebraically closed characteristic-zero point, the integral Tate
lattice gives denominators coprime to `p` for both arrows of a localized
isomorphism. The resulting numerator has prime-to-`p` degree. -/
noncomputable def primeToPIsogenyPresentation (p : ℕ) [Fact p.Prime]
    (htor : TorsionFiniteEtaleStatement.{u})
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S)
    {A B : AbelianScheme S}
    (e : (CoefficientExtension.of A : PrimeToPCategory p S) ≅ CoefficientExtension.of B) :
    PrimeToPIsogenyPresentation p e.hom := Classical.choice (by
  let F := homPToHom0 p A B e.hom
  let G := homPToHom0 p B A e.inv
  have hp := hu ⟨p, (Fact.out : p.Prime).pos, trivial⟩
  obtain ⟨a, ha, f, hf⟩ := Tate.PrimeAdic.exists_primeToP_integral_multiple p htor hp s F
    (Tate.PrimeAdic.homPToHom0_preserves_prime_image p (Over.mk s) e.hom)
  obtain ⟨b, hb, g, hg⟩ := Tate.PrimeAdic.exists_primeToP_integral_multiple p htor hp s G
    (Tate.PrimeAdic.homPToHom0_preserves_prime_image p (Over.mk s) e.inv)
  have hab := ha.mul_left hb
  have hpos : 0 < a * b := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at hab
    exact (Fact.out : p.Prime).ne_one (by simpa using hab)
  have hF : comp0 A B A F G = id0 A := by
    rw [show comp0 A B A F G = homPToHom0 p A A (compP p A B A e.hom e.inv) from
      (homPToHom0_compP p e.hom e.inv).symm,
      show compP p A B A e.hom e.inv = idP p A from e.hom_inv_id, homPToHom0_idP]
  have hG : comp0 B A B G F = id0 B := by
    rw [show comp0 B A B G F = homPToHom0 p B B (compP p B A B e.inv e.hom) from
      (homPToHom0_compP p e.inv e.hom).symm,
      show compP p B A B e.inv e.hom = idP p B from e.inv_hom_id, homPToHom0_idP]
  have hfg : f ≫ g = (a * b) • 𝟙 A := by
    apply Tate.ofHom_injective hu A A
    change homToHom0 (f ≫ g) = homToHom0 ((a * b) • 𝟙 A)
    rw [← comp0_homToHom0, show homToHom0 f = a • F from hf,
      show homToHom0 g = b • G from hg, map_nsmul (homToHom0 (A := A) (B := A)), homToHom0_id]
    simp only [← Nat.cast_smul_eq_nsmul ℚ, map_smul, LinearMap.smul_apply, hF, smul_smul,
      Nat.cast_mul, mul_comm (b : ℚ)]
  have hgf : g ≫ f = (a * b) • 𝟙 B := by
    apply Tate.ofHom_injective hu B B
    change homToHom0 (g ≫ f) = homToHom0 ((a * b) • 𝟙 B)
    rw [← comp0_homToHom0, show homToHom0 g = b • G from hg,
      show homToHom0 f = a • F from hf, map_nsmul (homToHom0 (A := B) (B := B)), homToHom0_id]
    simp only [← Nat.cast_smul_eq_nsmul ℚ, map_smul, LinearMap.smul_apply, hG, smul_smul,
      Nat.cast_mul]
  refine ⟨⟨a, f, ha, isPrimeToPIsogeny_of_integralInverse p f g hab
    (hu ⟨a * b, hpos, trivial⟩) hfg hgf s, ?_⟩⟩
  apply homPToHom0_injective p hu A B
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast, Nat.cast_smul_eq_nsmul]
  exact hf.symm)

end Langlands.AbelianScheme
