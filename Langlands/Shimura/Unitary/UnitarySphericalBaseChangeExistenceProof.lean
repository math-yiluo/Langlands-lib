import Langlands.Shimura.Unitary.UnitaryBaseChangeLinearWeyl
import Langlands.Shimura.Unitary.UnitaryBaseChangeSatakeAlgebra
import Langlands.Shimura.Unitary.UnitaryBaseChangeSimilitudeSatake
import Langlands.Shimura.Unitary.KottwitzGeometricChartProof
import Langlands.Shimura.Unitary.KottwitzIwasawaProof
import Langlands.Shimura.Unitary.KottwitzSatakeIsomorphismProof
import Langlands.Galois.CoefficientIdentification
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Existence of spherical base change for the unitary group

See `UnitarySphericalBaseChangeExistenceProof.md`.
-/

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.UnitaryFundamentalLemma

open CentralSimpleUnitaryData KottwitzUnramified KottwitzDual KottwitzLocal
open SatakeAlgebra LevelHecke

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
  (θ : ℂ →+* PadicAlgCl p)

local notation "vₚ" => rationalPrimePlace p
local notation "L" => LevelHeckeAlgebra ℚ (linearLevel K n p)

private def geometricNorm : Exponents K n p →+ Cocharacter E n :=
  (unitaryGeometricExponent (Φ := Φ) θ).comp (normExponentHom E)

private def geometricLinearSatake : L →ₐ[ℚ] AddMonoidAlgebra ℂ (Cocharacter E n) :=
  (AddMonoidAlgebra.mapDomainAlgHom ℚ ℂ (geometricNorm (Φ := Φ) θ)).comp linearSatakeAlgHom

omit [NumberField E] in
private theorem geometricLinearSatake_coeff (hp : IsUnramifiedAt vₚ K) (f : L) :
    (geometricLinearSatake (Φ := Φ) θ f).coeff =
      (linearSatake (linearIwasawaExponents hp) f).mapDomain (geometricNorm (Φ := Φ) θ) := by
  change (linearSatakeAlgHom f).coeff.mapDomain _ = _
  rw [linearSatakeAlgHom_coeff hp]

omit [NumberField E] in
private theorem geometricLinearSatake_support (hp : IsUnramifiedAt vₚ K) (f : L)
    {a : Cocharacter E n} (ha : a ∈ (geometricLinearSatake (Φ := Φ) θ f).coeff.support) :
    a ∈ Set.range (geometricNorm (Φ := Φ) θ : Exponents K n p → Cocharacter E n) := by
  rw [geometricLinearSatake_coeff θ hp] at ha
  exact Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp ha)

private theorem geometricLinearSatake_mem_image (C : GeometricChart c θ)
    (hp : IsUnramifiedAt vₚ K) (f : L) :
    (geometricLinearSatake (Φ := Φ) θ f).coeff ∈
      rationalSatakeImage (frobeniusCMPerm hΦ θ) p 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, rfl⟩ := geometricLinearSatake_support (Φ := Φ) θ hp f ha
    exact embeddingCochar_frobenius_fixed hΦ θ (normExponentHom E b).val
  · intro w hw a
    rw [pow_one] at hw
    obtain ⟨s, hs⟩ := exists_geometricWeyl_norm hΦ θ hp hw
    let N := geometricNorm (Φ := Φ) (n := n) θ
    let P := linearSatake (linearIwasawaExponents hp) f
    have hcomp : KottwitzLocal.weylAct w ∘ N = N ∘ linearWeylAct s.1 :=
      funext fun b => (hs b).symm
    have hmap : (P.mapDomain N).mapDomain (KottwitzLocal.weylAct w) = P.mapDomain N := by
      rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_comp]
      exact congrArg (Finsupp.mapDomain N) (linearSatake_weylInvariant C hp f s.1)
    have hinj : Function.Injective (KottwitzLocal.weylAct (n := n) w) := by
      intro x y h
      refine Prod.ext ?_ ?_
      · change (KottwitzLocal.weylAct w x).1 = (KottwitzLocal.weylAct w y).1
        exact congrArg (fun t : Cocharacter E n => t.1) h
      · funext τ k
        simpa only [KottwitzLocal.weylAct, Equiv.symm_apply_apply] using
          congrArg (fun z : Cocharacter E n => z.2 τ (w τ k)) h
    rw [geometricLinearSatake_coeff θ hp]
    change (P.mapDomain N) (KottwitzLocal.weylAct w a) = (P.mapDomain N) a
    have he := DFunLike.congr_fun hmap (KottwitzLocal.weylAct w a)
    rw [Finsupp.mapDomain_apply_of_injective hinj] at he
    exact he.symm
  · intro a
    let N := geometricNorm (Φ := Φ) (n := n) θ
    let e := (N : Exponents K n p → Cocharacter E n) ∘ linearChartValuation.coset
    let w (a : Cocharacter E n) := (Real.sqrt (p : ℝ) : ℂ) ^ (-twoRhoPairing a)
    have hpair (b : Exponents K n p) : rhoPairing b = twoRhoPairing (N b) := by
      have h := rhoPairing_unitaryGeometricExponent hΦ θ hp (normExponentHom E b)
      rw [unitaryExponentHom_normExponentHom, rhoPairing_normExponents] at h
      change 2 * rhoPairing b = 2 * twoRhoPairing (N b) at h
      omega
    have hsum : (geometricLinearSatake (Φ := Φ) θ f).coeff =
        (heckeFun f).sum fun q z => Finsupp.single (e q) ((z : ℂ) * w (e q)) := by
      simp only [geometricLinearSatake_coeff θ hp, linearSatake, Finsupp.sum,
        Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hpair]
      rfl
    refine ⟨(heckeFun f).mapDomain e a, ?_⟩
    rw [hsum]
    simpa only [w, Nat.cast_one, neg_one_mul] using grouped_coefficients_apply (heckeFun f) e w a

private theorem nonempty_unitarySphericalBaseChange (C : GeometricChart c θ)
    (hp : IsUnramifiedAt vₚ K) (I : IwasawaExponents hΦ C (baseEmbedding p) c.level)
    (hI : IsSatakeIsomorphism hΦ C (baseEmbedding p) 1 I) :
    Nonempty (UnitarySphericalBaseChange c) := by
  let S := satakeRingHom I 1
  let P := geometricLinearSatake (Φ := Φ) (n := n) θ
  have hpre (f : L) : ∃ a : LevelHeckeAlgebra ℚ c.level,
      satakeTransform hΦ C (baseEmbedding p) 1 I a = (P f).coeff := by
    change (P f).coeff ∈ Set.range (satakeTransform hΦ C (baseEmbedding p) 1 I)
    rw [hI.2.2.2]
    exact geometricLinearSatake_mem_image hΦ θ C hp f
  choose lift hlift using hpre
  have hS : Function.Injective S := by
    intro a b hab
    apply hI.2.2.1
    simpa only [S, satakeRingHom_apply, AddMonoidAlgebra.ofCoeff_inj] using hab
  have hliftRing (f : L) : S (lift f) = P f := by
    simp only [S, satakeRingHom_apply, hlift, AddMonoidAlgebra.ofCoeff_coeff]
  let liftHom : L →+* LevelHeckeAlgebra ℚ c.level :=
    { toFun := lift
      map_one' := hS (by rw [hliftRing, map_one, map_one])
      map_zero' := hS (by rw [hliftRing, map_zero, map_zero])
      map_add' f g := hS (by rw [hliftRing, map_add, map_add, hliftRing, hliftRing])
      map_mul' f g := hS (by rw [hliftRing, map_mul, map_mul, hliftRing, hliftRing]) }
  have hsupport (f : L) : ↑(heckeFun (lift f)).support ⊆ Set.range (unitaryCoset c) := by
    refine unitaryCoset_support_of_satake c hp hΦ C I hI.2.2.1 _ ?_
    rw [hlift]
    intro a ha
    obtain ⟨b, rfl⟩ := geometricLinearSatake_support (Φ := Φ) θ hp f ha
    rfl
  let R := unitaryHeckeRestriction c
  let hom : L →+* LevelHeckeAlgebra ℚ (unitaryLevel c) :=
    { toFun := fun f => R (liftHom f)
      map_one' := (congrArg R (map_one liftHom)).trans (unitaryHeckeRestriction_one c)
      map_zero' := (congrArg R (map_zero liftHom)).trans (map_zero R)
      map_add' f g := (congrArg R (map_add liftHom f g)).trans (map_add R _ _)
      map_mul' f g := (congrArg R (map_mul liftHom f g)).trans
        (unitaryHeckeRestriction_mul c (lift f) (lift g) (hsupport f)) }
  refine ⟨{
    unitaryIwasawa := unitaryIwasawaExponents c hp
    linearIwasawa := linearIwasawaExponents hp
    hom := hom.toRatAlgHom
    satake_eq := ?_ }⟩
  intro f
  change unitarySatake c (unitaryIwasawaExponents c hp) (R (lift f)) =
    (linearSatake (linearIwasawaExponents hp) f).mapDomain (normExponents E)
  have hcompare := satakeTransform_unitaryHeckeRestriction c hp hΦ C I (lift f) (hsupport f)
  rw [hlift, geometricLinearSatake_coeff θ hp] at hcompare
  have hm : unitaryLatticeSatake c hp (R (lift f)) =
      (linearSatake (linearIwasawaExponents hp) f).mapDomain (normExponentHom E) := by
    apply Finsupp.mapDomain_injective (unitaryGeometricExponent_injective hΦ θ)
    rw [← Finsupp.mapDomain_comp]
    exact hcompare.symm
  rw [unitarySatake_eq_mapDomain, hm, ← Finsupp.mapDomain_comp]
  rfl

/-- Spherical base change for the unitary group at an unramified prime. -/
theorem unitarySphericalBaseChangeExistence : UnitarySphericalBaseChangeExistence := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D p _ c hp
  let : IsCMField K := IsCMField.ofCMExtension E K
  let cmType := Langlands.Global.CMType.canonical K
  let Φ := cmType.embeddingAbove E
  have hΦ : IsCMSection E K Φ := cmType.embeddingAbove_restrict E
  let θ := (Langlands.GaloisRepresentation.padicAlgClComplexEquiv p).symm.toRingHom
  obtain ⟨C⟩ := geometricChartExistence D.toSecondKindInvolution n p c θ
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  obtain ⟨I⟩ := (iwasawaExponentsExistence.{0, 0, 0, 0}
    D.toSecondKindInvolution n hΦ hn p hp c θ C).1
  exact nonempty_unitarySphericalBaseChange hΦ θ C hp I
    ((satakeIsomorphism.{0, 0, 0, 0} D.toSecondKindInvolution n hΦ hn p hp c θ C).1 I)

end Langlands.Shimura.UnitaryFundamentalLemma
