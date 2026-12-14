import Langlands.Shimura.PEL.HarrisKottwitzCMGlobalEmbedding
import Langlands.Algebra.CentralSimple.MaximalSubfieldConjugacyProof
import Langlands.Shimura.Unitary.HarrisSplitPrimePoints

/-! # Geometric matching for the CM Frobenius field -/

noncomputable section
open NumberField Langlands.CentralSimple
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Comparison
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {T : CMFrobeniusField K n} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  {R Ω : Type} [Field R] [Algebra ℚ R] [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
local notation "σ" => D.toSecondKindInvolution.rationalInvolution

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Over an algebraically closed coefficient field, conjugacy of the underlying
units together with equality of multipliers implies conjugacy in the group. -/
theorem isConj_of_underlying_conj (j : L →+* K) (x y : (σ).Points Ω)
    (hu : IsConj x.val.1 y.val.1) (hm : x.val.2 = y.val.2) : IsConj x y := by
  let := imaginaryQuadraticAlgebra (A := A) j
  let := (IsAlgClosed.lift : L →ₐ[ℚ] Ω).toRingHom.toAlgebra
  let P := ImaginaryQuadraticSplit.splitting σ Ω (D.toSecondKindInvolution.isConjugationOn j)
  let e := P.similitudesEquiv
  have h₁ : IsConj (e x).1 (e y).1 := (Units.map P.projection.toMonoidHom).map_isConj hu
  obtain ⟨z, hz⟩ := isConj_iff.mp h₁
  refine isConj_iff.mpr ⟨e.symm (z, 1), e.injective ?_⟩
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
  exact Prod.ext hz (by change 1 * x.val.2 * (1 : Ωˣ)⁻¹ = y.val.2; simp [hm])

namespace CMGlobalEmbedding

variable (i : CMGlobalEmbedding T D)

omit [IsScalarTower E K A] in
/-- A local copy of the same maximal field gives the geometric conjugacy class
of the rational generator, provided the multiplier agrees. -/
theorem matching (j : L →+* K) (a : R →ₐ[ℚ] Ω) (x : (σ).Points R)
    [Algebra ℚ T.carrier] [IsScalarTower ℚ K T.carrier]
    (b : R ⊗[ℚ] T.carrier →ₐ[R] R ⊗[ℚ] A) (hb : Function.Injective b)
    (hc : ∀ k : K, b (1 ⊗ₜ[ℚ] algebraMap K T.carrier k) = 1 ⊗ₜ[ℚ] algebraMap K A k)
    (hg : b (1 ⊗ₜ[ℚ] T.generator.gen) = (x.val.1 : R ⊗[ℚ] A))
    (hm : x.val.2 = Units.map (algebraMap ℚ R).toMonoidHom T.generator.multiplier) :
    IsConj ((σ).diagonalPoints Ω i.point) ((σ).pointsMap a x) := by
  let := D.finite
  let := D.central
  let := D.simple
  let f := Algebra.TensorProduct.map (AlgHom.id R R) (i.hom.restrictScalars ℚ)
  have hf : Function.Injective f := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id : R →ₗ[ℚ] R) (i.hom.restrictScalars ℚ).toLinearMap Function.injective_id i.hom.injective
  have hfc (k : K) : f (1 ⊗ₜ[ℚ] algebraMap K T.carrier k) = 1 ⊗ₜ[ℚ] algebraMap K A k := by
    change 1 ⊗ₜ[ℚ] i.hom (algebraMap K T.carrier k) = _
    rw [i.hom.commutes]
  have hd : Module.finrank K A = Module.finrank K T.carrier ^ 2 := by rw [D.dimension, T.degree]
  obtain ⟨u, hu⟩ := (maximalSubfieldConjugacy ℚ K A T.carrier R hd f b hf hb hfc hc).1
  have h : IsConj (((σ).diagonalPoints R i.point).val.1) x.val.1 := by
    refine isConj_iff.mpr ⟨u, Units.ext ?_⟩
    exact (hu (1 ⊗ₜ[ℚ] T.generator.gen)).symm.trans hg
  apply isConj_of_underlying_conj (D := D) j
  · let c := AlgebraInvolution.changeCoefficients (A := A) a
    have H := (Units.map c.toMonoidHom).map_isConj h
    have he : Units.map c.toMonoidHom ((σ).diagonalPoints R i.point).val.1 =
        ((σ).diagonalPoints Ω i.point).val.1 := by
      apply Units.ext
      change a 1 ⊗ₜ[ℚ] i.hom T.generator.gen = 1 ⊗ₜ[ℚ] i.hom T.generator.gen
      rw [map_one]
    rw [he] at H
    exact H
  · change Units.map (algebraMap ℚ Ω).toMonoidHom T.generator.multiplier = Units.map a.toMonoidHom x.val.2
    rw [hm]
    exact Units.ext (a.commutes _).symm

end CMGlobalEmbedding
end Comparison

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple IntegralRepresentation
open KottwitzUnramified Global.PrimeToFiniteAdeleCoordinates IsLocalRing

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

variable
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))
local notation "κ" => LocalResidueClosure v.1
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "Sπ" => traitFrobeniusAlgebra t
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)

local notation "Tπ" => traitCMFrobeniusField t η hη c.charts hdiv q₀ hq cq wq f hs hf
local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "δ" => t.traitFramedFrobenius η hη
private local instance (priority := 2000) (r : Global.FinitePlace ℚ) : Algebra ℚ (FiniteCompletion ℚ r) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ r

/-- The diagonal realization of the Frobenius field of a contributing fixed tuple. -/
def traitCMGlobalEmbedding : CMGlobalEmbedding Tπ D :=
  (Tπ).globalEmbedding D C (isCMSection_harrisCMSection E j τ₀) c
    (traitCMAwayEmbedding t η hη c.charts hdiv q₀ hq cq wq f hs hf)

local notation "iπ" => traitCMGlobalEmbedding t η hη c hdiv q₀ hq cq wq f hs hf

/-- The rational point has the required geometric class at each retained prime. -/
theorem traitCMGlobalEmbedding_matching (u : PrimeToFinitePlace p) :
    IsConj ((σ).diagonalPoints (AlgebraicClosure (FiniteCompletion ℚ u.1)) (iπ).point)
      ((σ).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ u.1) _)
        (DefiniteForms.primeToLocalMap σ p u δ)) := by
  let : Algebra ℚ (Tπ).carrier := (Sπ).rat
  let : IsScalarTower ℚ K (Tπ).carrier := (Sπ).tower
  let H := traitFrobeniusCenterMap t η u
  refine (iπ).matching j _ ((σ).pointsMap (eval p u) δ) H.hom
    (traitFrobeniusCenterMap_injective t η u) H.center (traitFrobeniusCenterMap_gen t η hη u) ?_
  rw [show ((σ).pointsMap (eval p u) δ).val.2 = _ from (σ).pointsMap_multiplier (eval p u) δ,
    t.traitFramedFrobenius_multiplier η hη]
  exact Units.ext ((eval p u).commutes (t.traitFrobeniusMultiplier : ℚ))

end Langlands.Shimura.PEL.KottwitzPointCount
