import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayExtension
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Algebra.AdelicConjugacySplitChart
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryStableConjugator
import Langlands.Shimura.Unitary.HarrisClozelSignPlaceComplement

/-! # A single away conjugator for the unpolarized virtual comparison -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

local notation "σ" => D.rationalInvolution
local notation "a₀" => (σ).underlyingUnit t.rational
local notation "Af" => PrimeToFiniteAdeles p
local notation "aw" => ((σ).baseChange Af).underlyingUnit t.away

namespace KottwitzTriple

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem conjugate_all_places (hreg : IsRegularRational D t.rational)
    (z : (Adeles ℚ ⊗[ℚ] A)ˣ)
    (hl : ∀ v : Place ℚ, IsConj (extendUnit (F := ℚ) (placeCompletion ℚ v) a₀)
      (Units.map (AlgebraInvolution.changeCoefficients (A := A) (adeleProjection ℚ v)).toMonoidHom z)) :
    IsConj (extendUnit (F := ℚ) (Adeles ℚ) a₀) z := by
  let := D.finite
  let := D.central
  let := D.simple
  let N := finiteGaloisSplittingField K A
  let : NumberField N := NumberField.of_module_finite K N
  let e := finiteGaloisSplittingChart K A
  let : Algebra ℚ (Adeles K) := ((algebraMap K (Adeles K)).comp (algebraMap ℚ K)).toAlgebra
  let : IsScalarTower ℚ K (Adeles K) := IsScalarTower.of_algebraMap_eq' rfl
  let j := HarrisClozel.divisionTensorAdelesEquiv ℚ K A
  let J := Units.mapEquiv j.toRingEquiv.toMulEquiv
  have hj : J (extendUnit (F := ℚ) (Adeles ℚ) a₀) = extendUnit (Adeles K) a₀ := by
    apply Units.ext
    change j ((1 : Adeles ℚ) ⊗ₜ[ℚ] (a₀).val) = (1 : Adeles K) ⊗ₜ[K] (a₀).val
    rw [HarrisClozel.divisionTensorAdelesEquiv_tmul, map_one]
  have hs : (e (1 ⊗ₜ[K] (a₀).val)).charpoly.Separable := by
    rw [← reducedCharpoly_map_chart K A e]
    exact Polynomial.Separable.map hreg
  have hconj : IsConj (extendUnit (Adeles K) a₀) (J z) := by
    apply isConj_adelic_of_local_isConj e a₀ (J z) hs
    intro w
    let q := restrictPlace ℚ K w
    let v := HarrisClozel.divisionPlaceTensorMap (E := ℚ) (A := A) w
    have hproj (u : (Adeles ℚ ⊗[ℚ] A)ˣ) :
        Units.map (AlgebraInvolution.changeCoefficients (A := A)
          (adeleProjection K w)).toMonoidHom (J u) =
        Units.map v.toMonoidHom
          (Units.map (AlgebraInvolution.changeCoefficients (A := A)
            (adeleProjection ℚ q)).toMonoidHom u) :=
      Units.ext (HarrisClozel.divisionTensorAdelesEquiv_place w u.val)
    rw [← hj, hproj, hproj]
    have ha : Units.map (AlgebraInvolution.changeCoefficients (A := A)
        (adeleProjection ℚ q)).toMonoidHom (extendUnit (F := ℚ) (Adeles ℚ) a₀) =
        extendUnit (F := ℚ) (placeCompletion ℚ q) a₀ := by
      apply Units.ext
      change AlgebraInvolution.changeCoefficients (adeleProjection ℚ q) (1 ⊗ₜ[ℚ] (a₀).val) = 1 ⊗ₜ[ℚ] (a₀).val
      rw [AlgebraInvolution.changeCoefficients_tmul, map_one]
    rw [ha]
    exact (Units.map v.toMonoidHom).map_isConj (hl q)
  rw [← hj] at hconj
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    J.symm.toMonoidHom.map_isConj hconj

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
set_option synthInstance.maxHeartbeats 300000

attribute [local instance high] AlgebraicClosure.instAlgebra

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem conjugate_at (hm : t.HasMatchingAwayComponents) (w : PrimeToFinitePlace p) :
    IsConj (extendUnit (F := ℚ) (FiniteCompletion ℚ w.val) a₀)
      (Units.map (VirtualAway.component w).toMonoidHom aw) := by
  let F := FiniteCompletion ℚ w.val
  let L := AlgebraicClosure F
  let : Infinite F := Infinite.of_injective _ (algebraMap ℚ F).injective
  let : FiniteDimensional F (F ⊗[ℚ] A) := Module.Finite.of_basis ((Module.finBasis ℚ A).baseChange F)
  let e := Units.mapEquiv (gramCancelBaseChangeAlg (k := ℚ) (F := F) (E := L) (B := A)).toRingEquiv.toMulEquiv
  let x := extendUnit (F := ℚ) F a₀
  let y := Units.map (VirtualAway.component w).toMonoidHom aw
  have h : IsConj (e (extendUnit L x)) (e (extendUnit L y)) := by
    have he (u : (F ⊗[ℚ] A)ˣ) : e (extendUnit L u) =
        Units.map (AlgebraInvolution.changeCoefficients (A := A)
          ((Algebra.ofId F L).restrictScalars ℚ)).toMonoidHom u :=
      gramCancelBaseChange_extendUnit u
    rw [he, he]
    obtain ⟨u, hu⟩ := isConj_iff.mp (hm w)
    have heq := congrArg ((σ).baseChange L).underlyingUnit hu
    rw [map_mul, map_mul, map_inv] at heq
    exact isConj_iff.mpr ⟨_, heq⟩
  apply Langlands.isConj_of_isConj_tensorProduct (k := F) (L := L)
  change IsConj (extendUnit L x) (extendUnit L y)
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using e.symm.toMonoidHom.map_isConj h

omit [IsScalarTower E K A] in
theorem isConj_away (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents) :
    IsConj (extendUnit (F := ℚ) Af a₀) aw :=
  VirtualAway.isConj_of_adelic _ _ (t.conjugate_all_places hreg) (t.conjugate_at hm)

/-- A unit of the away algebra carrying the rational entry to the away entry. -/
def awayConjugator (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents) :
    (Af ⊗[ℚ] A)ˣ :=
  (isConj_iff.mp (t.isConj_away hreg hm)).choose

omit [IsScalarTower E K A] in
theorem awayConjugator_mul (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents) :
    (t.awayConjugator hreg hm).val * (1 ⊗ₜ[ℚ] (a₀).val) = (aw).val * (t.awayConjugator hreg hm).val := by
  exact congrArg Units.val ((eq_mul_inv_iff_mul_eq).mp (isConj_iff.mp (t.isConj_away hreg hm)).choose_spec.symm).symm

end KottwitzTriple

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}

open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "pt" => Over.mk (traitAwayPoint v).hom

/-- The unpolarized frame for the away entry, retaining the transported
right action of the whole commutant. -/
theorem VirtualReference.tate_match (Z : VirtualReference C P v r hAway t.rational)
    (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
    let map := fun f : End0 Z.X.abelian =>
      Tate.rationalHomMap pt (fun m => m.Coprime p) f.asHom
    let w := t.awayConjugator hreg hm
    ∃ η : (Af ⊗[ℚ] A) ≃ₗ[Af] Tate.RationalAway Z.X.abelian pt p,
      (∀ a x, map (Z.X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) ∧
      (∀ x, map Z.X.frobenius (η x) = η (x * (t.away.val.1 : Af ⊗[ℚ] A))) ∧
      ∀ b : D.similitudeSubfield t.rational, ∀ x,
        map (Z.ρ b) (η x) = η (x * (w.val * (1 ⊗ₜ[ℚ] (b : A)) * w.inv)) := by
  intro map w
  obtain ⟨η, ha, hρ⟩ := Z.tate
  refine ⟨(w.mulRightLinearEquiv Af).trans η, ?_, ?_, ?_⟩
  · intro a x
    simp only [LinearEquiv.trans_apply, Units.mulRightLinearEquiv_apply, map, ha, mul_assoc]
  · intro x
    rw [← Z.generator]
    change map (Z.ρ ⟨(a₀).val, Algebra.self_mem_adjoin_singleton _ _⟩) (η (x * w.val)) = η (x * (aw).val * w.val)
    unfold map
    rw [hρ, mul_assoc, mul_assoc]
    exact congrArg (fun y => η (x * y)) (t.awayConjugator_mul hreg hm)
  · intro b x
    simp only [LinearEquiv.trans_apply, Units.mulRightLinearEquiv_apply, map, hρ, mul_assoc,
      Units.inv_val, mul_one]

end Langlands.Shimura.PEL.KottwitzPointCount
