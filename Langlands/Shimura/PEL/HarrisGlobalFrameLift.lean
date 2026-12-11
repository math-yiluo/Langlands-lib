import Langlands.Shimura.PEL.HarrisAwayFrameIntegralLift
import Langlands.Shimura.PEL.PrimeWeilFrameBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzTameInvariantPolarization
import Langlands.Shimura.PEL.HarrisAuxiliaryPrimeFrames
import Langlands.Shimura.PEL.HarrisIntegralRosatiCompatibility

/-! # Integral full-level lifts at a point, and integral frames at auxiliary primes -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.GroupScheme.Tate (Index)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime]
    {Dat : HarrisKottwitzPrimeLocalDatum D C p} [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}

local notation "g" => (Module.finrank ℚ E * n ^ 2)

/-- **Integral full-level lifts from integral `ℓ`-adic frames at one geometric point.** Over a
locally Noetherian base, let `pol` be an actual polarization of degree `d²` with `d > 0` whose
`p`-localization is the polarization of the tuple, with `d` a normalized degree index of the
datum. If at a geometric point `a` there is, at every retained place, an integral prime-adic
Weil frame for the reference lattice, and at the place `v₀` one that reduces at level
`ℓ₀ ^ N` to the sections of an ordered full level `F` at the reference basis vectors, then `F`
has an integral lift at `a`. -/
theorem hasIntegralFullLevelLift_of_hasIntegralPrimeFrame_at [FiniteDimensional ℚ A]
    [Nontrivial A] {pol : X.abelian ⟶ X.dualWitness.dual P}
    (hX : X.polarization = homToHomP p pol)
    (hpol : X.dualWitness.IsPolarization P pol) {d : ℕ} (hd : 0 < d)
    (hdeg : HasDegreeSquare pol d) (hidx : Dat.IsNormalizedDegreeIndex P hAway compatibility d)
    (hint : ∀ x ∈ Dat.referenceLattice, ∀ y ∈ Dat.referenceLattice,
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (a : HarrisGeometricPoint S)
    (hframe : ∀ v : PrimeToFinitePlace p,
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
        X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility (placePrime p v : ℕ)
        (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)
        Dat.referenceLattice a)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (F : FullLevel X.abelian g ((placePrime p v₀ : ℕ) ^ N))
    (hred : HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) A X.rationalAction A
      (D.harrisHodgePELForm C) Dat.referenceLattice N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) F.sections a) :
    X.HasIntegralFullLevelLift hAway compatibility ⟨(placePrime p v₀ : ℕ) ^ N,
      pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩ F a := by
  let b := a.hom
  let a₀ : HarrisGeometricPoint (Spec (.of a.Ω)) := ⟨a.Ω, 𝟙 _⟩
  have hpoint : a₀.comp b = a := by
    cases a
    simp [a₀, b, HarrisGeometricPoint.comp]
  let V := X.dualWitness
  let V' := V.pullback P b
  let X' := X.pullbackOver b rfl
  let pol' : X'.abelian ⟶ X'.dualWitness.dual P := V.pullbackMap P b V' pol
  have hX' : X'.polarization = homToHomP p pol' := by
    change V.pullbackPMap P p b V' X.polarization = _
    rw [hX]
    exact V.pullbackPMap_tmul P p b V' 1 pol
  have hpol' : X'.dualWitness.IsPolarization P pol' :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S _ b X.abelian
      V.hasDual V.geometry V.inverseBundle V.evaluation
      V'.hasDual V'.geometry V'.inverseBundle V'.evaluation pol hpol
  have hdeg' : HasDegreeSquare pol' d :=
    HasDegreeSquare.post_iso (hpol.1.baseChange b) (HasDegreeSquare.baseChange hpol.1 hdeg b)
      (V.baseChangeIso P b V')
  have hframe' : ∀ v : PrimeToFinitePlace p,
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X'.dualWitness.hasDual X'.dualWitness.geometry
        X'.dualWitness.inverseBundle X'.dualWitness.evaluation compatibility
        (placePrime p v : ℕ) (Rationalization.ofHom pol') A X'.rationalAction A
        (D.harrisHodgePELForm C) Dat.referenceLattice a₀ := by
    intro v
    rw [X.rationalAction_pullbackOver b rfl]
    refine (hasIntegralPrimeFrame_baseChange_iff P V b V' compatibility
      (placePrime p v : ℕ) pol A X.rationalAction A (D.harrisHodgePELForm C)
      Dat.referenceLattice a₀).mpr ?_
    rw [hpoint]
    exact hframe v
  have hred' : HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X'.dualWitness.hasDual
      X'.dualWitness.geometry X'.dualWitness.inverseBundle X'.dualWitness.evaluation
      compatibility (placePrime p v₀ : ℕ) (Rationalization.ofHom pol') A X'.rationalAction A
      (D.harrisHodgePELForm C) Dat.referenceLattice N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) (F.pullback b).sections a₀ := by
    rw [X.rationalAction_pullbackOver b rfl]
    refine (hasIntegralPrimeFrameReducingTo_baseChange_iff P V b V' compatibility
      (placePrime p v₀ : ℕ) pol A X.rationalAction A (D.harrisHodgePELForm C)
      Dat.referenceLattice N _ F.sections a₀).mpr ?_
    rw [hpoint]
    exact hred
  have hlift : X'.HasIntegralFullLevelLift hAway compatibility ⟨(placePrime p v₀ : ℕ) ^ N,
      pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩
      (F.pullback b) a₀ :=
    hasIntegralFullLevelLift_of_hasIntegralPrimeFrame hX' hpol' hd hdeg' hidx hint hframe' v₀ N
      (F.pullback b) hred'
  have hfinal := (X.hasIntegralFullLevelLift_pullbackOver_iff hAway compatibility
    ⟨(placePrime p v₀ : ℕ) ^ N, pow_pos (placePrime p v₀).prop.pos N,
      (coprime_placePrime p v₀).pow_left N⟩ F b rfl a₀).mp hlift
  rw [hpoint] at hfinal
  exact hfinal

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (P : Prerequisites.{0}) {S : Scheme.{0}} [IsLocallyNoetherian S]

local notation "𝔒" => D.harrisHodgePELIntegralOrder C
local notation "g" => (Module.finrank ℚ E * n ^ 2)

/-- **Integral frames at auxiliary primes for an actual Harris action.** Let `X` be a polarized
datum of relative dimension `[E : ℚ] n²` and polarization degree `d²` over a locally Noetherian
base, with an action `α` of the Harris order satisfying the Rosati condition for the
polarization. At a prime `ℓ` satisfying `IsAuxiliaryFramePrime`, not dividing `d` and
invertible on the base, every geometric point carries an `ℓ`-adic Weil frame for the rational
Harris action whose preimage of the integral `ℓ`-adic Tate image is the `ℤ_[ℓ]`-span of the
global integral lattice. -/
def auxiliaryDatumPrimeFrame {d m : ℕ} (X : Datum P S g d m)
    (α : 𝔒 →+* CategoryTheory.End X.abelian)
    (hrosati : ∀ x : 𝔒, (α (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ X.polarization =
      X.polarization ≫ X.dualWitness.map P X.dualWitness (α x).asHom)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (ℓ : ℕ) [Fact ℓ.Prime] (hgood : IsAuxiliaryFramePrime D C ℓ) (hℓd : ¬ ℓ ∣ d)
    (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) (a : HarrisGeometricPoint S) :
    {ξ : PrimeWeilHom0Frame ℓ P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
        X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility (Over.mk a.hom)
        (Rationalization.ofHom X.polarization) A (D.harrisHodgePELRationalAction C X.abelian α)
        A (D.harrisHodgePELForm C) //
      ∀ x, ξ.1 x ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) ℓ ↔
        x ∈ Algebra.PadicLattice.padicSpan ℓ (TensorProduct.mk ℚ ℚ_[ℓ] A 1)
          (D.harrisHodgePELIntegralLattice C)} :=
  letI : IsCMField K := IsCMField.ofCMExtension E K
  have hcop : (d ^ 2).Coprime ℓ :=
    (((Fact.out : ℓ.Prime).coprime_iff_not_dvd).mpr hℓd).symm.pow_left 2
  have hiso : IsPrimeToPQuasiIsogeny ℓ (homToHomP ℓ X.polarization) :=
    isPrimeToPQuasiIsogeny_of_hasConstantDegree X.polarized.1 X.degree hcop
  have hcompat : letI := auxiliaryStarRing D C
      IsInvolutionCompatible P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual
        (X.dualWitness.additivity P X.dualWitness) X.dualWitness.inverseBundle
        X.dualWitness.evaluation X.dualWitness.geometry
        (D.harrisHodgePELRationalAction C X.abelian α).toRingHom
        (Rationalization.ofHom X.polarization) := by
    let _ := auxiliaryStarRing D C
    refine rationalAction_involutionCompatible_of_integralBasis D C
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.abelian X.dualWitness.hasDual (X.dualWitness.additivity P X.dualWitness)
      X.dualWitness.inverseBundle X.dualWitness.evaluation X.dualWitness.geometry α
      X.polarization ?_
    intro k
    have h := hrosati (D.harrisHodgePELIntegralInvolution C (D.harrisHodgePELIntegralBasis C k))
    have hinv : D.harrisHodgePELIntegralInvolution C
        (D.harrisHodgePELIntegralInvolution C (D.harrisHodgePELIntegralBasis C k)) =
        D.harrisHodgePELIntegralBasis C k :=
      (D.harrisHodgePELIntegralInvolution C).involutive _
    rw [hinv] at h
    exact h
  have horder : ∀ x ∈ D.harrisHodgePELIntegralOrder C, ∃ f : EndP ℓ X.abelian,
      D.harrisHodgePELRationalAction C X.abelian α x = endPToEnd0 ℓ X.abelian f := by
    intro x hx
    refine ⟨endToEndP ℓ X.abelian (α ⟨x, hx⟩), ?_⟩
    rw [endPToEnd0_endToEndP]
    exact D.harrisHodgePELRationalAction_coe C X.abelian α ⟨x, hx⟩
  auxiliaryPrimeFrame D C P X.dualWitness (D.harrisHodgePELRationalAction C X.abelian α)
    X.polarization compatibility a.hom hgood X.polarized hiso hcompat horder X.dimension hℓ

/-- At an auxiliary prime not dividing the polarization degree and invertible on the base, a
polarized datum with a Rosati-compatible action of the Harris order has, at every geometric
point, an `ℓ`-adic Weil frame integral for the global integral lattice. -/
theorem hasIntegralPrimeFrame_of_isAuxiliaryFramePrime {d m : ℕ} (X : Datum P S g d m)
    (α : 𝔒 →+* CategoryTheory.End X.abelian)
    (hrosati : ∀ x : 𝔒, (α (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ X.polarization =
      X.polarization ≫ X.dualWitness.map P X.dualWitness (α x).asHom)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (ℓ : ℕ) [Fact ℓ.Prime] (hgood : IsAuxiliaryFramePrime D C ℓ) (hℓd : ¬ ℓ ∣ d)
    (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) (a : HarrisGeometricPoint S) :
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
      X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility ℓ
      (Rationalization.ofHom X.polarization) A (D.harrisHodgePELRationalAction C X.abelian α) A
      (D.harrisHodgePELForm C) (D.harrisHodgePELIntegralLattice C) a :=
  let ξ := D.auxiliaryDatumPrimeFrame C P X α hrosati compatibility ℓ hgood hℓd hℓ a
  ⟨ξ.1, ξ.2⟩

/-- **Integral frames at all invertible primes.** Suppose a polarized datum with a
Rosati-compatible action of the Harris order has, at every geometric point, integral
`ℓ`-adic Weil frames for the global integral lattice at the primes of a finite set `T'`, and
every prime outside `T'` satisfies `IsAuxiliaryFramePrime` and does not divide the
polarization degree `d`. Then at every prime invertible on the base, every geometric point
carries an integral `ℓ`-adic Weil frame. -/
theorem hasIntegralPrimeFrame_of_forall_mem {d m : ℕ} (X : Datum P S g d m)
    (α : 𝔒 →+* CategoryTheory.End X.abelian)
    (hrosati : ∀ x : 𝔒, (α (D.harrisHodgePELIntegralInvolution C x)).asHom ≫ X.polarization =
      X.polarization ≫ X.dualWitness.map P X.dualWitness (α x).asHom)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (T' : Finset Nat.Primes)
    (hframe : ∀ ℓ ∈ T', ∀ a : HarrisGeometricPoint S,
      haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
        X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility ℓ
        (Rationalization.ofHom X.polarization) A (D.harrisHodgePELRationalAction C X.abelian α) A
        (D.harrisHodgePELForm C) (D.harrisHodgePELIntegralLattice C) a)
    (hT' : ∀ ℓ : Nat.Primes, ℓ ∉ T' →
      haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
      IsAuxiliaryFramePrime D C ℓ ∧ ¬ (ℓ : ℕ) ∣ d)
    (ℓ : Nat.Primes) (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) (a : HarrisGeometricPoint S) :
    haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
      X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility ℓ
      (Rationalization.ofHom X.polarization) A (D.harrisHodgePELRationalAction C X.abelian α) A
      (D.harrisHodgePELForm C) (D.harrisHodgePELIntegralLattice C) a := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  by_cases hmem : ℓ ∈ T'
  · exact hframe ℓ hmem a
  · obtain ⟨hgood, hd⟩ := hT' ℓ hmem
    exact D.hasIntegralPrimeFrame_of_isAuxiliaryFramePrime C P X α hrosati compatibility ℓ
      hgood hd hℓ a

end Langlands.Shimura.CentralSimpleUnitaryData
