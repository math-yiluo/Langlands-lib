import Langlands.Shimura.PEL.HarrisAwayFrameCongruence
import Langlands.Shimura.PEL.HarrisAwayFrameIntegralRestriction
import Langlands.Shimura.PEL.HarrisAwayFrameTwistNormalization
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFullLevelLiftLocus
import Langlands.AbelianScheme.PrimeToPIsogenyConstantDegree
import Langlands.AbelianScheme.Tate.RestrictedProductProof

/-! # Integral away frames assembled from integral `ℓ`-adic frames -/

open CategoryTheory AlgebraicGeometry Filter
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
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} {pol : X.abelian ⟶ X.dualWitness.dual P}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)

omit [Dat.ReferenceLattice] [QuasiSeparatedSpace S] in
/-- A polarization of degree `d²` with `d > 0` over a locally Noetherian base is a
prime-to-`ℓ` quasi-isogeny at all but finitely many retained places. -/
theorem eventually_isPrimeToPQuasiIsogeny_of_hasDegreeSquare [IsLocallyNoetherian S]
    (hpol : X.dualWitness.IsPolarization P pol) {d : ℕ} (hd : 0 < d)
    (hdeg : HasDegreeSquare pol d) :
    ∀ᶠ v : PrimeToFinitePlace p in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol) := by
  let f : PrimeToFinitePlace p → ℕ := fun v => (placePrime p v : ℕ)
  have hf : Function.Injective f := Subtype.val_injective.comp (placePrime_injective p)
  have hfin : (f ⁻¹' (Finset.range (d + 1) : Set ℕ)).Finite :=
    (Finset.range (d + 1)).finite_toSet.preimage hf.injOn
  refine eventually_cofinite.mpr (hfin.subset fun v hv => ?_)
  simp only [Set.mem_preimage, Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  apply hv
  have hndvd : ¬ (placePrime p v : ℕ) ∣ d := fun hdvd => hlt (Nat.lt_succ_of_le (Nat.le_of_dvd hd hdvd))
  have hcop : (d ^ 2).Coprime (placePrime p v : ℕ) :=
    (((placePrime p v).prop.coprime_iff_not_dvd).mpr hndvd).symm.pow_left 2
  exact isPrimeToPQuasiIsogeny_of_hasConstantDegree hpol.1 hdeg hcop

variable [FiniteDimensional ℚ A] [Nontrivial A]

/-- The away frame assembled from `ℓ`-adic frames integral for the reference lattice has the
integral away Tate module as its lattice. -/
theorem awayFrameOfGeometric_mem_lattice_iff (hX : X.polarization = homToHomP p pol)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (integral : ∀ v x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Dat.referenceLattice)
    (hint : ∀ x ∈ Dat.referenceLattice, ∀ y ∈ Dat.referenceLattice,
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (w : X.AwayTate a) :
    w ∈ (X.awayFrameOfGeometric hAway compatibility a pol hX frame Dat.referenceLattice integral
        hint hpol hiso).lattice ↔
      ∃ x : Tate.AwayAt X.abelian a.hom p,
        GroupScheme.Tate.toRational X.abelian.toGrp (Over.mk a.hom) Away x = w := by
  set η := X.awayFrameOfGeometric hAway compatibility a pol hX frame Dat.referenceLattice
    integral hint hpol hiso with hη
  obtain ⟨y, rfl⟩ := η.1.surjective w
  rw [AwayFrame.apply_mem_lattice_iff,
    HarrisKottwitzPrimeLocalDatum.mem_awayReferenceLattice_iff_mem_awayIntegralSource, hη,
    ← X.awayFrameOfGeometric_mem_iff hAway compatibility a pol hX frame _ integral hint hpol hiso,
    GroupScheme.Tate.AwayPlace.mem_awayIntegralImage_iff_exists]

/-- **Integrality of the assembled away frame.** Over a connected locally Noetherian base, the
away frame assembled from `ℓ`-adic frames integral for the reference lattice is integral, when
the tuple's polarization is the image of an actual polarization of degree `d²` and `d` is a
normalized degree index of the datum. -/
theorem awayFrameOfGeometric_isIntegral [IsLocallyNoetherian S] [ConnectedSpace S]
    (hX : X.polarization = homToHomP p pol)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (integral : ∀ v x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Dat.referenceLattice)
    (hint : ∀ x ∈ Dat.referenceLattice, ∀ y ∈ Dat.referenceLattice,
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    {d : ℕ} (hd : 0 < d) (hdeg : HasDegreeSquare pol d)
    (hidx : Dat.IsNormalizedDegreeIndex P hAway compatibility d) :
    (X.awayFrameOfGeometric hAway compatibility a pol hX frame Dat.referenceLattice integral
      hint hpol hiso).IsIntegral :=
  AwayFrame.isIntegral_of_hasDegreeSquare _
    (awayFrameOfGeometric_mem_lattice_iff hX frame integral hint hpol hiso) hX hpol hd hdeg hidx

/-- **Lifting the full level.** If the assembled away frame is integral and its `ℓ₀`-adic frame
at a retained place `v₀` reduces at level `ℓ₀ ^ N` to the sections of an ordered full level `F`
at the reference basis vectors, then the away frame lifts `F`. -/
theorem awayFrameOfGeometric_liftsFullLevel (hX : X.polarization = homToHomP p pol)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (integral : ∀ v x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Dat.referenceLattice)
    (hint : ∀ x ∈ Dat.referenceLattice, ∀ y ∈ Dat.referenceLattice,
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (hη : (X.awayFrameOfGeometric hAway compatibility a pol hX frame Dat.referenceLattice
      integral hint hpol hiso).IsIntegral)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (F : FullLevel X.abelian g ((placePrime p v₀ : ℕ) ^ N))
    (hred : (frame v₀).ReducesTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) F.sections) :
    (X.awayFrameOfGeometric hAway compatibility a pol hX frame Dat.referenceLattice integral
      hint hpol hiso).LiftsFullLevel ⟨(placePrime p v₀ : ℕ) ^ N,
        pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩ F := by
  set η := X.awayFrameOfGeometric hAway compatibility a pol hX frame Dat.referenceLattice
    integral hint hpol hiso with hηdef
  refine ⟨hη, fun i => ?_⟩
  rw [HarrisKottwitzPrimeLocalDatum.orderedAwayReferenceResidueCoordinates_symm_single]
  obtain ⟨z', hz'₁, hz'₂⟩ := hred i
  let M := η.integralRealization hη
  let i₀ := (finCongr Dat.referenceLattice_finrank).symm i
  let x : Dat.awayReferenceLattice := ⟨Dat.referenceAwayBasis i₀,
    (Dat.mem_awayReferenceLattice_iff _).mpr fun l => by
      classical
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact (R₀).one_mem
      · exact (R₀).zero_mem⟩
  let z := M.referenceLatticeEquiv x
  have hz : GroupScheme.Tate.toRational X.abelian.toGrp (Over.mk a.hom) Away z = η.1 x :=
    η.integralRealization_referenceLatticeEquiv hη x
  have hx : (x : R ⊗[ℚ] A) = (1 : R) ⊗ₜ[ℚ] (Module.finBasis ℤ Dat.referenceLattice i₀ : A) :=
    Dat.referenceAwayBasis_apply i₀
  have key : Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀ : ℕ)
      (GroupScheme.Tate.PrimeComparison.awayToPrime X.abelian.toGrp (Over.mk a.hom)
        (placePrime p v₀ : ℕ) p (coprime_placePrime p v₀) z) =
      (frame v₀).1 ((1 : ℚ_[(placePrime p v₀ : ℕ)]) ⊗ₜ[ℚ]
        (Module.finBasis ℤ Dat.referenceLattice i₀ : A)) := by
    refine (GroupScheme.Tate.PrimeComparison.rationalToPrime_toRational X.abelian.toGrp
      (Over.mk a.hom) Away (placePrime p v₀ : ℕ) _ z).symm.trans ?_
    rw [hz]
    change GroupScheme.Tate.AwayPlace.tateEval X.abelian.toGrp (Over.mk a.hom) p v₀ (η.1 x) = _
    rw [hηdef, X.tateEval_awayFrameOfGeometric hAway compatibility a pol hX frame _ integral hint
      hpol hiso v₀ x, hx]
    congr 1
    rw [padicEvalTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  have hzz : GroupScheme.Tate.PrimeComparison.awayToPrime X.abelian.toGrp (Over.mk a.hom)
      (placePrime p v₀ : ℕ) p (coprime_placePrime p v₀) z = z' :=
    GroupScheme.Tate.PrimeAdic.toRational_injective X.abelian.toGrp (Over.mk a.hom) _
      (key.trans hz'₁.symm)
  have h₂ : Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀ : ℕ) N
      (GroupScheme.Tate.PrimeComparison.awayToPrime X.abelian.toGrp (Over.mk a.hom)
        (placePrime p v₀ : ℕ) p (coprime_placePrime p v₀) z) =
      GroupScheme.Tate.levelRestrict X.abelian.toGrp
        (Over.homMk a.hom (by simp) : Over.mk a.hom ⟶ Over.mk (𝟙 S))
        ((placePrime p v₀ : ℕ) ^ N) (F.sections i) := by
    rw [hzz]
    exact hz'₂
  exact h₂.symm

omit [FiniteDimensional ℚ A] [Nontrivial A] in
/-- A family of `ℓ`-adic Weil frames at all retained places, chosen integral for the reference
lattice, and at `v₀` chosen moreover to reduce at level `ℓ₀ ^ N` to the sections `w` at the
reference basis vectors. -/
def integralPrimeFrames
    (hframe : ∀ v : PrimeToFinitePlace p,
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
        X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility (placePrime p v : ℕ)
        (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)
        Dat.referenceLattice a)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (w : Fin (2 * g) →
      GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hred : HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) A X.rationalAction A
      (D.harrisHodgePELForm C) Dat.referenceLattice N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) w a)
    (v : PrimeToFinitePlace p) :
    PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C) := by
  classical
  exact Function.update (fun v => (hframe v).choose) v₀ hred.choose v

omit [FiniteDimensional ℚ A] [Nontrivial A] in
/-- The chosen frame at `v₀` is integral for the reference lattice and reduces to `w`. -/
theorem integralPrimeFrames_self
    (hframe : ∀ v : PrimeToFinitePlace p,
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
        X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility (placePrime p v : ℕ)
        (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)
        Dat.referenceLattice a)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (w : Fin (2 * g) →
      GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hred : HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) A X.rationalAction A
      (D.harrisHodgePELForm C) Dat.referenceLattice N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) w a) :
    (integralPrimeFrames hframe v₀ N w hred v₀).IsIntegralFor P.preservation P.composition
        P.unitCoherence P.associativity P.comparison P.symmetry P.stability
        X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
        X.dualWitness.evaluation compatibility (placePrime p v₀ : ℕ) (Rationalization.ofHom pol)
        Dat.referenceLattice ∧
      (integralPrimeFrames hframe v₀ N w hred v₀).ReducesTo P.preservation P.composition
        P.unitCoherence P.associativity P.comparison P.symmetry P.stability
        X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
        X.dualWitness.evaluation compatibility (placePrime p v₀ : ℕ) (Rationalization.ofHom pol)
        N (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
          ((finCongr Dat.referenceLattice_finrank).symm i) : A)) w := by
  classical
  have h₀ : integralPrimeFrames hframe v₀ N w hred v₀ = hred.choose := by
    unfold integralPrimeFrames
    exact Function.update_self _ _ _
  rw [h₀]
  exact hred.choose_spec

omit [FiniteDimensional ℚ A] [Nontrivial A] in
/-- Every chosen frame is integral for the reference lattice. -/
theorem integralPrimeFrames_isIntegralFor
    (hframe : ∀ v : PrimeToFinitePlace p,
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
        X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility (placePrime p v : ℕ)
        (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)
        Dat.referenceLattice a)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (w : Fin (2 * g) →
      GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hred : HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) A X.rationalAction A
      (D.harrisHodgePELForm C) Dat.referenceLattice N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) w a)
    (v : PrimeToFinitePlace p) :
    (integralPrimeFrames hframe v₀ N w hred v).IsIntegralFor P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (placePrime p v : ℕ) (Rationalization.ofHom pol)
      Dat.referenceLattice := by
  classical
  by_cases hv : v = v₀
  · subst hv
    exact (integralPrimeFrames_self hframe v N w hred).1
  · have h₀ : integralPrimeFrames hframe v₀ N w hred v = (hframe v).choose := by
      unfold integralPrimeFrames
      exact Function.update_of_ne hv _ _
    rw [h₀]
    exact (hframe v).choose_spec

/-- **Integral lifts from integral `ℓ`-adic frames.** Over a connected locally Noetherian base,
let the tuple's polarization be the image of an actual polarization `pol` of degree `d²`, where
`d` is a normalized degree index of the datum, and let the Hodge PEL form be integral on the
reference lattice. If at a geometric point there is, at every retained place, an `ℓ`-adic Weil
frame integral for the reference lattice, and at the retained place `v₀` one that moreover
reduces at level `ℓ₀ ^ N` to the sections of an ordered full level `F` at the reference basis
vectors, then `F` has an integral lift at that point. -/
theorem hasIntegralFullLevelLift_of_hasIntegralPrimeFrame [IsLocallyNoetherian S]
    [ConnectedSpace S] (hX : X.polarization = homToHomP p pol)
    (hpol : X.dualWitness.IsPolarization P pol) {d : ℕ} (hd : 0 < d)
    (hdeg : HasDegreeSquare pol d) (hidx : Dat.IsNormalizedDegreeIndex P hAway compatibility d)
    (hint : ∀ x ∈ Dat.referenceLattice, ∀ y ∈ Dat.referenceLattice,
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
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
  classical
  let frame := integralPrimeFrames hframe v₀ N F.sections hred
  have integral : ∀ v x, (frame v).1 x ∈
      GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Dat.referenceLattice :=
    fun v => integralPrimeFrames_isIntegralFor hframe v₀ N F.sections hred v
  have hiso := eventually_isPrimeToPQuasiIsogeny_of_hasDegreeSquare hpol hd hdeg
  have hη := awayFrameOfGeometric_isIntegral hX frame integral hint hpol hiso hd hdeg hidx
  exact ⟨_, awayFrameOfGeometric_liftsFullLevel hX frame integral hint hpol hiso hη v₀ N F
    (integralPrimeFrames_self hframe v₀ N F.sections hred).2⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
