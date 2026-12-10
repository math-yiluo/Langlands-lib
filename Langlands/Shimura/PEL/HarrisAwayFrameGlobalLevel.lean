import Langlands.Shimura.PEL.HarrisAwayFrameCongruence
import Langlands.Shimura.PEL.HarrisIntegralLevelSectionsPoint

/-! # Away levels of `ℓ`-adic frames reducing to global torsion sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.GroupScheme.Tate.AwayPlace (awayIntegralImage tateEval)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ}

local notation "R" => Global.PrimeToFiniteAdeles p

variable [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P s)
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- The value at a geometric point of a torsion section over the whole base. -/
abbrev levelAt (a : HarrisGeometricPoint S) (k : ℕ)
    (σ : GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) k) :
    GroupScheme.Tate.Level X.abelian.toGrp (Over.mk a.hom) k :=
  GroupScheme.Tate.levelRestrict X.abelian.toGrp
    (Over.homMk a.hom (by simp) : Over.mk a.hom ⟶ Over.mk (𝟙 S)) k σ

/-- Transport of the level-`ℓ ^ N` coordinate of an integral `ℓ`-adic vector whose coordinate is
the value of a torsion section over the whole base is the value of the same section at the
target point. -/
theorem evaluation_transport_of_levelAt (v : PrimeToFinitePlace p) (N : ℕ)
    {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v))
    (σ : GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v : ℕ) ^ N))
    (hz : Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v) N z =
      X.levelAt a _ σ) :
    Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v) N
        (Tate.PrimeAdic.transport torsionFiniteEtale X.abelian (placePrime p v)
          (placePrime_pow_isUnit s v) c z) = X.levelAt a' _ σ := by
  rw [show Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v) N
      (Tate.PrimeAdic.transport torsionFiniteEtale X.abelian (placePrime p v)
        (placePrime_pow_isUnit s v) c z) =
      Tate.levelTransport torsionFiniteEtale X.abelian ((placePrime p v : ℕ) ^ N)
        (pow_pos (placePrime p v).prop.pos N) (placePrime_pow_isUnit s v N) c
        (Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v) N z) from rfl, hz]
  exact HarrisPolarizedWeilLevel.levelTransport_levelRestrict_global torsionFiniteEtale
    X.abelian ⟨(placePrime p v : ℕ) ^ N, pow_pos (placePrime p v).prop.pos N, trivial⟩
    (placePrime_pow_isUnit s v N) c σ

variable [QuasiSeparatedSpace S] [FiniteDimensional ℚ A] [Nontrivial A]
    (pol : X.abelian ⟶ X.dualWitness.dual P) (hX : X.polarization = homToHomP p pol)
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat]
    (integral : ∀ a v x, (frame a v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))

/-- Congruence modulo `ℓ₀ ^ N` of the assembled away frames after transport, where `ℓ₀` is the
prime below a retained place `v₀`, when the `ℓ₀`-adic frames reduce to torsion sections over the
whole base: `σ` assigns to each vector `y` of the `ℤ_ℓ₀`-span of `Lat` a level-`ℓ₀ ^ N` torsion
section over `S`, and at every geometric point `a` the frame value at `y` has an integral lift
whose level-`ℓ₀ ^ N` coordinate is the value of `σ y` at `a`. -/
theorem awayFrameOfGeometric_congr_of_levelAt (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (σ : Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat →
      GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hlev : ∀ (a : HarrisGeometricPoint S) (y : Algebra.PadicLattice.padicSpan
        (placePrime p v₀ : ℕ) (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat),
      ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 y ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
            X.levelAt a _ (σ y))
    {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    ∀ x ∈ awayIntegralSource p Lat, ∃ t ∈ awayIntegralImage X.abelian.toGrp (Over.mk a'.hom) p,
      X.awayPath c ((X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
          (integral a) hint hpol hiso).1 x) -
        (X.awayFrameOfGeometric hAway compatibility a' pol hX (frame a') Lat (integral a') hint
          hpol hiso).1 x = ((placePrime p v₀ : ℕ) ^ N) • t :=
  X.awayFrameOfGeometric_congr_of_evaluation hAway compatibility pol hX frame Lat integral hint
    hpol hiso v₀ N c fun y hy => by
      obtain ⟨z, hz, hez⟩ := hlev a ⟨y, hy⟩
      obtain ⟨z', hz', hez'⟩ := hlev a' ⟨y, hy⟩
      exact ⟨z, z', hz, hz', (X.evaluation_transport_of_levelAt v₀ N c z _ hez).trans hez'.symm⟩

variable [IsLocallyNoetherian S]

/-- **The away level of `ℓ`-adic frames reducing to torsion sections over the base.** Let `ℓ₀`
be the prime below a retained place `v₀` and let `U` be the tame level of the points whose right
multiplication preserves the integral away source of a full lattice `Lat` and is congruent to
the identity on it modulo `ℓ₀ ^ N`. Choose at every geometric point `ℓ`-adic frames at all
retained places, each integral for `Lat`. Let `σ` assign to each vector of the `ℤ_ℓ₀`-span of
`Lat` a level-`ℓ₀ ^ N` torsion section over `S`, and assume that at every geometric point the
`ℓ₀`-adic frame value at each such vector has an integral lift whose level-`ℓ₀ ^ N` coordinate is
the value of the corresponding section. Then the `U`-orbits of the assembled away frames form an
away level structure. -/
def awayLevelOfLevelAt (U : TameLevel D p) (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p Lat ↔
          x ∈ awayIntegralSource p Lat) ∧
        ∀ x ∈ awayIntegralSource p Lat, ∃ y ∈ awayIntegralSource p Lat,
          x * (g.unop.val.1 : R ⊗[ℚ] A) - x = ((placePrime p v₀ : ℕ) ^ N) • y)
    (σ : Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat →
      GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hlev : ∀ (a : HarrisGeometricPoint S) (y : Algebra.PadicLattice.padicSpan
        (placePrime p v₀ : ℕ) (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat),
      ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 y ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
            X.levelAt a _ (σ y)) :
    X.AwayLevel hAway compatibility U :=
  X.awayLevelOfGeometric hAway compatibility U Lat ((placePrime p v₀ : ℕ) ^ N) hU pol hX frame
    integral hint hpol hiso fun c =>
      X.awayFrameOfGeometric_congr_of_levelAt hAway compatibility pol hX frame Lat integral hint
        hpol hiso v₀ N σ hlev c

@[simp] theorem awayLevelOfLevelAt_orbit (U : TameLevel D p) (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p Lat ↔
          x ∈ awayIntegralSource p Lat) ∧
        ∀ x ∈ awayIntegralSource p Lat, ∃ y ∈ awayIntegralSource p Lat,
          x * (g.unop.val.1 : R ⊗[ℚ] A) - x = ((placePrime p v₀ : ℕ) ^ N) • y)
    (σ : Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat →
      GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hlev : ∀ (a : HarrisGeometricPoint S) (y : Algebra.PadicLattice.padicSpan
        (placePrime p v₀ : ℕ) (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat),
      ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 y ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
            X.levelAt a _ (σ y))
    (a : HarrisGeometricPoint S) :
    (X.awayLevelOfLevelAt hAway compatibility pol hX frame Lat integral hint hpol hiso U v₀ N hU
        σ hlev).orbit a =
      TameOrbit.mk U (fun x => (X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
        (integral a) hint hpol hiso).1 x) := rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
