import Langlands.Shimura.PEL.HarrisAwayFrameGeometric
import Langlands.Shimura.PEL.HarrisAwayFrameIntegralOrbit
import Langlands.AbelianScheme.Tate.PrimeTransport

/-! # Away frames of integral Harris tuples from `ℓ`-adic frames at geometric points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)} {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- Rational prime-adic transport along a finite étale path carries the integral image exactly
onto the integral image. -/
theorem rationalTransport_mem_integralImage_iff (e : fiberFunctor s hs ≅ fiberFunctor t ht)
    (y : Rational A (Over.mk s) p) :
    rationalTransport htor A p hu e y ∈
        GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk t) p ↔
      y ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk s) p := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨transport htor A p hu e.symm x, ?_⟩
    have hy : y = (rationalTransport htor A p hu e).symm (rationalTransport htor A p hu e y) :=
      ((rationalTransport htor A p hu e).symm_apply_apply y).symm
    rw [hy, ← hx]
    rfl
  · rintro ⟨x, rfl⟩
    exact ⟨transport htor A p hu e x, rfl⟩

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme.Tate.AwayPlace

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.AlgebraicGeometry.FiniteEtale
open GroupScheme.Tate (Index)
open Langlands.TateTwist.Divisibility (primePowerIndex)

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)} {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S) (p : ℕ)
  (hu : ∀ n : Index (fun n => Nat.Coprime n p), IsUnit (n.val : Γ(S, ⊤)))

/-- The `ℓ`-adic coordinates of the away rational transport are the prime-adic transports of
the `ℓ`-adic coordinates. -/
theorem tateEval_rationalAwayTransport (e : fiberFunctor s hs ≅ fiberFunctor t ht)
    (v : PrimeToFinitePlace p) (x : RationalAway A (Over.mk s) p) :
    GroupScheme.Tate.AwayPlace.tateEval A.toGrp (Over.mk t) p v
        (rationalAwayTransport htor A p hu e x) =
      PrimeAdic.rationalTransport htor A (placePrime p v)
        (fun n => hu (primePowerIndex (fun k => Nat.Coprime k p) (placePrime p v)
          (fun k => (coprime_placePrime p v).pow_left k) n)) e
        (GroupScheme.Tate.AwayPlace.tateEval A.toGrp (Over.mk s) p v x) :=
  PrimeComparison.rationalAwayToPrime_transport htor A (placePrime p v) p
    (coprime_placePrime p v) hu e x

/-- Away rational transport along a finite étale path carries the integral away image exactly
onto the integral away image. -/
theorem rationalAwayTransport_mem_awayIntegralImage_iff
    (e : fiberFunctor s hs ≅ fiberFunctor t ht) (x : RationalAway A (Over.mk s) p) :
    rationalAwayTransport htor A p hu e x ∈
        GroupScheme.Tate.AwayPlace.awayIntegralImage A.toGrp (Over.mk t) p ↔
      x ∈ GroupScheme.Tate.AwayPlace.awayIntegralImage A.toGrp (Over.mk s) p := by
  simp only [GroupScheme.Tate.AwayPlace.mem_awayIntegralImage]
  exact forall_congr' fun v => by
    rw [tateEval_rationalAwayTransport, PrimeAdic.rationalTransport_mem_integralImage_iff]

end Langlands.AbelianScheme.Tate.AwayPlace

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

section Point

variable [Fact p.Prime] {S : Scheme.{0}}

/-- Over a prime-local base, every prime below a retained place is nonzero at every geometric
point. -/
theorem placePrime_ne_zero (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p) :
    ((placePrime p v : ℕ) : a.Ω) ≠ 0 := by
  have hu := (awayIndex_isUnit s ⟨placePrime p v, (placePrime p v).prop.pos,
    coprime_placePrime p v⟩).map
      ((Scheme.ΓSpecIso (CommRingCat.of a.Ω)).hom.hom.comp a.hom.appTop.hom)
  rw [map_natCast] at hu
  exact hu.ne_zero

end Point

variable [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P s)
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- Transport along a finite étale path carries the integral away image at one geometric point
exactly onto the integral away image at the other. -/
theorem awayPath_mem_awayIntegralImage_iff {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (z : X.AwayTate a) :
    X.awayPath c z ∈ awayIntegralImage X.abelian.toGrp (Over.mk a'.hom) p ↔
      z ∈ awayIntegralImage X.abelian.toGrp (Over.mk a.hom) p :=
  Tate.AwayPlace.rationalAwayTransport_mem_awayIntegralImage_iff torsionFiniteEtale X.abelian p
    (awayIndex_isUnit s) c z

variable [QuasiSeparatedSpace S]

/-- An away Weil frame for an actual homomorphism `pol` to the dual, with source the Hodge PEL
form on `A`, is an away frame of the tuple when the tuple's polarization is the image of
`pol`. -/
def awayFrameOfWeilFrame (a : HarrisGeometricPoint S) (pol : X.abelian ⟶ X.dualWitness.dual P)
    (hX : X.polarization = homToHomP p pol)
    (f : AwayWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (Over.mk a.hom) (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)) :
    X.AwayFrame hAway compatibility a := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  refine ⟨f.1, ?_⟩
  have hlam : homPToHom0 p _ _ X.polarization = Rationalization.ofHom pol := by
    rw [hX, homPToHom0_homToHomP]
    rfl
  unfold awayWeil
  erw [hlam]
  exact f.2

@[simp] theorem awayFrameOfWeilFrame_apply (a : HarrisGeometricPoint S)
    (pol : X.abelian ⟶ X.dualWitness.dual P) (hX : X.polarization = homToHomP p pol)
    (f : AwayWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (Over.mk a.hom) (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C))
    (x : R ⊗[ℚ] A) :
    (X.awayFrameOfWeilFrame hAway compatibility a pol hX f).1 x = f.1 x := rfl

variable [FiniteDimensional ℚ A] [Nontrivial A]

/-- The away frame of the tuple at a geometric point assembled from `ℓ`-adic frames at all
retained places, each carrying the `ℤ_ℓ`-span of a full lattice `Lat` exactly onto the
integral `ℓ`-adic Tate module, when the tuple's polarization is the image of an actual
polarization `pol` that is a prime-to-`ℓ` quasi-isogeny at almost every place and the Hodge
PEL form is integral on `Lat`. -/
def awayFrameOfGeometric (a : HarrisGeometricPoint S) (pol : X.abelian ⟶ X.dualWitness.dual P)
    (hX : X.polarization = homToHomP p pol)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat]
    (integral : ∀ v x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol)) :
    X.AwayFrame hAway compatibility a :=
  X.awayFrameOfWeilFrame hAway compatibility a pol hX
    (AwayFrameFamily.geometricAwayFrame P X.dualWitness compatibility a.hom pol A
      X.rationalAction A (D.harrisHodgePELForm C) p (Fact.out : p.Prime).ne_zero hAway
      (placePrime_ne_zero s a) frame Lat (Eventually.of_forall integral)
      (D.harrisHodgePELForm_nondegenerate C)
      (D.harrisHodgePELForm_nondegenerate C).ne_zero hint hpol hiso)


/-- The `ℓ`-adic coordinates of the away frame assembled from `ℓ`-adic frames are the given
`ℓ`-adic frames. -/
theorem tateEval_awayFrameOfGeometric (a : HarrisGeometricPoint S) (pol : X.abelian ⟶ X.dualWitness.dual P)
    (hX : X.polarization = homToHomP p pol)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat]
    (integral : ∀ v x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (v : PrimeToFinitePlace p) (x : R ⊗[ℚ] A) :
    tateEval X.abelian.toGrp (Over.mk a.hom) p v
        ((X.awayFrameOfGeometric hAway compatibility a pol hX frame Lat integral hint hpol
          hiso).1 x) =
      (frame v).1 (padicEvalTensor p v x) :=
  AwayFrameFamily.tateEval_geometricAwayFrame P X.dualWitness compatibility a.hom pol A
    X.rationalAction A (D.harrisHodgePELForm C) p (Fact.out : p.Prime).ne_zero hAway
    (placePrime_ne_zero s a) frame Lat (Eventually.of_forall integral)
    (D.harrisHodgePELForm_nondegenerate C) (D.harrisHodgePELForm_nondegenerate C).ne_zero hint
    hpol hiso v x

/-- The away frame assembled from `ℓ`-adic frames that are integral at every retained place
carries the integral away source of the lattice exactly onto the integral away image. -/
theorem awayFrameOfGeometric_mem_iff (a : HarrisGeometricPoint S) (pol : X.abelian ⟶ X.dualWitness.dual P)
    (hX : X.polarization = homToHomP p pol)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat]
    (integral : ∀ v x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (x : R ⊗[ℚ] A) :
    (X.awayFrameOfGeometric hAway compatibility a pol hX frame Lat integral hint hpol hiso).1 x ∈
        awayIntegralImage X.abelian.toGrp (Over.mk a.hom) p ↔
      x ∈ awayIntegralSource p Lat :=
  GroupScheme.Tate.AwayPlace.mem_awayIntegralImage_iff_of_tateEval X.abelian.toGrp
    (Over.mk a.hom) p Lat _ (fun v y => (frame v).1 y)
    (X.tateEval_awayFrameOfGeometric hAway compatibility a pol hX frame Lat integral hint hpol
      hiso) integral x

variable [IsLocallyNoetherian S]

/-- **The away level of geometric `ℓ`-adic frames.** Let `U` be the tame level of the points
whose right multiplication preserves the integral away source of a full lattice `Lat` and is
congruent to the identity on it modulo `k`. Choose at every geometric point `ℓ`-adic frames at
all retained places, each integral for `Lat`, and assume that the assembled away frames are
congruent modulo `k` on the integral away source after transport along finite étale paths. Then
the `U`-orbits of the assembled away frames form an away level structure. -/
def awayLevelOfGeometric (U : TameLevel D p) (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat] (k : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p Lat ↔
          x ∈ awayIntegralSource p Lat) ∧
        ∀ x ∈ awayIntegralSource p Lat, ∃ y ∈ awayIntegralSource p Lat,
          x * (g.unop.val.1 : R ⊗[ℚ] A) - x = k • y)
    (pol : X.abelian ⟶ X.dualWitness.dual P) (hX : X.polarization = homToHomP p pol)
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (integral : ∀ a v x, (frame a v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (hcong : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ x ∈ awayIntegralSource p Lat, ∃ t ∈ awayIntegralImage X.abelian.toGrp (Over.mk a'.hom) p,
        X.awayPath c ((X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
            (integral a) hint hpol hiso).1 x) -
          (X.awayFrameOfGeometric hAway compatibility a' pol hX (frame a') Lat (integral a') hint
            hpol hiso).1 x = k • t) :
    X.AwayLevel hAway compatibility U :=
  X.awayLevelOfFrames hAway compatibility U (awayIntegralSource p Lat) k hU
    (fun a => awayIntegralImage X.abelian.toGrp (Over.mk a.hom) p)
    (fun a => X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat (integral a) hint
      hpol hiso)
    (fun a x => X.awayFrameOfGeometric_mem_iff hAway compatibility a pol hX (frame a) Lat
      (integral a) hint hpol hiso x)
    (fun c z => X.awayPath_mem_awayIntegralImage_iff c z) hcong

@[simp] theorem awayLevelOfGeometric_orbit (U : TameLevel D p) (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat] (k : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p Lat ↔
          x ∈ awayIntegralSource p Lat) ∧
        ∀ x ∈ awayIntegralSource p Lat, ∃ y ∈ awayIntegralSource p Lat,
          x * (g.unop.val.1 : R ⊗[ℚ] A) - x = k • y)
    (pol : X.abelian ⟶ X.dualWitness.dual P) (hX : X.polarization = homToHomP p pol)
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (integral : ∀ a v x, (frame a v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (hcong : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ x ∈ awayIntegralSource p Lat, ∃ t ∈ awayIntegralImage X.abelian.toGrp (Over.mk a'.hom) p,
        X.awayPath c ((X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
            (integral a) hint hpol hiso).1 x) -
          (X.awayFrameOfGeometric hAway compatibility a' pol hX (frame a') Lat (integral a') hint
            hpol hiso).1 x = k • t)
    (a : HarrisGeometricPoint S) :
    (X.awayLevelOfGeometric hAway compatibility U Lat k hU pol hX frame integral hint hpol hiso
        hcong).orbit a =
      TameOrbit.mk U (fun x => (X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
        (integral a) hint hpol hiso).1 x) := rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
