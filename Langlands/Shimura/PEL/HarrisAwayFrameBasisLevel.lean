import Langlands.Shimura.PEL.HarrisAwayFrameGlobalLevel

/-! # Away levels from `ℓ`-adic frames reducing to torsion sections at a lattice basis -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {κ : Type*} [Fintype κ]
  (b : Module.Basis κ ℚ V) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℤ_ℓ`-coordinates, with respect to the basis `1 ⊗ b i`, of a vector of the `ℤ_ℓ`-span of
the lattice spanned by a basis `b`. -/
def padicCoord (y : Algebra.PadicLattice.padicSpan ℓ (TensorProduct.mk ℚ ℚ_[ℓ] V 1)
    (Submodule.span ℤ (Set.range b))) (i : κ) : ℤ_[ℓ] :=
  ((mem_padicSpan_iff b ℓ y.1).mp y.2 i).choose

theorem algebraMap_padicCoord (y : Algebra.PadicLattice.padicSpan ℓ
    (TensorProduct.mk ℚ ℚ_[ℓ] V 1) (Submodule.span ℤ (Set.range b))) (i : κ) :
    algebraMap ℤ_[ℓ] ℚ_[ℓ] (padicCoord b ℓ y i) = (b.baseChange ℚ_[ℓ]).repr y i :=
  ((mem_padicSpan_iff b ℓ y.1).mp y.2 i).choose_spec

/-- A vector of the `ℤ_ℓ`-span of the lattice spanned by `b` is the `ℤ_ℓ`-combination of the
vectors `1 ⊗ b i` with its `ℤ_ℓ`-coordinates. -/
theorem sum_padicCoord_smul (y : Algebra.PadicLattice.padicSpan ℓ
    (TensorProduct.mk ℚ ℚ_[ℓ] V 1) (Submodule.span ℤ (Set.range b))) :
    ∑ i, algebraMap ℤ_[ℓ] ℚ_[ℓ] (padicCoord b ℓ y i) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] b i) =
      (y : ℚ_[ℓ] ⊗[ℚ] V) := by
  conv_rhs => rw [← (b.baseChange ℚ_[ℓ]).sum_repr y.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_padicCoord, Module.Basis.baseChange_apply]

end Langlands.Global.PrimeToFiniteAdeleCoordinates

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

/-- A torsion section over the base attached to a vector of the `ℤ_ℓ`-span of the lattice
spanned by a basis `b`: the combination of the sections `w i` with the `ℤ_ℓ`-coordinates of the
vector. -/
def levelSectionOfBasis (v : PrimeToFinitePlace p) (N : ℕ) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℚ A)
    (w : κ → GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v : ℕ) ^ N))
    (y : Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
      (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) (Submodule.span ℤ (Set.range b))) :
    GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v : ℕ) ^ N) :=
  ∑ i, padicCoord b (placePrime p v) y i • w i

/-- Taking the value at a geometric point commutes with the `ℤ_ℓ`-action on level-`ℓ ^ N`
torsion. -/
theorem levelAt_smul (v : PrimeToFinitePlace p) (N : ℕ) (a : HarrisGeometricPoint S)
    (c : ℤ_[(placePrime p v : ℕ)])
    (x : GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v : ℕ) ^ N)) :
    X.levelAt a _ (c • x) = c • X.levelAt a _ x :=
  ZMod.map_smul (GroupScheme.Tate.levelRestrict X.abelian.toGrp
    (Over.homMk a.hom (by simp) : Over.mk a.hom ⟶ Over.mk (𝟙 S)) _) (PadicInt.toZModPow N c) x

variable [QuasiSeparatedSpace S] {pol : X.abelian ⟶ X.dualWitness.dual P}

/-- An `ℓ`-adic frame is `ℚ_ℓ`-linear. -/
theorem primeFrame_smul (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p)
    (f : PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (c : ℚ_[(placePrime p v : ℕ)]) (y : ℚ_[(placePrime p v : ℕ)] ⊗[ℚ] A) :
    f.1 (c • y) = c • f.1 y := by
  have h := f.1.map_smul ((1 : A) ⊗ₜ[ℚ] c) y
  rw [scalarExtensionAlgebraModule_one_tmul_smul] at h
  rw [h]
  change primeTateAlgebraAction _ A X.abelian (Over.mk a.hom) X.rationalAction
    ((1 : A) ⊗ₜ[ℚ] c) (f.1 y) = c • f.1 y
  rw [primeTateAlgebraAction_tmul, map_one]
  exact LinearMap.congr_fun (Tate.PrimeAdic.rationalHomMap_identity (A := X.abelian)
    (Over.mk a.hom) (placePrime p v : ℕ)) (c • f.1 y)

/-- If at every geometric point the `ℓ₀`-adic frame values at the vectors `1 ⊗ b i` have integral
lifts whose level-`ℓ₀ ^ N` coordinates are the values of torsion sections `w i` over the base,
then the frame value at every vector `y` of the `ℤ_ℓ₀`-span of the lattice spanned by `b` has an
integral lift whose level-`ℓ₀ ^ N` coordinate is the value of `levelSectionOfBasis v₀ N b w y`. -/
theorem exists_lift_levelAt_of_basis (v₀ : PrimeToFinitePlace p) (N : ℕ) {κ : Type*}
    [Fintype κ] (b : Module.Basis κ ℚ A)
    (w : κ → GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (hbasis : ∀ (a : HarrisGeometricPoint S) (i : κ),
      ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 ((1 : ℚ_[(placePrime p v₀ : ℕ)]) ⊗ₜ[ℚ] b i) ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
            X.levelAt a _ (w i))
    (a : HarrisGeometricPoint S) (y : Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
      (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) (Submodule.span ℤ (Set.range b))) :
    ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
      Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
          (frame a v₀).1 y ∧
        Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
          X.levelAt a _ (X.levelSectionOfBasis v₀ N b w y) := by
  choose z hz hez using hbasis a
  refine ⟨∑ i, padicCoord b (placePrime p v₀) y i • z i, ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [← sum_padicCoord_smul b (placePrime p v₀) y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hz i, primeFrame_smul, algebraMap_smul]
  · rw [map_sum, levelSectionOfBasis, levelAt, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hez i]
    exact (X.levelAt_smul v₀ N a _ (w i)).symm

variable [FiniteDimensional ℚ A] [Nontrivial A] [IsLocallyNoetherian S] (pol)

/-- **The away level of `ℓ`-adic frames reducing to torsion sections at a lattice basis.** Let
`b` be a basis of `A`, let `ℓ₀` be the prime below a retained place `v₀` and let `U` be the tame
level of the points whose right multiplication preserves the integral away source of the lattice
spanned by `b` and is congruent to the identity on it modulo `ℓ₀ ^ N`. Choose at every geometric
point `ℓ`-adic frames at all retained places, each integral for that lattice. Let `w i` be
level-`ℓ₀ ^ N` torsion sections over `S`, and assume that at every geometric point the `ℓ₀`-adic
frame value at each `1 ⊗ b i` has an integral lift whose level-`ℓ₀ ^ N` coordinate is the value
of `w i`. Then the `U`-orbits of the assembled away frames form an away level structure. -/
def awayLevelOfBasis (hX : X.polarization = homToHomP p pol)
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    {κ : Type*} [Fintype κ] (b : Module.Basis κ ℚ A)
    (integral : ∀ a v x, (frame a v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) (Submodule.span ℤ (Set.range b)))
    (hint : ∀ x ∈ Submodule.span ℤ (Set.range b), ∀ y ∈ Submodule.span ℤ (Set.range b),
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (U : TameLevel D p) (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b)) ↔
          x ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b))) ∧
        ∀ x ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b)),
          ∃ y ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b)),
            x * (g.unop.val.1 : R ⊗[ℚ] A) - x = ((placePrime p v₀ : ℕ) ^ N) • y)
    (w : κ → GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hbasis : ∀ (a : HarrisGeometricPoint S) (i : κ),
      ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 ((1 : ℚ_[(placePrime p v₀ : ℕ)]) ⊗ₜ[ℚ] b i) ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
            X.levelAt a _ (w i)) :
    X.AwayLevel hAway compatibility U :=
  haveI := Algebra.PadicLattice.isLattice_span_basis b
  X.awayLevelOfLevelAt hAway compatibility pol hX frame (Submodule.span ℤ (Set.range b)) integral
    hint hpol hiso U v₀ N hU (X.levelSectionOfBasis v₀ N b w)
    (X.exists_lift_levelAt_of_basis compatibility v₀ N b w frame hbasis)

@[simp] theorem awayLevelOfBasis_orbit (hX : X.polarization = homToHomP p pol)
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    {κ : Type*} [Fintype κ] (b : Module.Basis κ ℚ A)
    (integral : ∀ a v x, (frame a v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) (Submodule.span ℤ (Set.range b)))
    (hint : ∀ x ∈ Submodule.span ℤ (Set.range b), ∀ y ∈ Submodule.span ℤ (Set.range b),
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (U : TameLevel D p) (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b)) ↔
          x ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b))) ∧
        ∀ x ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b)),
          ∃ y ∈ awayIntegralSource p (Submodule.span ℤ (Set.range b)),
            x * (g.unop.val.1 : R ⊗[ℚ] A) - x = ((placePrime p v₀ : ℕ) ^ N) • y)
    (w : κ → GroupScheme.Tate.Level X.abelian.toGrp (Over.mk (𝟙 S)) ((placePrime p v₀ : ℕ) ^ N))
    (hbasis : ∀ (a : HarrisGeometricPoint S) (i : κ),
      ∃ z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 ((1 : ℚ_[(placePrime p v₀ : ℕ)]) ⊗ₜ[ℚ] b i) ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a.hom) (placePrime p v₀) N z =
            X.levelAt a _ (w i))
    (a : HarrisGeometricPoint S) :
    (X.awayLevelOfBasis hAway compatibility pol hX frame b integral hint hpol hiso U v₀ N hU w
        hbasis).orbit a =
      haveI := Algebra.PadicLattice.isLattice_span_basis b
      TameOrbit.mk U (fun x => (X.awayFrameOfGeometric hAway compatibility a pol hX (frame a)
        (Submodule.span ℤ (Set.range b)) (integral a) hint hpol hiso).1 x) := rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
