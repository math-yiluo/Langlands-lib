import Langlands.Shimura.PEL.HarrisAwayFrameRestriction
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrame

/-! # `ℓ`-adic frames of integral away frames of prime-local Harris tuples -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe v w

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.CentralSimpleUnitaryData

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

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)

namespace HarrisKottwitzPrimeLocalDatum

variable (Dat : HarrisKottwitzPrimeLocalDatum D C p) [Dat.ReferenceLattice]

/-- The rational basis of `A` extended from the chosen integer basis of the reference
lattice. -/
def referenceRationalBasis : Module.Basis (Fin (Module.finrank ℤ Dat.referenceLattice)) ℚ A :=
  (Module.finBasis ℤ Dat.referenceLattice).extendOfIsLattice ℚ

theorem referenceRationalBasis_apply (i : Fin (Module.finrank ℤ Dat.referenceLattice)) :
    Dat.referenceRationalBasis i = (Module.finBasis ℤ Dat.referenceLattice i : A) :=
  Module.Basis.extendOfIsLattice_apply _ _ i

/-- The integer span of the extended basis is the reference lattice. -/
theorem span_referenceRationalBasis :
    Submodule.span ℤ (Set.range Dat.referenceRationalBasis) = Dat.referenceLattice := by
  have hrange : Set.range Dat.referenceRationalBasis =
      Dat.referenceLattice.subtype '' Set.range (Module.finBasis ℤ Dat.referenceLattice) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact Dat.referenceRationalBasis_apply i
  rw [hrange, ← Submodule.map_span, (Module.finBasis ℤ Dat.referenceLattice).span_eq,
    Submodule.map_top, Submodule.range_subtype]

theorem referenceAwayBasis_apply (i : Fin (Module.finrank ℤ Dat.referenceLattice)) :
    Dat.referenceAwayBasis i = (1 : R) ⊗ₜ[ℚ] (Module.finBasis ℤ Dat.referenceLattice i : A) := by
  rw [referenceAwayBasis, Module.Basis.baseChange_apply, Module.Basis.extendOfIsLattice_apply]

/-- The integral away span of the reference lattice consists of the tensors whose `ℓ`-adic
coordinates lie in the `ℤ_ℓ`-span of the reference lattice at every retained place. -/
theorem mem_awayReferenceLattice_iff_mem_awayIntegralSource (x : R ⊗[ℚ] A) :
    x ∈ Dat.awayReferenceLattice ↔ x ∈ awayIntegralSource p Dat.referenceLattice := by
  rw [mem_awayReferenceLattice_iff, mem_awayIntegralSource]
  have e := fun v => padicEvalTensor_mem_padicSpan_iff p Dat.referenceRationalBasis v x
  simp only [Dat.span_referenceRationalBasis] at e
  simp only [e, mem_primeToIntegralFiniteAdeles]
  exact ⟨fun h v i => h i v, fun h i v => h v i⟩

variable {Dat}

/-- The residue class of the reference basis vector with a given ordered index has the
corresponding standard residue coordinates. -/
theorem orderedAwayReferenceResidueCoordinates_symm_single
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (k : Index Away)
    (i : Fin (2 * g)) :
    (Dat.orderedAwayReferenceResidueCoordinates hAway k).symm (Pi.single i 1) =
      QuotientAddGroup.mk ⟨Dat.referenceAwayBasis ((finCongr Dat.referenceLattice_finrank).symm i),
        (Dat.mem_awayReferenceLattice_iff _).mpr fun l => by
          classical
          rw [Module.Basis.repr_self, Finsupp.single_apply]
          split_ifs
          · exact (R₀).one_mem
          · exact (R₀).zero_mem⟩ := by
  classical
  rw [AddEquiv.symm_apply_eq]
  funext i'
  symm
  rw [orderedAwayReferenceResidueCoordinates, AddEquiv.trans_apply, AddEquiv.arrowCongr_apply,
    AddEquiv.refl_apply, awayReferenceResidueCoordinates_mk]
  change awayIntegralResidue hAway k ⟨(Dat.referenceAwayBasis).repr
      (Dat.referenceAwayBasis ((finCongr Dat.referenceLattice_finrank).symm i))
      ((finCongr Dat.referenceLattice_finrank).symm i'), _⟩ = _
  simp only [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply,
    (finCongr Dat.referenceLattice_finrank).symm.injective.eq_iff]
  by_cases hi : i' = i
  · subst hi
    simp only [ite_true]
    exact map_one (awayIntegralResidue hAway k)
  · simp only [Ne.symm hi, hi, ite_false]
    exact map_zero (awayIntegralResidue hAway k)

end HarrisKottwitzPrimeLocalDatum

namespace HarrisKottwitzPrimeLocalTuple

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} (η : X.AwayFrame hAway compatibility a)
    {pol : X.abelian ⟶ X.dualWitness.dual P}

local notation "WeilFrame" => AwayWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
  X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
  (Over.mk a.hom) (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)

omit [Dat.ReferenceLattice] in
/-- An away frame of the tuple is an away Weil frame for an actual homomorphism `pol` to the
dual whose image is the tuple's polarization. -/
def AwayFrame.toWeilFrame (η : X.AwayFrame hAway compatibility a)
    (hX : X.polarization = homToHomP p pol) : WeilFrame := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  refine ⟨η.1, ?_⟩
  have hlam : homPToHom0 p _ _ X.polarization = Rationalization.ofHom pol := by
    rw [hX, homPToHom0_homToHomP]
    rfl
  have hf := η.2
  generalize η.1 = f at hf ⊢
  unfold awayWeil at hf
  erw [hlam] at hf
  exact hf

omit [Dat.ReferenceLattice] in
@[simp] theorem AwayFrame.toWeilFrame_apply (hX : X.polarization = homToHomP p pol)
    (x : R ⊗[ℚ] A) : (η.toWeilFrame hX).1 x = η.1 x := rfl

/-- An integral away frame carries exactly the tensors whose `ℓ`-adic coordinates all lie in the
`ℤ_ℓ`-spans of the reference lattice into the integral away Tate module. -/
theorem AwayFrame.mem_awayIntegralImage_iff_of_isIntegral (hint : η.IsIntegral)
    (y : R ⊗[ℚ] A) :
    η.1 y ∈ GroupScheme.Tate.AwayPlace.awayIntegralImage X.abelian.toGrp (Over.mk a.hom) p ↔
      y ∈ awayIntegralSource p Dat.referenceLattice :=
  (GroupScheme.Tate.AwayPlace.mem_awayIntegralImage_iff_exists _ _ _ _).trans
    ((hint.1 (η.1 y)).symm.trans ((η.apply_mem_lattice_iff y).trans
      (Dat.mem_awayReferenceLattice_iff_mem_awayIntegralSource y)))

/-- The `ℓ`-adic Weil frame at a retained place `v` of an away frame of the tuple. -/
def AwayFrame.primeFrame (η : X.AwayFrame hAway compatibility a)
    (hX : X.polarization = homToHomP p pol) (v : PrimeToFinitePlace p) :
    PrimeWeilHom0Frame (placePrime p v : ℕ) P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (Over.mk a.hom) (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C) :=
  primeFrameOfAway (Fact.out : p.Prime).ne_zero (η.toWeilFrame hX) Dat.referenceRationalBasis
    (nonempty_twistTrivialization_of_isAlgClosed a.hom (placePrime_ne_zero s a)) v

/-- The `ℓ`-adic Weil frame at `v` sends a vector `1 ⊗ x` with `x ∈ A` to the `ℓ`-adic Tate
coordinate at `v` of the away frame value at `1 ⊗ x`. -/
theorem AwayFrame.primeFrame_one_tmul (hX : X.polarization = homToHomP p pol)
    (v : PrimeToFinitePlace p) (x : A) :
    (η.primeFrame hX v).1 ((1 : ℚ_[(placePrime p v : ℕ)]) ⊗ₜ[ℚ] x) =
      GroupScheme.Tate.AwayPlace.tateEval X.abelian.toGrp (Over.mk a.hom) p v
        (η.1 ((1 : R) ⊗ₜ[ℚ] x)) := by
  have key := tateEval_awayFrame_eq (Fact.out : p.Prime).ne_zero (η.toWeilFrame hX)
    Dat.referenceRationalBasis v ((1 : R) ⊗ₜ[ℚ] x)
  rw [AwayFrame.toWeilFrame_apply] at key
  rw [key]
  change primeMapOfAway (η.toWeilFrame hX) Dat.referenceRationalBasis v _ =
    primeMapOfAway (η.toWeilFrame hX) Dat.referenceRationalBasis v _
  congr 1
  rw [padicEvalTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

/-- The `ℓ`-adic Weil frames of an integral away frame are integral for the reference
lattice. -/
theorem AwayFrame.primeFrame_isIntegralFor (hint : η.IsIntegral)
    (hX : X.polarization = homToHomP p pol) (v : PrimeToFinitePlace p) :
    (η.primeFrame hX v).IsIntegralFor P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v : ℕ) (Rationalization.ofHom pol) Dat.referenceLattice :=
  primeFrameOfAway_isIntegralFor (Fact.out : p.Prime).ne_zero (η.toWeilFrame hX)
    Dat.referenceRationalBasis _ Dat.referenceLattice
    (fun y => η.mem_awayIntegralImage_iff_of_isIntegral hint y) v

/-- An integral away frame gives, at every retained place, an `ℓ`-adic Weil frame integral for
the reference lattice. -/
theorem AwayFrame.hasIntegralPrimeFrame (hint : η.IsIntegral)
    (hX : X.polarization = homToHomP p pol) (v : PrimeToFinitePlace p) :
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability X.dualWitness.hasDual X.dualWitness.geometry
      X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility (placePrime p v : ℕ)
      (Rationalization.ofHom pol) A X.rationalAction A (D.harrisHodgePELForm C)
      Dat.referenceLattice a :=
  ⟨η.primeFrame hX v, η.primeFrame_isIntegralFor hint hX v⟩

/-- If an away frame of the tuple lifts an ordered full level of level `ℓ₀ ^ N`, where `ℓ₀` is
the prime below a retained place `v₀`, then its `ℓ₀`-adic Weil frame reduces at level `ℓ₀ ^ N`
to the sections of that full level at the reference basis vectors, in the order of the residue
coordinates. -/
theorem AwayFrame.primeFrame_reducesTo (hX : X.polarization = homToHomP p pol)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (F : FullLevel X.abelian g ((placePrime p v₀ : ℕ) ^ N))
    (hη : η.LiftsFullLevel ⟨(placePrime p v₀ : ℕ) ^ N,
      pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩ F) :
    (η.primeFrame hX v₀).ReducesTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) F.sections := by
  obtain ⟨hint, hmark⟩ := hη
  intro i
  let k : Index Away := ⟨(placePrime p v₀ : ℕ) ^ N,
    pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩
  let M := η.integralRealization hint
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
    η.integralRealization_referenceLatticeEquiv hint x
  refine ⟨GroupScheme.Tate.PrimeComparison.awayToPrime X.abelian.toGrp (Over.mk a.hom)
    (placePrime p v₀ : ℕ) p (coprime_placePrime p v₀) z, ?_, ?_⟩
  · rw [η.primeFrame_one_tmul hX v₀]
    have hx : (x : R ⊗[ℚ] A) = (1 : R) ⊗ₜ[ℚ] (Module.finBasis ℤ Dat.referenceLattice i₀ : A) :=
      Dat.referenceAwayBasis_apply i₀
    rw [← hx, ← hz]
    exact (GroupScheme.Tate.PrimeComparison.rationalToPrime_toRational X.abelian.toGrp (Over.mk a.hom) Away
      (placePrime p v₀ : ℕ) _ z).symm
  · have hm := hmark i
    rw [HarrisKottwitzPrimeLocalDatum.orderedAwayReferenceResidueCoordinates_symm_single] at hm
    exact hm.symm

/-- If an away frame of the tuple lifts an ordered full level of level `ℓ₀ ^ N`, where `ℓ₀` is
the prime below a retained place `v₀`, then at the geometric point there is an `ℓ₀`-adic Weil
frame that is integral for the reference lattice and reduces at level `ℓ₀ ^ N` to the sections of
that full level at the reference basis vectors. -/
theorem AwayFrame.hasIntegralPrimeFrameReducingTo (hX : X.polarization = homToHomP p pol)
    (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (F : FullLevel X.abelian g ((placePrime p v₀ : ℕ) ^ N))
    (hη : η.LiftsFullLevel ⟨(placePrime p v₀ : ℕ) ^ N,
      pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩ F) :
    HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
      X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
      (placePrime p v₀ : ℕ) (Rationalization.ofHom pol) A X.rationalAction A
      (D.harrisHodgePELForm C) Dat.referenceLattice N
      (fun i : Fin (2 * g) => (Module.finBasis ℤ Dat.referenceLattice
        ((finCongr Dat.referenceLattice_finrank).symm i) : A)) F.sections a :=
  ⟨η.primeFrame hX v₀, η.primeFrame_isIntegralFor hη.1 hX v₀,
    η.primeFrame_reducesTo hX v₀ N F hη⟩
