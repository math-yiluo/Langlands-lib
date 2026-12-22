import Langlands.Endoscopy.Nonstandard.TripleTransfer
import Langlands.Endoscopy.Weighted.CoverIntegrability
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Langlands.Theta.WeilIndex.Defs

/-! # Pointwise comparisons of Fourier kernels on rational Lie algebras -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

section General
variable {F : Type u} [Field F]
  (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- A form on the rational tangent space invariant under the rational adjoint action. -/
structure Pairing where
  form : LinearMap.BilinForm F (Space G)
  symmetric : form.IsSymm
  nonsingular : form.Nondegenerate
  invariant : ∀ (g : rationalPoints G) (x y : Space G), form (g • x) (g • y) = form x y

/-- A transversal, possibly empty, for a union of rational orbits. -/
structure Orbits (C : Set (Space G)) where
  n : ℕ
  point : Fin n → Space G
  reps : LieOrbitRepresentatives (rationalPoints G) C point

/-- The rational points in the geometric orbit of `x` over the chosen closure. -/
def stable (K : Type u) [Field K] [Algebra F K] (x : Space G) : Set (Space G) :=
  {y | ∃ g : GeometricLie.Points K G, adjoint G K g (GeometricLie.extend K G x).val =
    (GeometricLie.extend K G y).val}

/-- The ambient-regular rows, image relation and factor without the fourth term.
The specific endoscopic datum must identify these parameters. -/
structure OrdinaryData where
  rows : Set (Space H)
  image : Space H → Space G → Prop
  Δ : Space H → Space G → ℂ
  support : ∀ y x, Δ y x ≠ 0 ↔ image y x

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

namespace Instances
scoped instance affine {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
attribute [scoped instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [scoped instance high] TwistedSpace.quotientMeasurableSpace
attribute [scoped instance] TwistedSpace.quotientBorelSpace
scoped instance secondCountable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] : SecondCountableTopology (rationalPoints M) :=
  rationalPoint_secondCountableTopology F M
end Instances
open scoped Instances

/-- Regular semisimple with full group centralizer a maximal torus. -/
abbrev Regular (x : Space G) : Prop := RationalLie.RegularTorus x

/-- Fixed ambient group Haar, independent of the self-dual additive measure. -/
abbrev Ambient := {dg : Measure (rationalPoints G) // dg.IsHaarMeasure}

/-- The measures of the centralizer and of its left quotient, relative to `dg`. -/
abbrev Measures (dg : Ambient G) := ∀ x : Space G, Regular G x →
  OrbitMeasure dg.val (stabilizer (rationalPoints G) x)

/-- Coefficients for the Fourier expansion. Their analytic characterization is separate. -/
structure Kernel (ψ : UnitaryAdditiveCharacter F) where
  pairing : Pairing G
  dg : Ambient G
  measures : Measures G dg
  iHat : Space G → Space G → ℂ

variable {G H} {ψ : UnitaryAdditiveCharacter F}

/-- The positive-sign Weil index of the half quadratic form. -/
def Kernel.gamma (P : Kernel G ψ) : ℂ :=
  Theta.weilIndex (fun x => ψ.complex (P.pairing.form x x / 2))

/-- The additive self-dual measure of the ambient Lie algebra. -/
def Kernel.dx (P : Kernel G ψ) : Measure (Space G) :=
  selfDualMeasure (pairingCharacter ψ P.pairing.form)

/-- The positive-sign Fourier transform as an endomorphism of the test space. -/
def Kernel.hat (P : Kernel G ψ) : Module.End ℂ (SchwartzBruhat (Space G)) := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have h := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have := isAddHaarMeasure_selfDualMeasure h
  exact bicharacterFourierSB (selfDualMeasure (pairingCharacter ψ P.pairing.form)) h

/-- The normalized orbital integral, extended by zero outside the regular locus. -/
def Kernel.J (P : Kernel G ψ) (x : Space G) (f : SchwartzBruhat (Space G)) : ℂ := by
  classical
  exact if hx : Regular G x then (lieDiscriminantFactor F x : ℂ) *
    ActionOrbital.orbitalIntegral (rationalPoints G) x (P.measures x hx).ν f.val else 0

/-- Both fibres are taken over the actual input element. In particular the reverse
fibre need not be a single stable class. -/
structure OrdinaryReps (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H)
    (y : Space H) (z : Space G) where
  X : Orbits G {x | D.image y x}
  Y : Orbits H (stable H K y)
  Z : Orbits H {w | D.image w z}
  classes : ∀ k, Orbits H (stable H K (Z.point k))

/-- Waldspurger's two expressions at a pair of regular elements. -/
def OrdinaryAt {K : Type u} [Field K] [Algebra F K] {D : OrdinaryData G H}
    (P : Kernel G ψ) (Q : Kernel H ψ) {y : Space H} {z : Space G}
    (R : OrdinaryReps K D y z) : Prop :=
  P.gamma * (∑ i, D.Δ y (R.X.point i) * P.iHat (R.X.point i) z) =
  Q.gamma * (∑ j, ∑ k, ((R.classes k).n : ℂ)⁻¹ * D.Δ (R.Z.point k) z *
    Q.iHat (R.Y.point j) (R.Z.point k))

/-- The ordinary kernel identity with finite orbit presentations and all their choices. -/
def OrdinaryComparison [CharZero F] (K : Type u) [Field K] [Algebra F K] [IsAlgClosure F K]
    (D : OrdinaryData G H) (P : Kernel G ψ) (Q : Kernel H ψ) : Prop :=
  ∀ y ∈ D.rows, ∀ z, Regular G z → Nonempty (OrdinaryReps K D y z) ∧
    ∀ R : OrdinaryReps K D y z, OrdinaryAt P Q R
end General

section Nonstandard
open Nonstandard
open scoped Instances
variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K]
  {A B : DiagramPinned F K} {ψ : UnitaryAdditiveCharacter F}

/-- Forget only the measures of a stable family. -/
def ofFamily {dg : AmbientHaar A} {X : ToralPoint A.datum K} (D : StableFamily dg X) :
    Orbits A.group (stableToralClass A.pin X) := ⟨D.n, D.point, D.reps⟩

/-- The nonstandard pointwise identity in the normalization of `J`. -/
def NonstandardAt (T : LeviTriple A B) (P : Kernel A.group ψ) (Q : Kernel B.group ψ)
    {X : ToralPoint A.datum K} (D : Orbits A.group (stableToralClass A.pin X))
    (E : Orbits B.group (stableToralClass B.pin (T.lieMap X))) (z : A.lie) (w : B.lie) : Prop :=
  P.gamma * (∑ i, P.iHat (D.point i) z) = Q.gamma * (∑ j, Q.iHat (E.point j) w)

/-- Pointwise at every corresponding second pair, with independent first-slot
transversals for the two stable classes. -/
def NonstandardComparison [CharZero F] [IsAlgClosure F K] (T : LeviTriple A B) (P : Kernel A.group ψ) (Q : Kernel B.group ψ) : Prop :=
  ∀ X, ToralRegular X → (stableToralClass A.pin X).Nonempty →
    (stableToralClass B.pin (T.lieMap X)).Nonempty →
    Nonempty (Orbits A.group (stableToralClass A.pin X)) ∧
    Nonempty (Orbits B.group (stableToralClass B.pin (T.lieMap X))) ∧
    ∀ (D : Orbits A.group (stableToralClass A.pin X))
      (E : Orbits B.group (stableToralClass B.pin (T.lieMap X))) (z : A.lie) (w : B.lie),
      T.Corresponds z w → NonstandardAt T P Q D E z w
end Nonstandard

end Langlands.Endoscopy.LieKernel
