import Langlands.Endoscopy.Nonstandard.UnitTransferReductionByDiagram
import Langlands.Endoscopy.Nonstandard.TripleSumTransfer
import Langlands.Endoscopy.Weighted.PairedLocalMass
import Langlands.Endoscopy.Weighted.PairedLocalMeasures

/-! # Four steps of the characteristic-zero unit realization -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
  Weighted.RationalLie _root_.Topology

attribute [local instance] pointTopology pointMeasurable
attribute [local instance high] Nonstandard.quotientMeasurable

section Definitions

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]

/-- Move the values of a toral point from `K` to the separable closure. -/
def pointTransport (φ : SeparableClosure F ≃ₐ[F] K) {D : BasedDatum} (X : ToralPoint D K) :
    ToralPoint D (SeparableClosure F) :=
  φ.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp X

/-- The finite quotient and the action on the based root datum realize the
Galois action of the pinning, after identifying `K` with the separable closure. -/
def GaloisRealizes (A : DiagramPinned F K) {Γ : Type} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (σ : Γ →* A.datum.datum.Aut)
    (φ : SeparableClosure F ≃ₐ[F] K) : Prop :=
  ∀ τ : Gal(SeparableClosure F/F), σ (π.proj τ) = A.pin.galoisAction ((φ.symm.trans τ).trans φ)

/-- The elements of the rational stabilizer whose `p`-power iterates tend to one,
for the residue characteristic `p`. -/
def positiveStabilizer (A : DiagramPinned F K) (Y : A.lie) :
    Set (MulAction.stabilizer (rationalPoints A.group) Y) :=
  {t | Tendsto (fun n : ℕ => t ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)}

/-- Each orbital integral multiplied by the discriminant factor and by the mass
of the positive part of its stabilizer, taken as a nonnegative real number, so
that an infinite mass counts as zero. For toral regular points the stabilizer is
a torus whose positive part is a compact open subgroup, so the mass is finite,
and the product of that mass with the quotient measure does not depend on the
stabilizer measure. -/
def positiveSum {A : DiagramPinned F K} {dg : AmbientHaar A} {X : ToralPoint A.datum K}
    (D : StableFamily dg X) (f : LieTest A) : ℂ :=
  ∑ i, (lieDiscriminantFactor F (D.point i) : ℂ) *
    (((D.measures i).dt (positiveStabilizer A (D.point i))).toNNReal : ℂ) *
    ActionOrbital.orbitalIntegral (rationalPoints A.group) (D.point i) (D.measures i).dq f.val

end Definitions

/-- For residue characteristic larger than a bound depending only on the rank,
the numerical conditions on the residue characteristic hold for every
nonstandard triple with `p`-unit root scales. -/
def RealizationBoundsStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    2 < ringChar (LocalField.ResidueField F) ∧
    WaldspurgerGood n (ringChar (LocalField.ResidueField F)) ∧
    T.j.LatticeCompatible (ringChar (LocalField.ResidueField F)) ∧
    Langlands.Ngo.Nonstandard.GoodResidueCharacteristic T.j (LocalField.ResidueField F)

/-- Hyperspecial models make the Galois action unramified. Its image is a
finite group of order prime to `p` acting on both based root data, the full
Levi pair carries the parameters, and toral transport induces a bijection of
regular rational parameters that is compatible with the identification of
`K` with the separable closure. -/
def UnramifiedActionStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (ρ : CommonAction T.j Γ) (M : LeviPair ρ)
        (π : UnramifiedQuotient F Γ) (φ : SeparableClosure F ≃ₐ[F] K) (V : Type)
        (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
        (e : V ≃ₗ[ℝ] RealCocharacters A.datum)
        (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second),
        M.first = Set.univ ∧ M.second = Set.univ ∧
          ¬ ringChar (LocalField.ResidueField F) ∣ Nat.card Γ ∧
          GaloisRealizes A π ρ.first φ ∧ GaloisRealizes B π ρ.second φ ∧
          InvariantFrame ρ.first e ∧
          (∀ ht : ToralUnits T.j (SeparableClosure F), MapsRegularParameters M π ht j) ∧
          (∀ X : ToralPoint A.datum K, ToralRegular X → (stableToralClass A.pin X).Nonempty →
            ∃ b : RegularParameter π ρ.first M.first,
              toralOrbit M.first (pointTransport φ X) = b.val) ∧
          ∀ (b : RegularParameter π ρ.first M.first) (X : ToralPoint A.datum K),
            toralOrbit M.first (pointTransport φ X) = b.val →
              toralOrbit M.second (pointTransport φ (T.toLeviTriple.lieMap X)) = (j b).val

/-- A quasi-split pinned group whose chosen chamber is rational, with a
reductive integral model, carries an
unramified stable Lie family at the full Levi subset, built from the group,
the model and its Lie lattice. For every choice of centralizer measures, its
positive stable value at the parameter of a rational regular class is the
positive sum of the orbital integrals of the lattice indicator, for the
ambient Haar measure of mass one on the integral points. -/
def HyperspecialFamilyStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] (A : DiagramPinned F K) {Γ : Type} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) {σ : Γ →* A.datum.datum.Aut} {S : Set A.datum.I}
    (h : IsLevi A.datum σ S) (φ : SeparableClosure F ≃ₐ[F] K),
    S = Set.univ → Module.finrank ℤ A.datum.X ≤ n → N < ringChar (LocalField.ResidueField F) →
    ¬ ringChar (LocalField.ResidueField F) ∣ Nat.card Γ → IsQuasiSplit A.group →
    A.RationalChamber → GaloisRealizes A π σ φ →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group), IsReductive M₁.group →
    ∀ (dg : AmbientHaar A), dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
    ∀ (f : LieTest A), f.val = (hyperspecialLattice M₁).indicator 1 →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (e : V ≃ₗ[ℝ] RealCocharacters A.datum),
      ∃ U : StableLieFamily h π e, U.Unramified ∧
        ∀ (m : U.MeasureSystem) (b : RegularParameter π σ S) (X : ToralPoint A.datum K),
          toralOrbit S (pointTransport φ X) = b.val → (stableToralClass A.pin X).Nonempty →
          ∀ D : StableFamily dg X, (U.withMeasures m).positiveStable b = positiveSum D f

/-- For matched measure families at corresponding regular points of a
nonstandard triple with `p`-unit root scales, all discriminant factors agree
and are positive, and all positive parts of the stabilizers have the same
finite positive mass. -/
def MatchedPositiveStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (dg : AmbientHaar A) (dh : AmbientHaar B) (X : ToralPoint A.datum K), ToralRegular X →
    ∀ (D : StableFamily dg X) (E : StableFamily dh (T.toLeviTriple.lieMap X)),
      T.toLeviTriple.MatchedMeasures D E → ∀ i k,
        0 < lieDiscriminantFactor F (D.point i) ∧
        lieDiscriminantFactor F (E.point k) = lieDiscriminantFactor F (D.point i) ∧
        0 < (D.measures i).dt (positiveStabilizer A (D.point i)) ∧
        (D.measures i).dt (positiveStabilizer A (D.point i)) < ⊤ ∧
        (E.measures k).dt (positiveStabilizer B (E.point k)) =
          (D.measures i).dt (positiveStabilizer A (D.point i))

/-- The four steps give the realization. -/
def UnitRealizationReductionStatement : Prop :=
  RealizationBoundsStatement → UnramifiedActionStatement → HyperspecialFamilyStatement →
    MatchedPositiveStatement → UnitRealizationStatement

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
