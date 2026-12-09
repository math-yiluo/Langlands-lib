import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.AdelicSplitCenterQuotient
import Langlands.GroupScheme.AffineWeilUnitGalois
import Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre
import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Langlands.Shimura.Unitary.UnitaryLocalProfileRealizationStatement
import Langlands.TraceFormula.CyclicFieldGlobalizationStatement
import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! # Global realization for regular similitude base change -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.TraceFormula
open scoped CategoryTheory.MonObj FiniteExtension NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

/-- Weak approximation in the product of the actual finite-place point spaces. -/
def HasFinitePointWeakApproximation (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) : Prop :=
  ∀ S : Finset (Langlands.Global.FinitePlace k),
    DenseRange (fun g : RationalGroupPoints k G => fun v : S =>
      AdelicGroupPoints.atFinitePlace k G v.val (AdelicGroupPoints.rational k G g))

/-- The extension is an unramified field of the given degree at the selected place. -/
def IsUnramifiedFieldAt (k P : Type) [Field k] [NumberField k] [Field P] [NumberField P]
    [Algebra k P] (v : Langlands.Global.FinitePlace k) (d : ℕ) : Prop :=
  ∃ w : FinitePlacesAbove P v,
    (∀ w' : FinitePlacesAbove P v, w' = w) ∧
      Algebra.IsUnramifiedAt (𝓞 k) w.val.asIdeal ∧
      Module.finrank (FiniteCompletion k v) (FiniteCompletion P w.val) = d

section GroupModels

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)

/-- The actual similitude group of the algebra with involution. -/
abbrev globalSimilitudeGroup : GroupScheme (Spec (CommRingCat.of k)) :=
  AlgebraInvolution.SchemeModel.groupScheme b s

variable (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]

/-- The similitude group after extending scalars to the cyclic field. -/
abbrev extendedSimilitudeGroup : GroupScheme (Spec (CommRingCat.of L)) :=
  AffineWeil.unitBaseChange k L (globalSimilitudeGroup b s)

/-- The actual group over the base field on which the generator acts. -/
abbrev restrictedSimilitudeGroup : GroupScheme (Spec (CommRingCat.of k)) :=
  AffineWeil.groupScheme k L (extendedSimilitudeGroup b s L)

/-- The same scalar in every factor of the restricted group. -/
abbrev restrictedScalarTorus : (Gm (Spec (CommRingCat.of k))).toGrp ⟶
    restrictedSimilitudeGroup b s L :=
  AlgebraInvolution.SchemeModel.scalarTorus b s ≫
    AffineWeil.unit k L (globalSimilitudeGroup b s)

end GroupModels

section GlobalData

variable (k M L B : Type)
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]

/-- At the two CM places above a split place the signed Brauer residues are opposite. -/
def HasSplitBrauerResidue {n : ℕ} (hn : 0 < n)
    (v : Langlands.Global.FinitePlace k) (a : ZMod n) : Prop := by
  classical
  exact IsSplitPlace k M v ∧ ∃ q₀ : FinitePlacesAbove M v,
    ∀ q : FinitePlacesAbove M v, HasCompletedBrauerInvariant M B q.val
      (Langlands.ClassFieldTheory.Local.denominatorEquiv n hn (if q = q₀ then a else -a))

/-- The division-algebra datum, cyclic generator and auxiliary places for the global comparison. -/
structure SimilitudeStableBaseChangeGlobalDatum (n l : ℕ) where
  rank_pos : 0 < n
  involution : SecondKindInvolution k M B
  central : Algebra.IsCentral M B
  simple : IsSimpleRing B
  degree : Module.finrank M B = n ^ 2
  basis : Module.Basis (Fin (2 * n ^ 2)) k B
  division : ∀ x : B, x ≠ 0 → IsUnit x
  cmDisjoint : IsField (L ⊗[k] M)
  divisionAfterExtension : ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x
  definite : ∀ τ : k →+* ℝ, HasSignature involution τ n n
  generator : L ≃ₐ[k] L
  cyclic : IsCyclicAlgebra generator l
  realSplit : ∀ v : NumberField.InfinitePlace k, IsCyclicShiftSplit k L v.Completion generator l
  v₀ : Langlands.Global.FinitePlace k
  v₁ : Langlands.Global.FinitePlace k
  vD : Langlands.Global.FinitePlace k
  stabilizer_ne : v₁ ≠ v₀
  division_ne : vD ≠ v₀ ∧ vD ≠ v₁
  cmAtStabilizer : IsUnramifiedFieldAt k M v₁ 2
  extensionAtStabilizer : IsUnramifiedFieldAt k L v₁ l
  quasiSplitAtPrescribed : IsQuasiSplitAt involution n v₀
  quasiSplitAtStabilizer : IsQuasiSplitAt involution n v₁
  splitAtDivision : IsCyclicShiftSplit k L (FiniteCompletion k vD) generator l
  divisionAtPlace : IsDivisionAbove (K := M) (A := B) vD
  divisionResidues : HasSplitBrauerResidue k M B rank_pos vD 1
  parityPlace : ∀ h : 2 ∣ n, ∃ (vP : Langlands.Global.FinitePlace k) (a : ZMod n),
    vP ≠ v₀ ∧ vP ≠ v₁ ∧ vP ≠ vD ∧ (a = 0 ∨ a = 1) ∧
    ZMod.castHom h (ZMod 2) a = 1 + ((Module.finrank ℚ k * (n / 2) : ℕ) : ZMod 2) ∧
    HasSplitBrauerResidue k M B rank_pos vP a ∧
    IsCyclicShiftSplit k L (FiniteCompletion k vP) generator l
  splitAtInnerPlaces : ∀ v : Langlands.Global.FinitePlace k, ¬ IsQuasiSplitAt involution n v →
    IsCyclicShiftSplit k L (FiniteCompletion k v) generator l
  weakApproximation : HasFinitePointWeakApproximation k (globalSimilitudeGroup basis involution.involution)
  extendedWeakApproximation :
    HasFinitePointWeakApproximation L (extendedSimilitudeGroup basis involution.involution L)
  compactBase : CompactSpace (PositiveRationalQuotient k
    (globalSimilitudeGroup basis involution.involution) (Gm (Spec (CommRingCat.of k)))
    (AlgebraInvolution.SchemeModel.scalarTorus basis involution.involution))
  compactExtension : CompactSpace (PositiveRationalQuotient k
    (restrictedSimilitudeGroup basis involution.involution L) (Gm (Spec (CommRingCat.of k)))
    (restrictedScalarTorus basis involution.involution L))

end GlobalData

/-- Realize the prescribed local field-case datum with its generator, including cyclic products. -/
def SimilitudeStableBaseChangeGlobalRealization {F Q E : Type} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [Field Q] [Algebra F Q] [CommRing E] [Algebra F E] : Prop :=
  ∀ (n l : ℕ) (c : AlgebraInvolution F Q) (σ : E ≃ₐ[F] E),
    0 < n → (∃ z, c z ≠ z) → IsQuadraticExtension F Q →
    (∃ t : LocalFieldData Q, ∀ x : F, t.discreteValuation (algebraMap F Q x) =
      (LocalFieldData.ofInstances F).discreteValuation x) →
    IsCyclicAlgebra σ l →
    (∃ P : UnramifiedEtaleCoordinates.{0, 0} F, Nonempty (E ≃ₐ[F] P.L)) →
    ∃ (k M L B : Type) (fieldK : Field k) (fieldM : Field M) (fieldL : Field L) (ringB : Ring B),
      letI : Field k := fieldK
      letI : Field M := fieldM
      letI : Field L := fieldL
      letI : Ring B := ringB
      ∃ (_ : NumberField k) (_ : NumberField M) (_ : NumberField L)
        (_ : IsTotallyReal k) (_ : IsTotallyComplex M) (_ : IsTotallyReal L)
        (_ : Algebra k M) (_ : IsQuadraticExtension k M) (_ : Algebra k L)
        (_ : FiniteDimensional k L) (_ : Algebra k B) (_ : Algebra M B) (_ : IsScalarTower k M B),
      ∃ D : SimilitudeStableBaseChangeGlobalDatum k M L B n l,
      ∃ (α : F ≃+* FiniteCompletion k D.v₀)
        (β : Q ≃+* LocalCenter k M D.v₀)
        (e : E ≃+* (FiniteCompletion k D.v₀ ⊗[k] L)),
        Continuous α ∧ Continuous α.symm ∧
        (∀ x : F, β (algebraMap F Q x) = algebraMap _ _ (α x)) ∧
        (∀ z : Q, β (c z) = localConjugation k M D.v₀ (β z)) ∧
        (∀ x : F, e (algebraMap F E x) = algebraMap _ _ (α x)) ∧
        ∀ x : E, e (σ x) = Algebra.TensorProduct.congr
          (AlgEquiv.refl : FiniteCompletion k D.v₀ ≃ₐ[k] FiniteCompletion k D.v₀)
          D.generator (e x)

end Langlands.BaseChange.Unitary
