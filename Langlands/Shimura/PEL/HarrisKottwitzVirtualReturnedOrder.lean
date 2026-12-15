import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittSection
import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedFactors
import Langlands.Algebra.LocalDivisionUnramifiedSubfield
import Langlands.Algebra.ReducedCharpolyRegularPowers

/-! # The component orders of the factors in the regular field -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [Algebra L K]
open scoped TensorProduct
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified CentralSimple
section RationalAlgebra
variable {X Y G : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] [Field G] [CharZero G]
    [Algebra L X] (alg : Algebra ℚ X)

/-- Component norm allowing the rational algebra structure on the field to be
inherited from a containing algebra. -/
def componentNormOver (ι : Y →+* G) (α : L →+* G) : Y ⊗[ℚ] X →* G :=
  letI := α.toAlgebra
  (Algebra.norm G).comp (Algebra.TensorProduct.productMap
    ((algebraMap G (G ⊗[L] X)).comp ι).toRatAlgHom
    (Algebra.TensorProduct.includeRight (A := G) (B := X) (R := L)).toRingHom.toRatAlgHom).toMonoidHom

variable [Algebra K X] [IsScalarTower L K X] [FiniteDimensional K X]
omit [NumberField L] [IsScalarTower ℚ K A] in
theorem sectionNorm_subfield_over (ι : Y →+* G) (α : L →+* G) (ε : X →ₐ[K] A)
    (hdeg : Module.finrank K X = n) (x : Y ⊗[ℚ] X) :
    sectionNorm D ι α (Algebra.TensorProduct.map (AlgHom.id Y Y) ε.toRingHom.toRatAlgHom x) =
      componentNormOver alg ι α x := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  exact sectionNorm_subfield D ι α ε hdeg x

end RationalAlgebra

namespace WittQuadratic
variable [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] {τ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {r : ℕ} {U : FrobeniusExtension.{0} p r}
    {C : WittClosure p k} {θ : ℂ →+* PadicAlgCl p} (Q : WittQuadratic C θ τ)
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {B : GeometricChart c θ}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "F" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "φ" => AlgebraInvolution.changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom
local notation "Φ" => harrisCMSection E (algebraMap L K) τ
local notation "R" => D.rationalInvolution
private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

variable (D U) (i : VirtualWitt.PeriodicEmbedding p k U.frobenius r)
variable (t : KottwitzTriple D p U.field.Carrier)
  [Module.Finite ℚ A] (hm : t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r
    (U.embedding.restrictScalars ℚ)) (hD : D.IsDivision) (hreg : IsRegularRational D t.rational)
local notation "M" => D.similitudeSubfield t.rational
local notation "j" => VirtualForms.inclusion D t.rational J
local notation "w" => t.normConjugator U hm

open Langlands.CentralDivision
omit [IsScalarTower E K A] [Module.Finite ℚ A] [IsScalarTower ℚ K A] in
include hD hreg in
theorem regular_field_degree : Module.finrank K M = n := by
  let := D.finite
  let := D.simple
  let := D.central
  let := D.similitudeSubfieldField t.rational hD
  let := D.divisionRingOfIsDivision hD
  let x := (D.rationalInvolution.underlyingUnit t.rational : A)
  have hx : Module.finrank K M = (minpoly K x).natDegree :=
    residueGeneratorSubalgebra_finrank K A x
  rw [hx, minpoly_eq_reducedCharpoly_of_separable x hreg, reducedCharpoly_natDegree,
    reducedDegree, D.dimension, pow_two, Nat.sqrt_eq]

/-- The order of the determinant on the selected component of the regular field. -/
def fieldOrder (x : J ⊗[ℚ] M) : ℤ :=
  let alg : Algebra ℚ (M) := inferInstance
  letI := D.similitudeSubfieldField t.rational hD
  letI : CharZero (M) := Algebra.charZero_of_charZero K _
  letI : Algebra L M := Algebra.compHom (M) (algebraMap L K)
  wittOrder p k (componentNormOver (X := ↥(M)) alg i.embedding Q.embedding x)

local notation "o" => Q.fieldOrder D U i t hD
omit [IsCMField L] [Module.Finite ℚ A] in
include hreg in
theorem fieldOrder_eq (x : J ⊗[ℚ] M) : o x = Q.sectionOrder D U i (j x) := by
  let alg : Algebra ℚ (M) := inferInstance
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let : CharZero (M) := Algebra.charZero_of_charZero K _
  let : Algebra L M := Algebra.compHom (M) (algebraMap L K)
  let : IsScalarTower L K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact congrArg (wittOrder p k) (sectionNorm_subfield_over (D := D) alg i.embedding Q.embedding (M).val
    (regular_field_degree D U t hD hreg) x).symm

variable {D U} {nfun : (K →+* ℂ) → ℕ}
    (hi : ∀ x, C.map (U.embedding x) = algebraMap (FractionRing (WittVector p k)) (AlgebraicClosure (FractionRing (WittVector p k))) (i.embedding x))
    (h : HasVirtualCocharacter U B nfun t.delta) (he : Even (Module.finrank ℚ E * n))
local notation "H" => (∑ s, (nfun (Φ s) : ℤ))

include hi h he hreg in
theorem returned_field_order (a : VirtualWitt.ReturnedFactors U t hm) :
    (frobeniusPerm L p θ τ = τ → o a.frob.val = -H) ∧
    (frobeniusPerm L p θ τ ≠ τ → Even (o a.frob.val + H + o a.pair.val)) := by
  rw [Q.fieldOrder_eq D U i t hD hreg, Q.fieldOrder_eq D U i t hD hreg,
    a.frob_eq, a.pair_eq]
  exact Q.returned_order i hi h he (w)

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
