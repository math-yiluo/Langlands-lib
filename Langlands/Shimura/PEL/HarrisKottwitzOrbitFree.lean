import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Shimura.PEL.HarrisKottwitzFiniteOrbitDiagonal
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent

/-! # Freeness of the rational centralizer action at a small tame level -/
noncomputable section

open MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open scoped BigOperators ENNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem stabilizer_torsion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (Λ : Subgroup G) [DiscreteTopology Λ]
    (U : OpenSubgroup G) (hc : IsCompact (U : Set G)) (x : G) (l : Λ)
    (hl : x⁻¹ * l.val * x ∈ U) : IsOfFinOrder (x⁻¹ * l.val * x) := by
  let f := (MulAut.conj x⁻¹).toMonoidHom.comp Λ.subtype
  let S := U.toSubgroup.comap f
  have hf (a : Λ) : f a = x⁻¹ * a.val * x := by simp [f]
  have hs : IsCompact (S : Set Λ) := by
    change IsCompact {a : Λ | f a ∈ U}
    simp_rw [hf]
    exact isCompact_compactOpenOrbitStabilizer Λ Subgroup.isClosed_of_discreteTopology U hc x
  let : Finite S := hs.finite_of_discrete.to_subtype
  have hmem : l ∈ S := show f l ∈ U by rwa [hf]
  rw [← hf]
  exact (f.comp S.subtype).isOfFinOrder (isOfFinOrder_of_finite (⟨l, hmem⟩ : S))

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

local notation "Gaway" => (σ).PrimeToPoints p
local notation "LocalPoint" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable (t : KottwitzTriple D p T.extension.field.Carrier)

local notation "τ" => (σ).similitudeCentralizerInvolution t.rational

variable {T t} {μaway : Measure Gaway}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μp)

namespace RegularTripleOrbitalData

/-- Rational centralizer points acting on the away and crystalline coordinates. -/
def diagonal : Subgroup (Gaway × T.ExtensionPoints) :=
  letI := T.extension.localData.topology
  finiteOrbitDiagonal I.awayEquiv I.atPEquiv

omit [IsScalarTower E K A] in
/-- The projection of the diagonal to any single away place detects the identity. -/
theorem diagonal_one (v : PrimeToFinitePlace p) (l : I.diagonal)
    (hl : DefiniteForms.primeToLocalMap σ p v l.val.1 = 1) : l = 1 := by
  let := T.extension.localData.topology
  rcases l with ⟨_, y, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
  let a := (τ).finiteAdelicDiagonal z
  let b := (localSplit p τ a).2
  change DefiniteForms.primeToLocalMap σ p v (I.awayEquiv b).val = 1 at hl
  let R := FiniteCompletion ℚ v.1
  let f := IsScalarTower.toAlgHom ℚ R (AlgebraicClosure R)
  let e := (σ).similitudeCentralizerPointsEquiv t.rational R
  obtain ⟨g, _, hg⟩ := I.awayEquiv_spec v
  have hconj := hg b
  rw [hl, map_one] at hconj
  have h1 : (σ).pointsMap f (e (DefiniteForms.primeToLocalMap τ p v b)).val = 1 := by
    calc
      _ = g⁻¹ * (g * (σ).pointsMap f (e (DefiniteForms.primeToLocalMap τ p v b)).val * g⁻¹) * g := by group
      _ = 1 := by rw [← hconj]; group
  have h2 : DefiniteForms.primeToLocalMap τ p v b = 1 := by
    apply e.injective
    rw [map_one]
    apply Subtype.ext
    apply (σ).pointsMap_injective (f := f) (algebraMap R (AlgebraicClosure R)).injective
    exact h1.trans (map_one ((σ).pointsMap f)).symm
  have hz : z = 1 := by
    apply (τ).diagonalPoints_injective R
    rw [map_one, ← AlgebraInvolution.finiteLocalMap_diagonal,
      ← DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit τ (Fact.out : p.Prime).ne_zero v]
    exact h2
  subst z
  apply Subtype.ext
  change (twistedCentralizer (MonoidHom.id Gaway) t.away |>.prod
    (twistedCentralizer T.twist t.delta)).subtype
      ((finiteOrbitEquiv I.awayEquiv I.atPEquiv) ((τ).finiteAdelicDiagonal 1)) = 1
  rw [map_one, map_one, map_one]

set_option backward.isDefEq.respectTransparency.types false in

/-- Every stabilizer on the product of the two level quotients is trivial. -/
theorem diagonal_free (U : TameLevel D p) (hU : TameLevelSufficientlySmall D p U) :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    ∀ x : Gaway × T.ExtensionPoints, ∀ l : I.diagonal,
      x⁻¹ * l.val * x ∈ (CompactOpenLevel.inverseOpposite U).openSubgroup.prod
        T.extensionLevel.openSubgroup → l = 1 := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := t2Space_primeToFiniteAdeles p
  let := (σ).points_t2Space (PrimeToFiniteAdeles p)
  let := T.extension.localData.fieldT2
  let := extension_isTopologicalRing T
  let := (σ).points_t2Space T.extension.field.Carrier
  let : DiscreteTopology I.diagonal :=
    finiteOrbitDiagonal_discrete I.awayEquiv I.atPEquiv I.finite I.finiteQuotient
  intro x l hl
  obtain ⟨v, hv⟩ := hU
  let V := CompactOpenLevel.inverseOpposite U
  have hfin := stabilizer_torsion I.diagonal (V.openSubgroup.prod T.extensionLevel.openSubgroup)
    (V.isCompact.prod T.extensionLevel.isCompact) x l hl
  let f := DefiniteForms.primeToLocalMap σ p v
  let y := x.1⁻¹ * l.val.1 * x.1
  have hy : IsOfFinOrder (f y) := by
    have h := (MonoidHom.fst Gaway T.ExtensionPoints).isOfFinOrder hfin
    change IsOfFinOrder y at h
    exact f.isOfFinOrder h
  have hmem : y ∈ V.subgroup := hl.1
  have hmem' : MulOpposite.op y⁻¹ ∈ U.subgroup := hmem
  have hloc : f y⁻¹ = 1 := hv (MulOpposite.op y⁻¹) hmem'
    (show IsOfFinOrder (f y⁻¹) by rw [map_inv]; exact isOfFinOrder_inv_iff.mpr hy)
  apply I.diagonal_one v l
  change f l.val.1 = 1
  rw [map_inv, inv_eq_one] at hloc
  change f (x.1⁻¹ * l.val.1 * x.1) = 1 at hloc
  rw [map_mul, map_mul, map_inv] at hloc
  calc
    _ = f x.1 * ((f x.1)⁻¹ * f l.val.1 * f x.1) * (f x.1)⁻¹ := by group
    _ = 1 := by rw [hloc]; group

end RegularTripleOrbitalData
end Langlands.Shimura.PEL.KottwitzPointCount
