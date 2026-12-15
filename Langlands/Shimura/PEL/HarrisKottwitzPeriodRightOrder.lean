import Langlands.Shimura.PEL.HarrisKottwitzReferenceRightOrder
import Langlands.Shimura.PEL.HarrisKottwitzPeriodDescent
import Langlands.Shimura.PEL.HarrisKottwitzPeriodReference
import Langlands.Shimura.PEL.HarrisKottwitzPositionLattice

/-! # The right order of the period lattice and the geometric matrix test -/
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open KottwitzLocal KottwitzDual KottwitzUnramified KottwitzUnramified.PadicCharts
open AlgebraInvolution hiding map_one map_mul
open scoped KottwitzLocal
private local instance (v : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}

private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "B" => (ℚ_[p] ⊗[ℚ] A)
section Extension
variable {r : ℕ} (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "V" => (J ⊗[ℚ] A)
local notation "ι" => IsScalarTower.toAlgHom ℚ ℚ_[p] J
local notation "f" => (changeCoefficients (A := A) ι)
local notation "Φ" => changeCoefficients (A := A) (U.frobenius.toAlgHom.restrictScalars ℚ)
local notation "Λ" => periodReference U Dat

/-- The subalgebra acting on the period lattice by right multiplication. -/
def periodRightOrder (Dat : HarrisKottwitzPrimeLocalDatum D C p) : Subalgebra O V :=
  regularOrder (periodReference U Dat)

theorem base_mem_periodReference (x : B) : f x ∈ Λ ↔ x ∈ Dat.lattice := by
  have hw (y : B) (hy : y ∈ Dat.lattice) : f y ∈ Λ :=
    Submodule.subset_span (Set.mem_image_of_mem (f) hy)
  refine ⟨fun hx => (Dat.lattice_selfDual x).mpr ?_, hw x⟩
  intro y hy
  obtain ⟨a, ha⟩ := (reference_selfDual U _).mp hx _ (hw y hy)
  let z := D.harrisHodgePELFormBaseChange C ℚ_[p] x y
  have hz : ι z = a.val := by
    exact ((D.harrisHodgePELAlgebra C).tracePairingBaseChange_changeCoefficients
       (D.harrisHodgePELUnit C)⁻¹ ι x y).trans ha.symm
  have h : U.embedding (algebraMap ℚ_[p] J z) ∈ geometricIntegers p := by
    change U.embedding (ι z) ∈ geometricIntegers p
    rw [hz]; exact a.property
  rw [AlgHom.commutes, mem_geometricIntegers_iff_norm_le_one, norm_algebraMap'] at h
  exact ⟨⟨z, h⟩, rfl⟩

private theorem periodFrob_base (x : B) : Φ (f x) = f x := by
  have h : (U.frobenius.toAlgHom.restrictScalars ℚ).comp ι = ι :=
    AlgHom.ext fun a => U.frobenius.commutes a
  rw [← AlgHom.comp_apply, ← changeCoefficients_comp, h]

theorem periodFrob_reference (x : V) (hx : x ∈ Λ) : Φ x ∈ Λ := by
  change x ∈ Submodule.span O (f '' (Dat.lattice : Set B)) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    rw [periodFrob_base, base_mem_periodReference]; exact hz
  | zero => rw [map_zero]; exact (Λ).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Λ).add_mem hx hy
  | smul a y _ hy =>
    change Φ (a.val • y) ∈ Λ
    rw [coefficient_smul]
    exact (Λ).smul_mem (integerFrob U a) hy

private theorem rightOrder_of_base (x : V) (hx : ∀ y ∈ Dat.lattice, f y * x ∈ Λ) :
    x ∈ periodRightOrder U Dat := by
  intro z hz
  change z ∈ Submodule.span O (f '' (Dat.lattice : Set B)) at hz
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨w, hw, rfl⟩ := hy; exact hx w hw
  | zero => rw [zero_mul]; exact (Λ).zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact (Λ).add_mem ha hb
  | smul a y _ hy => rw [smul_mul_assoc]; exact (Λ).smul_mem a hy

theorem base_mem_periodRightOrder (x : B) :
    f x ∈ periodRightOrder U Dat ↔ x ∈ regularOrder Dat.lattice := by
  constructor
  · intro hx y hy
    rw [← base_mem_periodReference U, map_mul]
    exact hx _ ((base_mem_periodReference U y).mpr hy)
  · intro hx
    apply rightOrder_of_base
    intro y hy
    rw [← map_mul, base_mem_periodReference]
    exact hx y hy

theorem periodFrob_rightOrder (x : V) (hx : x ∈ periodRightOrder U Dat) :
    Φ x ∈ periodRightOrder U Dat := by
  apply rightOrder_of_base
  intro y hy
  have h := periodFrob_reference U _ (hx _ ((base_mem_periodReference U y).mpr hy))
  rwa [map_mul, periodFrob_base] at h
end Extension

variable [Module.Finite ℚ A] [IsCMField K]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
local notation "J" => T.extension.field.Carrier
local notation "V" => (J ⊗[ℚ] A)
local notation "ι" => IsScalarTower.toAlgHom ℚ ℚ_[p] J
local notation "f" => (changeCoefficients (A := A) ι)
local notation "e" => T.extension.embedding.restrictScalars ℚ

omit [Module.Finite ℚ A] [IsCMField K] in
theorem base_mem_testOrder (x : B) : f x ∈ testOrder T ↔ x ∈ chartOrder c.charts := by
  let β := (baseFieldEquiv p).symm.toAlgHom
  have he : (e).comp ι = (baseEmbedding p).comp β := by
    ext a
    change T.extension.embedding (algebraMap ℚ_[p] J a) =
      algebraMap ℚ_[p] (PadicAlgCl p) ((baseFieldEquiv p) ((baseFieldEquiv p).symm a))
    rw [AlgHom.commutes, AlgEquiv.apply_symm_apply]
  rw [mem_chartOrder]
  change (∀ i k l, T.geometric.coordinates (changeCoefficients e (f x)) i k l ∈ geometricIntegers p) ↔ _
  rw [← AlgHom.comp_apply, ← changeCoefficients_comp, he, changeCoefficients_comp, AlgHom.comp_apply]
  let y := changeCoefficients β x
  have hy : chartEquiv c.charts y = padicMatrixChart c.charts x := rfl
  constructor
  · intro hx w k l
    obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
    have hi := hx i k l
    rw [T.geometric.extendsChart, hy] at hi
    exact (T.geometric.integers i _).mp hi
  · intro hx i k l
    rw [T.geometric.extendsChart, hy]
    exact (T.geometric.integers i _).mpr (hx (harrisPlace p θ i) k l)

/-- The extension order of the matrix test is exactly the right order in
coefficient coordinates on the Harris period lattice. -/
theorem periodRightOrder_eq (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (he : c.level = Kp.level.subgroup) :
    (periodRightOrder T.extension Dat).toSubmodule = testOrder T := by
  have h (x : B) : f x ∈ (periodRightOrder T.extension Dat).toSubmodule ↔ f x ∈ testOrder T := by
    change f x ∈ periodRightOrder T.extension Dat ↔ _
    rw [base_mem_periodRightOrder, referenceRightOrder_eq Kp c he, base_mem_testOrder]
  exact le_antisymm
    (periodOrder_le T.extension _ _ (periodFrob_rightOrder T.extension) (fun x => (h x).mp))
    (periodOrder_le T.extension _ _ (fun x => (frobenius_mem_testOrder T x).mpr) (fun x => (h x).mpr))

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
