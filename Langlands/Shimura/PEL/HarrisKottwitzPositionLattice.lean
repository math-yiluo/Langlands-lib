import Langlands.Shimura.PEL.HarrisKottwitzPositionCocharacter
import Langlands.Shimura.Unitary.KottwitzChartLevelTopologyProof
import Langlands.Shimura.Coefficients.LatticeTopologyProof
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof

/-! # The matrix order as a lattice for the Hodge test -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open _root_.Topology Filter
open private compact_span_sup_fg from Langlands.Shimura.Coefficients.LatticeTopologyProof
open private matrixOrder_isOpen_isCompact from Langlands.Shimura.Unitary.KottwitzChartLevelTopologyProof

private theorem compact_open_lattice {F W : Type} [NontriviallyNormedField F]
    [AddCommGroup W] [Module F W] [Module.Finite F W] [TopologicalSpace W]
    [IsModuleTopology F W] (O : Subring F) (hO : IsOpen (O : Set F))
    (Λ : Submodule O W) (ho : IsOpen (Λ : Set W)) (hc : IsCompact (Λ : Set W)) :
    Λ.FG ∧ Submodule.span F (Λ : Set W) = ⊤ := by
  classical
  let := IsModuleTopology.toContinuousSMul F W
  let := IsModuleTopology.isTopologicalAddGroup F W
  let b := Module.finBasis F W
  have h (i : Fin (Module.finrank F W)) : ∀ᶠ a : F in 𝓝[≠] 0, a • b i ∈ Λ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (continuous_id.smul (continuous_const (y := b i))).continuousAt
      (ho.mem_nhds (by simp))
  obtain ⟨a, ha, hmem⟩ := (eventually_mem_nhdsWithin.and (eventually_all.mpr h)).exists
  change a ≠ 0 at ha
  let S := Submodule.span O (Set.range fun i => a • b i)
  have hs : S ≤ Λ := Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have gen (x : W) : ∑ i, (b.repr x i / a) • (a • b i) = x := by
    simp only [smul_smul, div_mul_cancel₀ _ ha, b.sum_repr]
  constructor
  · have hsopen : IsOpen (S : Set W) := by
      apply S.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      have hn (i : Fin (Module.finrank F W)) : ∀ᶠ x in 𝓝 (0 : W), b.repr x i / a ∈ O := by
        have hcont : Continuous fun x => b.repr x i / a :=
          (IsModuleTopology.continuous_of_linearMap (b.coord i)).div_const _
        exact hcont.continuousAt (hO.mem_nhds (by simp))
      filter_upwards [eventually_all.mpr hn] with x hx
      change x ∈ S
      rw [← gen x]
      exact S.sum_mem fun i _ => S.smul_mem (⟨_, hx i⟩ : O)
        (Submodule.subset_span (Set.mem_range_self i))
    have hfg := compact_span_sup_fg S (Submodule.fg_span (Set.finite_range _)) hsopen _ hc
    rwa [Submodule.span_eq, sup_eq_right.mpr hs] at hfg
  · apply top_unique
    intro x _
    rw [← gen x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem i))

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct KottwitzLocal
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
variable [Module.Finite ℚ A] [IsCMField K]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

private local instance (X : PadicField.{0} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "J" => T.extension.field.Carrier
local notation "G" => T.ExtensionPoints
local notation "emb" => T.extension.embedding.restrictScalars ℚ
local notation "V" => (J ⊗[ℚ] A)
local notation "B" => T.geometric
local notation "O" => virtualIntegers T.extension
local notation "R" => matrixOrder B emb
local notation "hn" => (Nat.zero_lt_one.trans D.rank_gt_one)

/-- The extension matrix order, as a module over the integers of the test field. -/
def testOrder : Submodule O V where
  carrier := R
  zero_mem' := (R).zero_mem
  add_mem' := (R).add_mem
  smul_mem' a x hx := by
    change ∀ i k l, (B).coordinatesOver emb ((a : J) • x) i k l ∈ geometricIntegers p
    intro i k l
    rw [(B).coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact (geometricIntegers p).mul_mem a.property (hx i k l)

theorem testOrder_lattice : (testOrder T).FG ∧ Submodule.span J (testOrder T : Set V) = ⊤ := by
  let := T.extension.field.canonicalNormedField
  let := T.extension.field.canonicalNormedAlgebra
  let : TopologicalSpace V := moduleTopology J V
  let : IsModuleTopology J V := ⟨rfl⟩
  have hO : IsOpen (O : Set J) := by
    rw [show (O : Set J) = (T.extension.field.canonicalTopologicalData.Integers : Set J) from
      Set.ext fun x => (extension_mem_integers_iff T x).symm]
    exact T.extension.field.canonicalTopologicalData.isOpen_integers
  obtain ⟨ho, hc⟩ := matrixOrder_isOpen_isCompact B T.extension.embedding
  exact compact_open_lattice O hO (testOrder T) ho hc

open AlgebraInvolution (changeCoefficients changeCoefficients_id changeCoefficients_comp)
local notation "σ" => T.extension.frobenius.restrictScalars ℚ
local notation "F" => changeCoefficients (σ).toAlgHom

theorem frobenius_mem_testOrder (x : V) : F x ∈ testOrder T ↔ x ∈ testOrder T := by
  have h (i : K →+* ℂ) (a b : Fin n) :
      (B).coordinatesOver emb x (frobeniusPerm K p θ i) a b ∈ geometricIntegers p ↔
        (B).coordinatesOver emb (F x) i a b ∈ geometricIntegers p := by
    have he := (B).coordinates_galois hn (geometricFrobenius p) (changeCoefficients emb (changeCoefficients (T.extension.frobenius.toAlgHom.restrictScalars ℚ) x)) i a b
    rw [GeometricChart.galoisCMEmbeddingPerm_frobenius, changeCoefficients_frobenius_embedding T x] at he
    exact (iff_of_eq (congrArg (fun z => z ∈ geometricIntegers p) he)).trans
      (algEquiv_mem_geometricIntegers_iff _ _)
  constructor
  · intro hx i a b
    obtain ⟨i, rfl⟩ := (frobeniusPerm K p θ).surjective i
    exact (h i a b).mpr (hx i a b)
  · intro hx i a b
    exact (h i a b).mp (hx _ a b)

private theorem frobenius_surj (x : V) : ∃ z : V, F z = x := by
  refine ⟨changeCoefficients (σ).symm.toAlgHom x, ?_⟩
  rw [← AlgHom.comp_apply, ← changeCoefficients_comp,
    show (σ).toAlgHom.comp (σ).symm.toAlgHom = AlgHom.id ℚ J from
      AlgHom.ext fun a => (σ).apply_symm_apply a, changeCoefficients_id]
  rfl

private theorem test_representative_mem : T.representative.val.1.val ∈ R := by
  intro i k l
  change pointMatrices B emb T.representative i k l ∈ geometricIntegers p
  rw [T.representative_spec.2, Matrix.diagonal_apply]
  split
  · exact (geometricIntegers p).pow_mem (natCast_mem (geometricIntegers p) p) _
  · exact (geometricIntegers p).zero_mem

/-- The order expands under the semilinear action of an integral point. -/
theorem testOrder_subset_phi {δ : G} (h : δ.val.1.val ∈ R) :
    (testOrder T : Set V) ⊆ virtualPhi T.extension δ '' (testOrder T : Set V) := by
  intro x hx
  obtain ⟨z, hz⟩ := frobenius_surj T (x * δ.val.1.val)
  refine ⟨z, (frobenius_mem_testOrder T z).mp ?_, ?_⟩
  · rw [hz]
    exact (R).mul_mem hx h
  · change F z * δ.val.1.inv = x
    rw [hz, mul_assoc, δ.val.1.val_inv, mul_one]

variable {T} {δ : T.ExtensionPoints}

/-- A translating point transports a lattice by inverse right multiplication. -/
theorem lattice_of_twisted_integral (y : G) (h : (y⁻¹ * δ * T.twist y).val.1.val ∈ R) :
    HasVirtualLattice (D := D) T.extension δ := by
  let f := LinearMap.mulRight J y.val.1.inv
  let Λ := (testOrder T).map (f.restrictScalars O)
  obtain ⟨hfg, hs⟩ := testOrder_lattice T
  refine ⟨Λ, hfg.map _, ?_, ?_⟩
  · change Submodule.span J (f '' (testOrder T : Set V)) = ⊤
    rw [← Submodule.map_span, hs, Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨x * y.val.1.val, by change x * _ * _ = _; rw [mul_assoc, y.val.1.val_inv, mul_one]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := testOrder_subset_phi T (δ := y⁻¹ * δ * T.twist y) h hx
    refine ⟨f z, ⟨z, hz, rfl⟩, ?_⟩
    change F (z * y.val.1.inv) * δ.val.1.inv = F z * ((y⁻¹ * δ * T.twist y)⁻¹).val.1.val * y.val.1.inv
    rw [map_mul, mul_inv_rev, mul_inv_rev, inv_inv]
    change _ = F z * (F y.val.1.inv * (δ.val.1.inv * y.val.1.val)) * y.val.1.inv
    simp only [mul_assoc, y.val.1.val_inv, mul_one]

/-- The unshifted Hodge double coset already implies the lattice condition. -/
theorem lattice_of_test_coset (y : G) (k l : T.extensionSubgroup)
    (he : y⁻¹ * δ * T.twist y = k.val * T.representative * l.val) :
    HasVirtualLattice (D := D) T.extension δ := by
  apply lattice_of_twisted_integral (T := T) (δ := δ) y
  rw [he]
  exact (R).mul_mem ((R).mul_mem k.property.1 (test_representative_mem T)) l.property.1

end Langlands.Shimura.PEL.KottwitzPointCount
