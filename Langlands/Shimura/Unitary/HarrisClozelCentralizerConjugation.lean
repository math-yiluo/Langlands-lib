import Langlands.Shimura.Unitary.HarrisClozelCentralizerModel
import Langlands.Shimura.Unitary.UnitaryChartCentralizerConj

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Langlands.GroupScheme Langlands.TraceFormula
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma
variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra ℚ A]
local notation "Fp" => BaseField p
local notation "Test" => CommAlgCat.{0} (CommRingCat.of Fp)
local notation "B" => Fp ⊗[ℚ] A
local notation "BR" R:max => (Fp ⊗[Fp] R) ⊗[ℚ] A

private def testMap {R R' : Test} (f : R ⟶ R') : (BR R)ˣ →* (BR R')ˣ :=
  Units.map (AlgebraInvolution.changeCoefficients (A := A)
    ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ)).toMonoidHom

private theorem testMap_testUnit {R R' : Test} (f : R ⟶ R') (z : Bˣ) :
    testMap f (testUnit R z) = testUnit R' z := by
  let a := (Algebra.TensorProduct.includeLeft : Fp →ₐ[Fp] Fp ⊗[Fp] R).restrictScalars ℚ
  let b := (Algebra.TensorProduct.includeLeft : Fp →ₐ[Fp] Fp ⊗[Fp] R').restrictScalars ℚ
  let g := (Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ
  apply Units.ext
  change AlgebraInvolution.changeCoefficients g (AlgebraInvolution.changeCoefficients a z.val) =
    AlgebraInvolution.changeCoefficients b z.val
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp]
  have he : g.comp a = b := by
    ext x
    change x ⊗ₜ[Fp] f.hom 1 = x ⊗ₜ[Fp] (1 : R')
    rw [map_one]
  rw [he]

private def restrictConj {G : Type*} [Group G] {C C' : Subgroup G} (h : G)
    (he : ∀ z, MulAut.conj h z ∈ C' ↔ z ∈ C) : C ≃* C' where
  toFun z := ⟨MulAut.conj h z.val, (he _).2 z.property⟩
  invFun z := ⟨(MulAut.conj h).symm z.val, (he _).1 (by rw [MulEquiv.apply_symm_apply]; exact z.2)⟩
  left_inv z := Subtype.ext ((MulAut.conj h).symm_apply_apply _)
  right_inv z := Subtype.ext ((MulAut.conj h).apply_symm_apply _)
  map_mul' z z' := Subtype.ext (map_mul (MulAut.conj h) _ _)

/-- Conjugate the affine point coordinates, keeping the model group unchanged. -/
def conjugateChartModel {C C' : ∀ R : Test, Subgroup (BR R)ˣ}
    (M : CentralizerModelOn C) (h : Bˣ)
    (he : ∀ (R : Test) z, MulAut.conj (testUnit R h) z ∈ C' R ↔ z ∈ C R) :
    CentralizerModelOn C' where
  group := M.group
  affine := M.affine
  reductive := M.reductive
  points R := (M.points R).trans (restrictConj (testUnit R h) (he R))
  naturality {R R'} f z := by
    change MulAut.conj (testUnit R' h) (M.points R' ((algSpec (CommRingCat.of Fp)).map f.op ≫ z)).val =
      testMap f (MulAut.conj (testUnit R h) (M.points R z).val)
    rw [M.naturality, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
      testMap_testUnit]
    rfl

section Conjugation
variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Algebra E A] [Algebra K A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  {gamma : UnitaryPoints p D}

local notation "σ" => D.rationalInvolution
local notation "σ₀" => (σ).baseChange Fp
local notation "σR" R:max => (σ).baseChange (Fp ⊗[Fp] R)
local notation "u" R:max x:max => testUnit R (unitaryUnit p D x)

omit [IsScalarTower ℚ K A] in
private theorem testUnit_units (R : Test) (z : Bˣ) :
    testUnit R ((σ₀).units z) = (σR R).units (testUnit R z) := by
  apply Units.ext
  exact (σ).changeCoefficients_involution
    ((Algebra.TensorProduct.includeLeft : Fp →ₐ[Fp] Fp ⊗[Fp] R).restrictScalars ℚ) z.val

private theorem testUnit_unitary (R : Test) (x : UnitaryPoints p D) :
    (σR R) (u R x).val = ((u R x)⁻¹ : (BR R)ˣ).val := by
  have h := testUnit_units (D := D) R (unitaryUnit p D x)
  rw [unitaryUnit_units, map_inv] at h
  exact congrArg Units.val h.symm

omit [IsScalarTower ℚ K A] in
private theorem testUnit_twistedNorm (R : Test) (z : Bˣ) :
    testUnit R ((σ₀).twistedNorm z) = (σR R).twistedNorm (testUnit R z) := by
  change testUnit R (z * (σ₀).units z⁻¹) = testUnit R z * (σR R).units (testUnit R z)⁻¹
  rw [map_mul, testUnit_units (D := D), map_inv]

private theorem mem_unitaryCentralizerOn_iff (R : Test) (x : UnitaryPoints p D) (z : (BR R)ˣ) :
    z ∈ unitaryCentralizerOn D x R ↔ Commute z (u R x) ∧ z.val * (σR R) z.val = 1 := by
  rw [unitaryCentralizerOn, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    AlgebraInvolution.mem_unitary_iff, and_comm]
  rfl

/-- The commutant of the reference unit is commutative after every affine test. -/
def HasCommutativeTestCentralizers (gamma : UnitaryPoints p D) : Prop :=
  ∀ (R : Test) {x y : BR R}, Commute (u R gamma).val x → Commute (u R gamma).val y → Commute x y

/-- Chart conjugation identifies the ordinary test subgroups. -/
theorem chartConjugation_ordinaryTest (hc : HasCommutativeTestCentralizers gamma)
    {x : UnitaryPoints p D} {h : LinearPoints K n p}
    (hh : h * chartUnit c gamma * h⁻¹ = chartUnit c x) (R : Test) (z : (BR R)ˣ) :
    MulAut.conj (testUnit R (linearUnit c h)) z ∈ unitaryCentralizerOn D x R ↔
      z ∈ unitaryCentralizerOn D gamma R := by
  let k := testUnit R (linearUnit c h)
  have hv : MulAut.conj k (u R gamma) = u R x := by
    simpa only [k, MulAut.conj_apply, map_mul, map_inv] using
      congrArg (testUnit R) (chartConjugation_unit c hh)
  have hi : (σR R).twistLinear 1 (MulAut.conj k (u R gamma)).val =
      ((MulAut.conj k (u R gamma))⁻¹ : (BR R)ˣ).val := by
    rw [hv, twistLinear_one_eq]
    exact testUnit_unitary R x
  rw [mem_unitaryCentralizerOn_iff, mem_unitaryCentralizerOn_iff, ← hv]
  simpa only [twistLinear_one_eq] using unitConjugation_unitary_iff (σR R)
    (y := z) (testUnit_unitary R gamma) hi (hc R)

/-- Chart conjugation to a norm identifies the ordinary and twisted test subgroups. -/
theorem chartConjugation_twistedTest (hc : HasCommutativeTestCentralizers gamma)
    {δ h : LinearPoints K n p} (hh : h * chartUnit c gamma * h⁻¹ = twistedNorm c δ)
    (R : Test) (z : (BR R)ˣ) :
    MulAut.conj (testUnit R (linearUnit c h)) z ∈ linearCentralizerOn c δ R ↔
      z ∈ unitaryCentralizerOn D gamma R := by
  let k := testUnit R (linearUnit c h)
  let d := testUnit R (linearUnit c δ)
  have hv : MulAut.conj k (u R gamma) = (σR R).twistedNorm d := by
    simpa only [k, d, MulAut.conj_apply, map_mul, map_inv, testUnit_twistedNorm (D := D)] using
      congrArg (testUnit R) (chartConjugation_norm c hh)
  have hi : (σR R).twistLinear d (MulAut.conj k (u R gamma)).val =
      ((MulAut.conj k (u R gamma))⁻¹ : (BR R)ˣ).val := by
    rw [hv]
    exact (σR R).twistLinear_twistedNorm d
  rw [mem_unitaryCentralizerOn_iff]
  refine ((σR R).mem_twistedCentralizer_iff_norm d (MulAut.conj k z)).trans ?_
  rw [← hv]
  exact unitConjugation_unitary_iff (σR R) (testUnit_unitary R gamma) hi (hc R)

end Conjugation
end Langlands.Shimura.HarrisClozel
