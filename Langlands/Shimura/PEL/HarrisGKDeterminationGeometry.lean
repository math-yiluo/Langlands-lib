import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Representation.CompactRepresentativeWeights

/-! # The compact factor and multiplier-one exponentials for the Harris pair -/

noncomputable section

open Algebra NumberField Set
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.CompactRepresentativeWeights Langlands.LinearLieGroup

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Places" => E →+* ℝ
local notation "place₀" => C.distinguished
local notation "𝔤₀" => D.realLieAlgebra
local notation "ν'" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "τ" => harrisArchimedeanInvolution n Places place₀
local notation "e" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Mat" => (Places → Matrix (Fin n) (Fin n) ℂ)

local instance : Fintype Places := Fintype.ofFinite Places
local instance : TopologicalSpace B := moduleTopology ℝ B
local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

/-- The multiplier-one part of the centralizer of the Harris homomorphism. -/
def harrisCompactFactor : Subgroup G := D.archimedeanCentralizer C ⊓ (multiplier σ).ker

local notation "K₀" => harrisCompactFactor D C

private theorem continuous_realChart : Continuous (e) := by
  have h : Continuous (D.realMatrixEquiv C) :=
    IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
  exact (((h.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

private theorem continuous_realChart_symm : Continuous (e).symm := by
  have h : Continuous (D.realMatrixEquiv C).symm :=
    (D.realMatrixEquiv C).symm.toLinearMap.continuous_of_finiteDimensional
  exact (((h.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

private theorem mem_compactFactor_iff (g : G) : g ∈ K₀ ↔ e g ∈ harrisCompactPart := by
  change (g ∈ D.archimedeanCentralizer C ∧ multiplier σ g = 1) ↔ _
  rw [mem_harrisCompactPart_iff, D.realSimilitudesEquiv_mem_harrisKInfinity C,
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis]
  rfl

/-- The multiplier-one part of the centralizer is compact in the actual group. -/
theorem compactSpace_harrisCompactFactor : CompactSpace K₀ := by
  apply (isCompact_iff_compactSpace (s := (K₀ : Set G))).mp
  have he : (K₀ : Set G) = (e).symm '' (harrisCompactPart (n := n) (I := Places) (d := place₀) : Set (HarrisRealGroup n Places place₀)) := by
    ext x
    exact (mem_compactFactor_iff D C x).trans
      ⟨fun h => ⟨e x, h, (e).symm_apply_apply x⟩, by
        rintro ⟨y, hy, rfl⟩
        rw [MulEquiv.apply_symm_apply]
        exact hy⟩
  rw [he]
  exact isCompact_harrisCompactPart.image (continuous_realChart_symm D C)

private def matrixCoordinates : Mat ≃ₗ[ℂ] (Places × Fin n × Fin n → ℂ) where
  toFun m p := m p.1 p.2.1 p.2.2
  invFun v i a b := v (i, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def compactMatrixAction : Representation ℂ K₀ (Places × Fin n × Fin n → ℂ) where
  toFun k := (matrixCoordinates (E := E) (n := n)).toLinearMap ∘ₗ
    LinearMap.mulLeft ℂ ((e k.val).1.1 : Mat) ∘ₗ (matrixCoordinates (E := E) (n := n)).symm.toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro v
    simp
  map_mul' k l := by
    apply LinearMap.ext
    intro v
    simp

variable [Module.Finite ℚ A] in
/-- Matrix coefficient weights of finite left-translation span are dense on the compact factor. -/
theorem dense_harrisCompactFactor_finiteWeights :
    Dense (finiteWeights (K := K₀) : Set C(K₀, ℂ)) := by
  let : CompactSpace K₀ := compactSpace_harrisCompactFactor D C
  let b := matrixCoordinates (E := E) (n := n)
  have hk : Continuous (fun k : K₀ => ((e k.val).1.1 : Mat)) :=
    Units.continuous_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      ((continuous_realChart D C).comp continuous_subtype_val)))
  apply dense_finiteWeights (compactMatrixAction D C)
  · intro v
    change Continuous (fun k : K₀ => b (((e k.val).1.1 : Mat) * b.symm v))
    exact b.toLinearMap.continuous_of_finiteDimensional.comp (hk.mul continuous_const)
  · intro k l h
    have hl := LinearMap.congr_fun h (b 1)
    have heq : ((e k.val).1.1 : Mat) = ((e l.val).1.1 : Mat) := by
      apply b.injective
      change b (((e k.val).1.1 : Mat) * b.symm (b 1)) =
        b (((e l.val).1.1 : Mat) * b.symm (b 1)) at hl
      simpa only [LinearEquiv.symm_apply_apply, mul_one] using hl
    have hν (g : K₀) : (τ).multiplier (e g.val) = 1 :=
      (C.realSimilitudesEquiv_multiplier D.totallyRealBasis g.val).trans g.prop.2
    exact Subtype.ext ((e).injective (Subtype.ext (Prod.ext (Units.ext heq)
      ((hν k).trans (hν l).symm))))

/-- Removing the positive central scalar from a centralizer element gives an element of
the multiplier-one compact subgroup. -/
theorem normalized_mem_harrisCompactFactor (k : D.archimedeanCentralizer C) :
    (normalized σ k.val).val ∈ K₀ := by
  let g : harrisKInfinity n Places place₀ := ⟨e k.val,
    (D.realSimilitudesEquiv_mem_harrisKInfinity C _).mpr k.property⟩
  have hp : 0 < (multiplier σ k.val : ℝ) := by
    have h := harrisKInfinity_multiplier_pos n Places place₀ (Nat.zero_lt_of_lt C.rank_gt_one) g
    exact (C.realSimilitudesEquiv_multiplier D.totallyRealBasis k.val) ▸ h
  let r := scale σ k.val
  have hr : r ^ 2 = multiplier σ k.val := by
    apply Units.ext
    change (Real.sqrt |(multiplier σ k.val : ℝ)|) ^ 2 = _
    rw [abs_of_pos hp, Real.sq_sqrt hp.le]
  let a := normalized σ k.val
  have hz (z : Subgroup.center G) : z.val ∈ D.archimedeanCentralizer C := by
    rw [D.archimedeanCentralizer_eq_centralizer C, Subgroup.mem_centralizer_iff]
    intro g _
    exact Subgroup.mem_center_iff.mp z.property g
  change a.val ∈ D.archimedeanCentralizer C ∧ multiplier σ a.val = 1
  refine ⟨(D.archimedeanCentralizer C).mul_mem
    ((D.archimedeanCentralizer C).inv_mem (hz (scalarCentral σ r))) k.property, ?_⟩
  change multiplier σ ((scalarPoint σ r)⁻¹ * k.val) = 1
  rw [_root_.map_mul, map_inv, multiplier_scalarPoint, hr, inv_mul_cancel]

/-- The exponential of a direction in the multiplier kernel has multiplier one. -/
theorem multiplier_pointsExp_of_ker (X : LinearMap.ker ν') :
    multiplier σ (D.pointsExp C X.val) = 1 := by
  apply Units.ext
  change Real.exp (ν' X.val) = 1
  rw [LinearMap.mem_ker.mp X.prop, Real.exp_zero]

/-- The points exponential obeys the one-parameter addition law. -/
theorem pointsExp_smul_add (X : 𝔤₀) (s t : ℝ) :
    D.pointsExp C ((s + t) • X) = D.pointsExp C (s • X) * D.pointsExp C (t • X) := by
  apply ((σ).baseChange ℝ).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  change D.realExp C (((s + t) • X : 𝔤₀) : B) =
    D.realExp C ((s • X : 𝔤₀) : B) * D.realExp C ((t • X : 𝔤₀) : B)
  rw [add_smul]
  exact D.realExp_add_of_commute C (((Commute.refl (X : B)).smul_left s).smul_right t)

/-- Exponentiation intertwines the actual adjoint action and conjugation. -/
theorem pointsExp_realAdjoint (g : G) (X : 𝔤₀) :
    D.pointsExp C (D.realAdjoint g X) = g * D.pointsExp C X * g⁻¹ := by
  apply ((σ).baseChange ℝ).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  exact D.realExp_realAdjoint C g X

omit [IsScalarTower E F A] in
/-- Conjugating a fixed Lie direction varies continuously with the real point. -/
theorem continuous_realAdjoint_fixed (X : 𝔤₀) : Continuous (fun g : G => D.realAdjoint g X) := by
  apply Continuous.subtype_mk
  change Continuous (fun g : G => (g.1.1 : B) * (X : B) * ((g.1.1⁻¹ : Bˣ) : B))
  have hu : Continuous (fun g : G => g.1.1) := continuous_fst.comp continuous_subtype_val
  let : Module.Finite ℚ A := D.finite_rat
  have : ContinuousMul B := ⟨IsModuleTopology.continuous_mul_of_finite ℝ B⟩
  exact ((Units.continuous_val.comp hu).mul continuous_const).mul
    (Units.continuous_val.comp (continuous_inv.comp hu))

/-- The exponential curve of a fixed real Lie direction is continuous. -/
theorem continuous_pointsExp_smul (X : 𝔤₀) : Continuous (fun t : ℝ => D.pointsExp C (t • X)) := by
  let B₁ := D.realMatrixEquiv C
  have he : Continuous (NormedSpace.exp : Mat → Mat) :=
    continuous_iff_continuousAt.mpr fun y => (NormedSpace.exp_analytic (𝕂 := ℝ) y).continuousAt
  have hexp : Continuous (fun t : ℝ => NormedSpace.exp (t • B₁ (X : B))) :=
    he.comp (continuous_id.smul continuous_const)
  have hE : Continuous B₁.symm := B₁.symm.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous (fun t : ℝ => D.realExp C ((t • X : 𝔤₀) : B)) := by
    refine (hE.comp hexp).congr fun t => ?_
    change B₁.symm (NormedSpace.exp (t • B₁ (X : B))) =
      B₁.symm (NormedSpace.exp (B₁ (t • (X : B))))
    rw [map_smul]
  have hi : Continuous (fun t : ℝ => D.realExp C ((-(t • X) : 𝔤₀) : B)) := by
    simpa only [Function.comp_def, neg_smul] using hc.comp continuous_neg
  have hν : Continuous (fun t : ℝ => Real.exp (ν' (t • X))) := by
    simp only [map_smul, smul_eq_mul]
    exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hνi : Continuous (fun t : ℝ => Real.exp (-(ν' (t • X)))) := by
    simp only [map_smul, smul_eq_mul]
    exact Real.continuous_exp.comp (continuous_id.mul continuous_const).neg
  exact ((Units.continuous_iff.mpr ⟨hc, hi⟩).prodMk
    (Units.continuous_iff.mpr ⟨hν, hνi⟩)).subtype_mk _

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem isClosed_matrixUnitary : IsClosed ((τ).unitary : Set Matˣ) := by
  have hτ : Continuous (τ : Mat → Mat) := (τ).linear.continuous_of_finiteDimensional
  rw [show ((τ).unitary : Set Matˣ) = {u : Matˣ | (u : Mat) * τ (u : Mat) = 1} from
    Set.ext (τ).mem_unitary_iff]
  exact isClosed_eq (Units.continuous_val.mul (hτ.comp Units.continuous_val)) continuous_const

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
/-- The exponential directions of the closed matrix unitary group are skew for the
signature adjoint. This follows by differentiating its defining equation. -/
private theorem skew_matrixLie
    (Y : lieSubmodule (τ).unitary (isClosed_matrixUnitary D C)) : τ (Y : Mat) = -(Y : Mat) := by
  let H := isExpLieAlgebra_of_isClosed (τ).unitary (isClosed_matrixUnitary D C)
  let a (t : ℝ) : Mat := ((H.expG (t • Y)).val : Mat)
  have h0 : a 0 = 1 := by
    change NormedSpace.exp ((0 : ℝ) • (Y : Mat)) = 1
    simp
  have ha : HasDerivAt a (Y : Mat) 0 := by
    change HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (Y : Mat))) (Y : Mat) 0
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : Mat) (0 : ℝ)
  have hb : HasDerivAt (fun t => τ (a t)) (τ (Y : Mat)) 0 :=
    ((τ).linear.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 ha
  have h := ha.mul hb
  change HasDerivAt (fun t => a t * τ (a t)) ((Y : Mat) * τ (a 0) + a 0 * τ (Y : Mat)) 0 at h
  have he : (fun t => a t * τ (a t)) = fun _ => (1 : Mat) := funext fun t =>
    ((τ).mem_unitary_iff _).mp (H.expG (t • Y)).property
  rw [he, h0, (τ).apply_one, mul_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const (0 : ℝ) (1 : Mat)))

/-- The multiplier-one subgroup of the actual real group is generated by exponentials
from the real Lie multiplier kernel. -/
theorem multiplier_eq_one_mem_of_exp (S : Subgroup G)
    (hExp : ∀ X : LinearMap.ker ν', D.pointsExp C X.val ∈ S)
    {g : G} (hg : multiplier σ g = 1) : g ∈ S := by
  let j := (e).symm.toMonoidHom.comp (τ).unitaryInclusion
  let T := S.comap j
  let h := isExpLieAlgebra_of_isClosed (τ).unitary (isClosed_matrixUnitary D C)
  have hexp (Y : lieSubmodule (τ).unitary (isClosed_matrixUnitary D C)) : h.expG Y ∈ T := by
    let b := D.realMatrixEquiv C
    let x := b.symm (Y : Mat)
    have hx : x + ((σ).baseChange ℝ) x = algebraMap ℝ B 0 := by
      apply b.injective
      change b (x + ((σ).baseChange ℝ) x) = b (algebraMap ℝ B 0)
      rw [map_add, D.realMatrixEquiv_involution C, AlgEquiv.apply_symm_apply,
        AlgEquiv.commutes, map_zero, skew_matrixLie D C Y, add_neg_cancel]
    let X : 𝔤₀ := ⟨x, 0, hx⟩
    let X₀ : LinearMap.ker ν' := ⟨X, LinearMap.mem_ker.mpr
      (((σ).baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real X hx)⟩
    have he : j (h.expG Y) = D.pointsExp C X₀.val := by
      apply (e).injective
      change e ((e).symm _) = e _
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        change NormedSpace.exp (Y : Mat) = b (D.realExp C x)
        rw [D.realMatrixEquiv_realExp C, AlgEquiv.apply_symm_apply]
      · change 1 = (τ).multiplier (e (D.pointsExp C X₀.val))
        exact ((C.realSimilitudesEquiv_multiplier D.totallyRealBasis _).trans
          (multiplier_pointsExp_of_ker D C X₀)).symm
    change j (h.expG Y) ∈ S
    rw [he]
    exact hExp X₀
  have ho : IsOpen (T : Set (τ).unitary) := by
    have h1 : (1 : (τ).unitary) ∈ (h.chart 1).source := by
      change (((1⁻¹ * 1 : (τ).unitary) : Matˣ) : Mat) ∈ h.nhdOne
      simpa using h.one_mem_nhdOne
    refine Subgroup.isOpen_of_mem_nhds T (g := 1)
      (Filter.mem_of_superset ((h.chart 1).open_source.mem_nhds h1) fun x hx => ?_)
    rw [← (h.chart 1).left_inv hx]
    change 1 * h.expG (h.chart 1 x) ∈ T
    rw [one_mul]
    exact hexp _
  obtain ⟨c, hc, hc0, hc1, hν⟩ := exists_multiplierOne_curve D C g hg
  let z (t : ℝ) : (τ).unitary := (τ).unitaryEquivKernel.symm
    ⟨e (c t), (C.realSimilitudesEquiv_multiplier D.totallyRealBasis (c t)).trans (hν t)⟩
  have hz : Continuous z := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_subtype_val.comp ((continuous_realChart D C).comp hc))
  have hj (t : ℝ) : j (z t) = c t := by
    change (e).symm ((τ).unitaryInclusion (z t)) = c t
    apply (e).injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Subtype.val ((τ).unitaryEquivKernel.apply_symm_apply _)
  have hz0 : z 0 ∈ T := by change j (z 0) ∈ S; rw [hj, hc0]; exact S.one_mem
  have hall : z ⁻¹' (T : Set (τ).unitary) = univ :=
    (isClopen_iff.mp ⟨(Subgroup.isClosed_of_isOpen T ho).preimage hz, ho.preimage hz⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, hz0⟩)
  have hz1 : z 1 ∈ T := by
    change (1 : ℝ) ∈ z ⁻¹' (T : Set (τ).unitary)
    rw [hall]
    exact mem_univ _
  change j (z 1) ∈ S at hz1
  rwa [hj, hc1] at hz1

end Langlands.Shimura.KottwitzReal
