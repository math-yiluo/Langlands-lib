import Langlands.Global.HermitianWeightedPlane
import Langlands.Global.HermitianRealSection
import Langlands.Global.HermitianTubeDifferential
import Langlands.Global.HermitianSplitGram

/-! # Real plane tubes with a common transverse observation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module Filter Topology Set MeasureTheory
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
    {θ : AlgebraInvolution ℚ D}
local notation "A" => ℝ ⊗[ℚ] D
local notation "X" => planeSpaceOver ι D ℝ
local notation "P" => ((ι → A) × θ.realSkew × Aˣ)
local notation "ρ" => θ.baseChange ℝ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

section Section
variable (c : ι → D) (hc : ∀ i, θ (c i) = c i) (u : ι → ℝ ⊗[ℚ] D)
local notation "W" => realPlaneSection θ c hc
local notation "G" => planeIsometriesOver θ c ℝ

omit [Module.Finite ℚ D] [DecidableEq ι] in
theorem planeRead_realPlaneSection (p : P) (x : Option ι → A) (v : X) :
    planeRead (v - planeTest u x) = planeRead (v - (W p).val (planeTest u x)) := by
  funext i
  cases i <;> simp [planeRead,realPlaneSection_apply,planeTest]

omit [Module.Finite ℚ D] [DecidableEq ι] in
theorem realPlaneSection_center (x : Option ι → A) :
    (W (0,0,1)).val (planeTest u x) = planeTest u x := by
  simp [realPlaneSection_apply,planeTest,diagonalPair]
  rfl

end Section

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [Nontrivial B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
    {e f : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D} {k : Option ι → Dˣ}
    (ht : IsFrameAdjoint σ (a:B) τ) (h : IsDiagonalChart τ θ f d) (b : D)
    (hb : b + θ b = d none)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (β : E ≃ₗ[ℝ] σ.realSkew)
local notation "U" => ℝ ⊗[ℚ] B
private local instance : TopologicalSpace U := moduleTopology ℝ U
private local instance : IsModuleTopology ℝ U := ⟨rfl⟩
private local instance : NormedRing U := BaseChange.finiteAlgebraNormedRing ℝ U
private local instance : NormedAlgebra ℝ U := BaseChange.finiteAlgebraNormedAlgebra ℝ U
local notation "c" => (d ∘ some)
local notation "G" => planeIsometriesOver θ c ℝ
local notation "K" => extendedPlaneStabilizer θ c b ℝ
local notation "Φ" => ht.planeFactorEquiv h b hb ℝ
local notation "incl" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] U)
local notation "ha" => ht.unit.map incl
local notation "tw" => ht.lineTwist (a := a)
local notation "l" => IsFrameLineTwist.lineExp (tw) (ha) β

/-- Exponentiate in line coordinates and include into the real plane group. -/
def IsFrameAdjoint.realPlaneExp (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ f d) (b : D) (hb : b + θ b = d none) (β : E ≃ₗ[ℝ] σ.realSkew)
    (z : E) : planeIsometriesOver θ (d ∘ some) ℝ :=
  (ht.planeFactorEquiv h b hb ℝ ((ht.lineTwist (a := a)).lineExp
    (ht.unit.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] (ℝ ⊗[ℚ] B))) β z)).val
local notation "r" => ht.realPlaneExp a h b hb β

theorem IsFrameAdjoint.realPlaneExp_zero : r 0 = 1 := by
  unfold IsFrameAdjoint.realPlaneExp
  rw [((tw).lineExp_variation (ha) β).1,_root_.map_one]
  rfl

theorem IsFrameAdjoint.continuous_realPlaneExp : Continuous (r) := by
  have hl : Continuous (l) := ((tw).lie (ha)).continuous_expG.comp
    (((tw).skewEquiv (ha)).continuous_of_finiteDimensional.comp β.continuous_of_finiteDimensional)
  exact continuous_subtype_val.comp ((Φ).continuous.comp hl)

theorem IsFrameAdjoint.realPlaneExp_nhds : map (r) (𝓝 0) = 𝓝[(K : Set G)] 1 := by
  change map (Subtype.val ∘ (Φ) ∘ (l)) (𝓝 0) = _
  have hΦ : map (Φ) (𝓝 1) = 𝓝 (Φ 1) := (Φ).toHomeomorph.map_nhds_eq 1
  rw [← map_map,← map_map,(tw).lineExp_nhds (ha) β,hΦ]
  change map Subtype.val (𝓝 (Φ 1)) = _
  rw [_root_.map_one,IsEmbedding.subtypeVal.map_nhds_eq,Subtype.range_val]
  rfl

variable (hc : ∀ j, θ (d (some j)) = d (some j))
    (i : rationalLevels θ) (hi : b = planeParameter θ i)
local notation "W" => realPlaneSection θ c hc

include hi in
theorem IsFrameAdjoint.isOrbitTube (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew)
    (dy : Measure (ℝ ⊗[ℚ] D)ˣ) :
    IsOrbitTube (K).subtype (planeFactorProjection θ c b ℝ) (r) (W)
      (realPlaneMeasure θ c dx dw dy i) (dx.prod (dw.prod dy)) :=
  isOrbitTube_realPlane θ c hc i b hi (r) (ht.continuous_realPlaneExp h b hb β)
    (fun z => (Φ (l z)).property) dx dw dy

local notation "cs" => (fun j => (1:ℝ) ⊗ₜ[ℚ] d (some j))
local notation "bs" => (1:ℝ) ⊗ₜ[ℚ] b
local notation "M" => gramRows e k ℝ
local notation "J" => LinearMap.comp (M) (ContinuousLinearMap.toLinearMap (frameBallSkew σ β))

include hi in
/-- With a reference Gram matrix the same test and left inverse work across
different line parameters, provided the weighted chart identity holds. -/
theorem IsWeightedGramChart.isTubeChart (hw : IsWeightedGramChart e k (a:B) f d)
    (u : ι → ℝ ⊗[ℚ] D) (hu : ∀ j, cs j * u j = 1) :
    IsTubeChart (W) (0,0,1) (tubeObservation (J) (planeBlockEntries θ c ℝ u))
      (orbitTubeMap (r) (W)) := by
  let R (p : P) (j : Option ι) := planeDualColumn (ρ) cs bs
    ((W p).val (planeTest u (Pi.single j 1)))
  let F (z : E) := (l z).val.val - 1
  have hl := (tw).lineExp_variation (ha) β
  have hF : HasFDerivAt F (frameBallLine σ a β (ha)) 0 := hl.2.hasFDerivAt.sub_const _
  have hj : Function.Injective (J) := (gramRows_injective e k ℝ).comp
    (fun _ _ hxy => β.injective (Subtype.ext hxy))
  refine IsTubeChart.of_columns (fun p => ?_)
    (map_nhds_realPlaneTube θ c hc i b hi (r) (ht.realPlaneExp_nhds h b hb β)
      (ht.realPlaneExp_zero h b hb β)) (show F 0 = 0 by simp [F,hl.1]) hF hj
    ((M).comp (LinearMap.mulLeft ℝ (realLevel σ a))) ?_ R ?_ ?_ ?_
  · simp only [orbitTubeMap,ht.realPlaneExp_zero h b hb β,one_mul]
  · intro z
    change M (realLevel σ a * (↑(ha).unit⁻¹ * frameBallSkew σ β z)) = M (frameBallSkew σ β z)
    rw [← mul_assoc,show realLevel σ a * (↑(ha).unit⁻¹:U) = 1 from (ha).unit.mul_inv,one_mul]
  · intro j t
    have hW : Continuous fun p : P => (W p).val (planeTest u (Pi.single j 1)) :=
      (continuous_pairingIsometry_eval ℝ _ _).comp (continuous_realPlaneSection θ c hc)
    cases t with
    | none => exact (continuous_const.mul hW.snd.fst).add hW.snd.snd
    | some t => exact continuous_const.mul ((continuous_apply t).comp hW.fst)
  · intro j
    unfold R
    rw [realPlaneSection_center,planeDualColumn_test (ρ) bs hu]
  · intro z p t j
    change planeRead ((Φ (l z)).val.val ((W p).val (planeTest u (Pi.single j 1))) -
      planeTest u (Pi.single j 1)) t = _
    rw [planeRead_realPlaneSection c hc u p,hw.displacement ht h b hb ℝ,planeRead_insert]
    rfl

end Langlands.Global.WeilSiegel
