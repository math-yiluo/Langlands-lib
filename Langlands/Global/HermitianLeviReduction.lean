import Langlands.Global.HermitianLeviFactor

/-! # Phase reduction with one rational diagonal -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
local notation "H" => FramePhasePerm (B := B)
variable (σ : AlgebraInvolution ℚ B) [IsSimpleRing B] {r : ℕ}
    (c : Basis (Fin r) ℚ (rationalLevels σ))

/-- Reduction by a word of rational shears and rotations followed by one
rational Levi diagonal, with a bounded residual phase transformation. -/
def HasFrameLeviReduction : Prop :=
  ∃ S : Set H, HasFramePhaseBounds S ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ u : Dual ℝ A,
    ∃ γ ∈ Subgroup.closure (frameGenerators framePhaseRotation (frameRationalShear σ c)),
      ∃ (d : Bˣ) (s : ℝ), ∃ hs : 1 ≤ s, ∃ k ∈ S,
        framePhaseLevi σ d * γ * (framePhaseShear (frameModulationShift σ c u 0) * framePhaseScale t ht) =
          framePhaseScale s (zero_lt_one.trans_le hs) * k

private def phaseColumn {D : Type} [Ring D] (x y : D × D × D) (a : D × D) : D × D × D :=
  frameRight a.1 x + frameRight a.2 y

private def phaseColumnBlock (U : Set (A × A)) (K : Set (Bf × Bf)) : Set H :=
  {M | ∀ x y : Z,
    (∃ a ∈ U, ∃ b ∈ U, ((M (x,y)).1.1,(M (x,y)).2.1) =
      (phaseColumn x.1 y.1 a, phaseColumn x.1 y.1 b)) ∧
    (∃ a ∈ K, ∃ b ∈ K, ((M (x,y)).1.2,(M (x,y)).2.2) =
      (phaseColumn x.2 y.2 a, phaseColumn x.2 y.2 b))}

omit [IsSimpleRing B] in
private theorem phaseColumn_norm (x y : X) (a : A × A) :
    ‖phaseColumn x y a‖ ≤ (‖a‖ + ‖a‖) * ‖(x,y)‖ := by
  have hr (z : X) (p : A) : ‖frameRight p z‖ ≤ ‖z‖ * ‖p‖ := by
    have h := norm_mul_le z (p,p,p)
    change ‖z * (p,p,p)‖ ≤ _
    simpa only [Prod.norm_def,max_self] using h
  rw [add_mul,mul_comm ‖a‖]
  refine (norm_add_le _ _).trans (add_le_add ((hr x a.1).trans ?_) ((hr y a.2).trans ?_))
  · exact mul_le_mul (norm_fst_le (x,y)) (norm_fst_le a) (norm_nonneg _) (norm_nonneg _)
  · exact mul_le_mul (norm_snd_le (x,y)) (norm_snd_le a) (norm_nonneg _) (norm_nonneg _)

omit [IsSimpleRing B] in
private theorem phaseColumnBlock_bounds {U : Set (A × A)} {K : Set (Bf × Bf)}
    (hU : IsCompact U) (hK : IsCompact K) : HasFramePhaseBounds (phaseColumnBlock U K) := by
  obtain ⟨C,hC⟩ := (hU.image continuous_norm).bddAbove
  refine ⟨⟨max 1 (C+C),le_max_left _ _,?_⟩,?_⟩
  · intro M hM p
    obtain ⟨a,ha,b,hb,he⟩ := (hM p.1 p.2).1
    have h (c : A × A) (hc : c ∈ U) : ‖phaseColumn p.1.1 p.2.1 c‖ ≤
        max 1 (C+C) * ‖(p.1.1,p.2.1)‖ := by
      have hd : ‖c‖ ≤ C := hC (mem_image_of_mem _ hc)
      exact (phaseColumn_norm _ _ _).trans (mul_le_mul_of_nonneg_right
        ((add_le_add hd hd).trans (le_max_right _ _)) (norm_nonneg _))
    rw [Prod.mk.eta] at he
    rw [he,Prod.norm_def]
    exact max_le (h a ha) (h b hb)
  · intro L hL
    let F : (Xf × Xf) × (Bf × Bf) × (Bf × Bf) → Xf × Xf := fun p =>
      (phaseColumn p.1.1 p.1.2 p.2.1,phaseColumn p.1.1 p.1.2 p.2.2)
    refine ⟨_,(hL.prod (hK.prod hK)).image (show Continuous F by unfold F phaseColumn frameRight; fun_prop),?_⟩
    intro M hM p hp
    obtain ⟨a,ha,b,hb,he⟩ := (hM p.1 p.2).2
    exact ⟨((p.1.2,p.2.2),a,b),⟨hp,ha,hb⟩,he.symm⟩

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem phaseColumn_scaled (s t : ℝ) (z : A) (x y : X) (a : B × B) :
    s • phaseColumn (t⁻¹ • x) (t • y + frameRight z (t⁻¹ • x)) (columnAtReal a) =
      phaseColumn x y (s • deformedColumn t z a) := by
  simp [phaseColumn, deformedColumn,columnAtReal,columnDeformation,frameRight,
    mul_add, add_mul, mul_assoc, smul_add, ← add_assoc,add_right_comm]

set_option maxHeartbeats 1200000 in
theorem hasFrameLeviReduction (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) : HasFrameLeviReduction σ c := by
  obtain ⟨U,K,hU,hK,hred⟩ := hasStandardColumnReduction σ hdiv
  refine ⟨_,phaseColumnBlock_bounds hU hK,?_⟩
  intro t ht u
  let z := frameModulationParameter σ c ℝ u
  obtain ⟨s,⟨p,v⟩,⟨q,w⟩,hs,hstd,hx,hy,hx',hy'⟩ :=
    hred t ht z (frameModulationParameter_symmetric σ c ℝ u)
  obtain ⟨d,γ,hγ,he⟩ := (hstd.hasFrameLeviFactor σ c hdiv).realize σ c
  let D := framePhaseShear (frameModulationShift σ c u 0) * framePhaseScale t ht
  let T : H := framePhaseScale s (zero_lt_one.trans_le hs)
  refine ⟨γ,hγ,d,s,hs,T⁻¹ * (framePhaseLevi σ d * γ * D),?_,by unfold T D; simp⟩
  intro x y
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  let x' := frameStretch t⁻¹ x
  let y' := frameStretch t y + frameModulationShift σ c u 0 x'
  have hd : D (x,y) = (x',y') := rfl
  rw [hd,he]
  have hf : y'.2 = y.2 := by
    change y.2 + frameRight (frameModulationParameter σ c Af 0) x'.2 = _
    simp [frameModulationParameter,frameRight]
  constructor
  · refine ⟨_,hx',_,hy',?_⟩
    exact Prod.ext (phaseColumn_scaled s t z x.1 y.1 (p,v)) (phaseColumn_scaled s⁻¹ t z x.1 y.1 (q,w))
  · refine ⟨_,hx,_,hy,?_⟩
    rw [← hf]
    rfl

end Langlands.Global.WeilSiegel
