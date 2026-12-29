import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitBases

/-! # Transport of split wall charts to the original root directions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel RootFourier Module
open scoped NNReal Matrix

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {F : Type*} [RCLike F]

/-- A split homomorphism with given unipotent ranges, split diagonal and compact weight. -/
structure RayChart (ι : SL2.G F →ₜ* G) (A B : Set G) (H : P.splitPart)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space)
    (η : Fˣ → ℂˣ) : Prop where
  images : RootImages ι.toMonoidHom A B
  compact : ∀ k : SL2.G F, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact
  diagonal : ∀ t : ℝ, ι (sl2Diag (splitScale F t)) = P.splitPartExp (t • H)
  weight : ∀ x : Fˣ, ‖(x : F)‖ = 1 → ∃ m : P.zeroLeviSubgroup, ι (sl2Diag x) = m ∧
    ∀ v, ω (σ.action m v) = (η x : ℂ) * ω v

namespace RayChart

def conjugate (g : G) (ι : SL2.G F →ₜ* G) : SL2.G F →ₜ* G where
  toMonoidHom := (MulAut.conj g).toMonoidHom.comp ι.toMonoidHom
  continuous_toFun := (continuous_const.mul ι.continuous).mul continuous_const

variable {ι : SL2.G F →ₜ* G} {η : Fˣ → ℂˣ} {H : P.splitPart}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}

theorem pull (a : WeylLift S P) (ha : a.rep ∈ R.maximalCompact) {A B : Set G}
    (h : RayChart ι A B H (a.act σ) ω η) :
    RayChart (conjugate a.rep⁻¹ ι) (MulAut.conj a.rep⁻¹ '' A) (MulAut.conj a.rep⁻¹ '' B)
      (a.split H) σ ω η := by
  refine ⟨h.images.map _ (RootImages.conj _), ?_, ?_, ?_⟩
  · intro k hk
    change a.rep⁻¹ * ι k * (a.rep⁻¹)⁻¹ ∈ R.maximalCompact
    rw [inv_inv]
    exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem ha)
      (h.compact k hk)) ha
  · intro t
    change a.rep⁻¹ * ι _ * (a.rep⁻¹)⁻¹ = _
    rw [inv_inv, h.diagonal, ← map_smul, S.coe_splitPartExp, P.coe_splitPartExp,
      ← S.coverA_id, ← P.coverA_id, a.conjA]
  · intro x hx
    obtain ⟨m, hm, hv⟩ := h.weight x hx
    refine ⟨a.levi m, ?_, hv⟩
    change a.rep⁻¹ * ι _ * (a.rep⁻¹)⁻¹ = _
    rw [inv_inv, hm, a.conjM]

end RayChart

namespace SplitRadical

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q} {ι : SL2.G F →ₜ* P.zeroLeviSubgroup}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ} {η : Fˣ → ℂˣ}

def ambientChart (ι : SL2.G F →ₜ* P.zeroLeviSubgroup) : SL2.G F →ₜ* G where
  toMonoidHom := P.zeroLeviSubgroup.subtype.comp ι.toMonoidHom
  continuous_toFun := continuous_subtype_val.comp ι.continuous

set_option maxHeartbeats 800000 in
theorem rayChart (p : SplitRadical ι Q) (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (h : SplitCompact ι σ ℓ η) {r : ℝ} (hr : 0 < r) :
    RayChart (ambientChart ι) (R.expSet w.ambient.inverseLift.reverseSpace)
      (MulAut.conj w.ambient.rep⁻¹ '' R.expSet w.ambient.reverseSpace)
      (r • p.ambientAxis r) (P.refinementCoefficient Q σ) ℓ.toLinearMap η := by
  refine ⟨p.images hQ hw, ?_, ?_, ?_⟩
  · intro k hk
    exact (SetLike.ext_iff.mp P.zeroLevi_maximalCompact _).mp (p.compact k hk)
  · intro t
    have he : t • r • p.ambientAxis r = P.refinementSplitEquiv Q (t • p.H, 0) := by
      rw [ambientAxis, ← map_smul, ← map_smul, Prod.smul_mk, Prod.smul_mk,
        p.scale_wallVector hr, smul_zero, smul_zero]
    change (ι _ : G) = _
    rw [he, P.coe_refinement_splitPartExp, p.diagonal, P.splitPartExp_zero, Subgroup.coe_one,
      mul_one]
  · intro x hx
    let m : Q.zeroLeviSubgroup := ⟨_, h.mem x hx⟩
    refine ⟨P.refinementZeroLeviEquiv Q m, rfl, ?_⟩
    intro v
    let e := P.refinementZeroLeviEquiv Q
    change ℓ (σ.action (e.symm (e m)) v) = (η x : ℂ) * ℓ v
    rw [MulEquiv.symm_apply_apply]
    exact h.eigen x hx v

end SplitRadical

/-- The two field possibilities, keeping the precise single grade of the chart. -/
inductive SplitRay (A B : Set G) (H : P.splitPart)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space) : WallSpectrum → Prop where
  | real (d : RealCharacterData) (hd : d.exponent = 0) (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c)
      (ha : (c : ℝ) ^ 2 = |(a : ℝ)|) {ι : SL2.G ℝ →ₜ* G} (chart : RayChart ι A B H σ ω d.character) :
      SplitRay A B H σ ω ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩
  | complex (d : ComplexCharacterData) (hd : d.exponent = 0) (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c)
      (ha : (c : ℝ) = ‖(a : ℂ)‖) {ι : SL2.G ℂ →ₜ* G}
      (chart : RayChart ι A B ((2 : ℝ) • H) σ ω d.character) :
      SplitRay A B H σ ω ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩

theorem SplitRay.pull (a : WeylLift S P) (ha : a.rep ∈ R.maximalCompact) {A B : Set G}
    {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {H : P.splitPart} {L : WallSpectrum} (h : SplitRay A B H (a.act σ) ω L) :
    SplitRay (MulAut.conj a.rep⁻¹ '' A) (MulAut.conj a.rep⁻¹ '' B) (a.split H) σ ω L := by
  cases h with
  | real d hd x c hc hx h => exact .real d hd x c hc hx (h.pull a ha)
  | complex d hd x c hc hx h =>
    have e := h.pull a ha
    rw [map_smul] at e
    exact .complex d hd x c hc hx e

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 900000 in
theorem SplitWall.splitRay {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a d : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a d η L H q) :
    SplitRay (R.expSet w.inverseLift.reverseSpace) (MulAut.conj w.rep⁻¹ '' R.expSet w.reverseSpace)
      H σ ω L := by
  cases s with
  | real p hw hu hi hℓ d hd b a c hc ha tests s η =>
    have e := p.rayChart s.minimal hw b (r := 1) one_pos
    rw [one_smul] at e
    exact .real d hd a c hc ha e
  | complex p hw hu hi hℓ d hd b a c hc ha tests s η =>
    exact .complex d hd a c hc ha (p.rayChart s.minimal hw b (r := 2) (by norm_num))

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space} {α : Dual ℝ S.splitPart}

theorem RealizedAt.splitRay (s : D.RealizedAt q B r σ cells χ ω α) :
    SplitRay (S.rayExp α) (S.rayExp (-α)) (D.axis α) σ ω (D.blocks α) := by
  obtain ⟨l,n,ha,he,wall⟩ := s
  have h := wall.splitRay.pull l.lift l.compact
  have hc : (fun x => MulAut.conj l.lift.rep⁻¹ (MulAut.conj (l.lift.ratio n.lift).rep⁻¹ x)) =
      MulAut.conj n.lift.rep⁻¹ := by
    funext x
    change l.lift.rep⁻¹ * ((n.lift.rep * l.lift.rep⁻¹)⁻¹ * x * ((n.lift.rep * l.lift.rep⁻¹)⁻¹)⁻¹) *
      (l.lift.rep⁻¹)⁻¹ = n.lift.rep⁻¹ * x * (n.lift.rep⁻¹)⁻¹
    group
  rwa [ratio_inverse, l.lift.rayExp_cross n.lift ha he, Set.image_image, hc,
    l.lift.rayExp_cross_neg n.lift ha he, axisAt, LinearEquiv.apply_symm_apply] at h

theorem SplitCharts.splitRay (s : D.SplitCharts σ cells χ ω) (ha : α ∈ S.rootDirections.roots) :
    SplitRay (S.rayExp α) (S.rayExp (-α)) (D.axis α) σ ω (D.blocks α) :=
  ((s.walls (Classical.choice (inferInstance : Nonempty (RootBases S))) one_ne_zero).exists_wall ha).splitRay

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
