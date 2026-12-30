import Langlands.Endoscopy.Weighted.FacetOriginParameterTest
import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetOriginDescent
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof
import Langlands.Endoscopy.Weighted.FacetRadicalProof

/-! # A common tame level and Galois translates in the chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k} {t : Transport R k}
  {v : ToralPoint D ℚ} {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {a : GeometricLie.Points (SeparableClosure F) C.G}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pt" => GeometricLie.Points K C.G
local notation "V" => Additive (lieKernel C.G K)
local notation "e" => sectionsEquiv C.G

namespace ParameterLevel

def source (C : Chart R P) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (a : GeometricLie.Points K C.G) (p : rationalPoints (extG C.G)) : GeometricLie.Points K C.G :=
  a * ((C.point h)⁻¹ * (sectionsEquiv C.G).symm p * C.point h)

def move (C : Chart R P) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (a p : GeometricLie.Points K C.G) : GeometricLie.Points K C.G :=
  C.point h * (a⁻¹ * p) * (C.point h)⁻¹

@[simp] theorem move_source (p : rationalPoints (extG C.G)) :
    move C h a (source C h a p) = (e).symm p := by
  unfold move source
  group

theorem move_smul_source (σ : Gal(K/F)) (p : rationalPoints (extG C.G)) :
    move C h a (σ • source C h a p) =
      move C h a (σ • a) * (C.originCorrection h σ * (σ • (e).symm p) * (C.originCorrection h σ)⁻¹) := by
  unfold move source Chart.originCorrection
  simp only [smul_mul', smul_inv']
  group

theorem move_integral (hC : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    (hh : C.Shift v h) (hi : ∀ σ : Gal(K/F), e (move C h a (σ • a)) ∈ M.model.integralPoints)
    (σ : Gal(K/F)) (s : M.model.integralSections) :
    e (move C h a (σ • source C h a (M.model.integralPointMap s))) ∈ M.model.integralPoints := by
  obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨y, hy⟩ := M.exists_isGaloisImage hC hσ hv hh s
  unfold Chart.OriginModel.IsGaloisImage at hy
  rw [move_smul_source, ← hy, map_mul, MulEquiv.apply_symm_apply]
  exact M.model.integralPoints.mul_mem (hi σ) ⟨y, rfl⟩

theorem displacement (hC : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    (hh : C.Shift v h) (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    (hst : ∀ σ : Gal(K/F), ∀ x ∈ (fun b => a * b) '' fibre M h z,
      σ • x ∈ (fun b => a * b) '' fibre M h z) (σ : Gal(K/F)) :
    e (move C h a (σ • a)) ∈ M.model.integralPoints := by
  obtain ⟨s, hs⟩ := M.reduce_surjective z
  obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨y, hy⟩ := M.exists_isGaloisImage hC hσ hv hh s
  unfold Chart.OriginModel.IsGaloisImage at hy
  have hmem : source C h a (M.model.integralPointMap s) ∈ (fun b => a * b) '' fibre M h z := by
    rw [← hs, ← image_parameterPoint]
    refine ⟨sectionCoordinates M.model s, fun b => ?_, ?_⟩
    · rw [sub_self]; exact Ideal.zero_mem _
    · rw [parameterPoint, Equiv.symm_apply_apply]; rfl
  have hm : e (move C h a (σ • source C h a (M.model.integralPointMap s))) ∈
      M.model.integralPoints := by
    generalize hx : σ • source C h a (M.model.integralPointMap s) = x
    have hx' := hst σ _ hmem
    rw [hx] at hx'
    obtain ⟨p, ⟨u, _, hu⟩, rfl⟩ := hx'
    rw [move, inv_mul_cancel_left]
    exact ⟨u, hu⟩
  rw [move_smul_source, ← hy, map_mul, MulEquiv.apply_symm_apply] at hm
  exact (M.model.integralPoints.mul_mem_cancel_right (show M.model.integralPointMap y ∈
    M.model.integralPoints from ⟨y, rfl⟩)).mp hm

structure Fixed (t : Transport R k) (C : Chart R P)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (a : GeometricLie.Points K C.G) (σ : Gal(K/F)) : Prop where
  point : σ • a = a
  wt : ∀ τ : TameOperator k, τ.RealizedBy B σ → t.weight τ = 1
  root : ∀ b, σ • C.root b = C.root b
  val : ∀ b : R, σ (Lie.characterValue (C.L.weight (D.datum.root b)) h : K) =
    (Lie.characterValue (C.L.weight (D.datum.root b)) h : K)

theorem exists_level (hC : C.Realizes t) (hh : C.Shift v h)
    (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a) :
    ∃ H : Subgroup Gal(K/F), IsOpen (H : Set Gal(K/F)) ∧ B.tameField.fixingSubgroup ≤ H ∧
      ∀ σ ∈ H, Fixed t C h a σ := by
  obtain ⟨Eg, hEg, hg⟩ := LeviCoverIndexProof.exists_finite_fixing C.G
    (fun _ : PUnit.{u + 1} => C.g)
  obtain ⟨L, hL, hLfix⟩ := torusLatticeGaloisContinuity F K C.p.torus C.p.isSplitTorus
  have hker : (Eg ⊔ L).fixingSubgroup ≤ (WeightImage.weightHom hC).ker := by
    intro σ hσ
    rw [IntermediateField.fixingSubgroup_sup] at hσ
    obtain ⟨hσg, hσL⟩ := Subgroup.mem_inf.mp hσ
    have hσL' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (L.fixingSubgroup.inv_mem hσL)
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
    rw [MonoidHom.mem_ker, WeightImage.weightHom_eq hC hτ]
    exact WeightImage.weight_eq_one hC hτ (hg σ hσg PUnit.unit) (hLfix σ⁻¹ hσL').1
  let w (b : R) : K := Lie.characterValue (C.L.weight (D.datum.root b)) h
  refine ⟨(WeightImage.weightHom hC).ker ⊓ MulAction.stabilizer Gal(K/F) a ⊓
    (⨅ b, MulAction.stabilizer Gal(K/F) (C.root b) ⊓ MulAction.stabilizer Gal(K/F) (w b)),
    ?_, ?_, ?_⟩
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((Subgroup.isOpen_mono hker (IntermediateField.fixingSubgroup_isOpen _)).inter
      (isOpen_point_stabilizer C.G a)).inter (isOpen_iInter_of_finite fun b =>
        (isOpen_stabilizer C.G (C.root b)).inter (stabilizer_isOpen_of_isIntegral (w b)))
  · intro σ hσ
    have hf : ∀ x : B.tameField, σ x.val = x.val := fun x =>
      (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _ x.property
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨?_, ha σ hσ⟩,
      Subgroup.mem_iInf.mpr fun b => Subgroup.mem_inf.mpr ⟨hC.tame σ hf b, ?_⟩⟩
    · obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
      have hτ' : τ.RealizedBy B 1 := (TransportGeneration.realizedBy_congr
        (fun x => (hf x).trans rfl)).mp hτ
      rw [MonoidHom.mem_ker, WeightImage.weightHom_eq hC hτ, ← WeightImage.weightHom_eq hC hτ',
        map_one]
    · obtain ⟨hr, he⟩ := hh b
      change σ (w b) = w b
      unfold w
      rw [he]
      exact hf ⟨_, B.power_mem _ hr⟩
  · intro σ hσ
    obtain ⟨⟨hk, hp⟩, hb⟩ := Subgroup.mem_inf.mp hσ
    exact ⟨hp, fun τ hτ => (WeightImage.weightHom_eq hC hτ).symm.trans hk,
      fun b => (Subgroup.mem_iInf.mp hb b).1, fun b => (Subgroup.mem_iInf.mp hb b).2⟩

end ParameterLevel
end Langlands.Endoscopy.Weighted.Facet.OriginFibre
