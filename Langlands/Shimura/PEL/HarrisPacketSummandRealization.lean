import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Hilbert closures of stable Harris compact-finite subspaces -/

noncomputable section

open Algebra NumberField MeasureTheory Set
open scoped Classical TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.FiniteVectors

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₀" => harrisCompactFactor D C
local notation "ν'" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔤₀" => D.realLieAlgebra

/-- The Hilbert closure of a subspace of the compact-finite part. -/
abbrev harrisSummandClosure (P : RealRepresentation.{u,v,w,h} D C)
    (S : Submodule ℂ P.finitePart.toSubmodule) : Submodule ℂ P.Space :=
  (S.map P.finitePart.toSubmodule.subtype).topologicalClosure

/-- The closure of a stable compact-finite subspace recovers that subspace on compact-finite
vectors. Its orthogonal projection commutes with the multiplier-one action. -/
theorem harrisSummandClosure_projection
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k : K∞, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S) :
    let W := harrisSummandClosure P S
    letI : CompleteSpace W :=
      (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
    (∀ x : P.finitePart.toSubmodule, (x : P.Space) ∈ W ↔ x ∈ S) ∧
      ∀ g : G, multiplier σ g = 1 → ∀ x : P.Space,
        W.starProjection (P.action g x) = P.action g (W.starProjection x) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := (σ).points_t2Space ℝ
  let : CompactSpace K₀ := compactSpace_harrisCompactFactor D C
  let : MeasurableSpace K₀ := borel K₀
  let : BorelSpace K₀ := ⟨rfl⟩
  let μ : Measure K₀ := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let V := P.Space
  let R := P.action
  let ρ := normCompactRepresentation K₀ R
  let Vf := (FiniteVectors.subrepresentation ρ).toSubmodule
  let W₀ : Subrepresentation ρ :=
    { toSubmodule := S.map P.finitePart.toSubmodule.subtype
      apply_mem_toSubmodule := fun k x hx => by
        obtain ⟨m, hm, rfl⟩ := hx
        let k' : K∞ := ⟨k.val, k.prop.1⟩
        exact ⟨P.compactAction k' m, hK k' m hm, rfl⟩ }
  let W := W₀.toSubmodule.topologicalClosure
  let : CompleteSpace W := W₀.toSubmodule.isClosed_topologicalClosure.completeSpace_coe
  let B := W.starProjection
  change (∀ x : P.finitePart.toSubmodule, (x : V) ∈ W ↔ x ∈ S) ∧
    ∀ g : G, multiplier σ g = 1 → ∀ x : V, B (R g x) = R g (B x)
  have hunitary (g : G) (hg : multiplier σ g = 1) (x y : V) :
      ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    let z : normOne σ := ⟨g, by change multiplier σ g ^ 2 = 1; rw [hg, one_pow]⟩
    exact hP z x y
  have hfin (x : V) : x ∈ Vf ↔ x ∈ P.finitePart.toSubmodule :=
    isFiniteVector_harrisCompactFactor_iff P hχ x
  have hWf : ∀ x ∈ W₀.toSubmodule, IsFiniteVector ρ x := by
    rintro _ ⟨m, _, rfl⟩
    exact (hfin _).mpr m.prop
  have hrecover (x : V) (hx : x ∈ W) (hxf : x ∈ Vf) : x ∈ W₀.toSubmodule :=
    mem_compactSubrepresentation_of_mem_closure K₀ R P.continuous_action μ
      (isAdmissible_harrisCompactFactor P hχ) W₀ hWf hx hxf
  refine ⟨?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := hrecover x hx ((hfin x).mpr x.prop)
      exact (Subtype.ext he : y = x) ▸ hy
    · intro hx
      exact W₀.toSubmodule.le_topologicalClosure ⟨x, hx, rfl⟩
  have hWK (k : K₀) (x : V) (hx : x ∈ W) : R k.val x ∈ W :=
    map_mem_closure (R k.val).continuous hx (fun _ hy => W₀.apply_mem_toSubmodule k hy)
  have hnorm (k : K₀) (x : V) : ‖ρ k x‖ = ‖x‖ := by
    have he : ‖R k.val x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        hunitary k.val k.prop.2]
    change ‖R k.val x‖ = ‖x‖
    nlinarith [norm_nonneg (R k.val x), norm_nonneg x]
  have hBK (k : K₀) (x : V) : B (ρ k x) = ρ k (B x) :=
    Langlands.Analysis.starProjection_map_of_invariant ρ hnorm W hWK k x
  let Bfin : ρ.IntertwiningMap ρ := B.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ hBK
  have hBf (x : V) (hx : x ∈ Vf) : B x ∈ Vf := (show IsFiniteVector ρ x from hx).map Bfin
  let finite (x : Vf) : P.finitePart.toSubmodule := ⟨x.val, (hfin x.val).mp x.prop⟩
  let a (X : 𝔤₀) (x : Vf) : V := (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (finite x)).val
  have ha (X : 𝔤₀) (x : Vf) :
      HasDerivAt (fun t : ℝ => R (D.pointsExp C (t • X)) x.val) (a X x) 0 :=
    P.differentiates X (finite x)
  have haW (X : 𝔤₀) (x : Vf) (hx : x.val ∈ W₀.toSubmodule) : a X x ∈ W₀.toSubmodule := by
    obtain ⟨m, hm, he⟩ := hx
    have hf : finite x = m := Subtype.ext he.symm
    exact ⟨P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) m, hL _ m hm, by simp only [a, hf]; rfl⟩
  have hExp (X : LinearMap.ker ν') (t : ℝ) :
      multiplier σ (D.pointsExp C (t • X.val)) = 1 :=
    multiplier_pointsExp_of_ker D C (t • X)
  have hskew (X : LinearMap.ker ν') (x y : Vf) :
      ⟪a X.val x, y.val⟫_ℂ = -⟪x.val, a X.val y⟫_ℂ := by
    have hd := (ha X.val x).inner ℂ (ha X.val y)
    have he : (fun t : ℝ => ⟪R (D.pointsExp C (t • X.val)) x.val,
        R (D.pointsExp C (t • X.val)) y.val⟫_ℂ) = fun _ => ⟪x.val, y.val⟫_ℂ :=
      funext fun t => hunitary _ (hExp X t) _ _
    rw [he, zero_smul, D.pointsExp_zero C, map_one, one_apply_eq_self, one_apply_eq_self] at hd
    have hz : ⟪x.val, a X.val y⟫_ℂ + ⟪a X.val x, y.val⟫_ℂ = 0 :=
      hd.unique (hasDerivAt_const (0 : ℝ) _)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have hBa (X : LinearMap.ker ν') (x : Vf) :
      B (a X.val x) = a X.val ⟨B x.val, hBf _ x.prop⟩ := by
    let bx : Vf := ⟨B x.val, hBf _ x.prop⟩
    have hbx : bx.val ∈ W₀.toSubmodule :=
      hrecover _ (W.starProjection_apply_mem _) bx.prop
    refine W.eq_starProjection_of_mem_of_inner_eq_zero
      (W₀.toSubmodule.le_topologicalClosure (haW X.val bx hbx)) fun y hy => ?_
    refine closure_minimal (s := (W₀.toSubmodule : Set V))
      (t := {y | ⟪a X.val x - a X.val bx, y⟫_ℂ = 0}) ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hy
    intro z hz
    let zf : Vf := ⟨z, hWf z hz⟩
    change ⟪a X.val x - a X.val bx, zf.val⟫_ℂ = 0
    have hzero := W.starProjection_inner_eq_zero x.val (a X.val zf)
      (W₀.toSubmodule.le_topologicalClosure (haW X.val zf hz))
    change ⟪x.val - bx.val, a X.val zf⟫_ℂ = 0 at hzero
    rw [inner_sub_left] at hzero ⊢
    rw [hskew X x zf, hskew X bx zf, sub_eq_zero.mp hzero, sub_self]
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] A) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] A) := ModuleTopology.continuousSMul ℝ _
  let : IsModuleTopology ℝ (ℝ ⊗[ℚ] A) := ⟨rfl⟩
  have hcontA (x : Vf) : Continuous (fun X : 𝔤₀ => a X x) := by
    let L : 𝔤₀ →ₗ[ℝ] V :=
      { toFun := fun X => a X x
        map_add' := by
          intro X Y
          simp only [a, TensorProduct.tmul_add, map_add, LinearMap.add_apply, Submodule.coe_add]
        map_smul' := by
          intro t X
          have ht : (1 : ℂ) ⊗ₜ[ℝ] (t • X) = (t : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
            rw [TensorProduct.tmul_smul]
            rfl
          simp only [a, ht, map_smul]
          rfl }
    let j₀ : 𝔤₀ →ₗ[ℝ] (ℝ ⊗[ℚ] A) :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨L', hL'⟩ := j₀.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hL : Continuous (L.comp L') := IsModuleTopology.continuous_of_linearMap _
    exact (hL.comp continuous_subtype_val).congr fun X =>
      congrArg L (LinearMap.congr_fun hL' X)
  have htranslate (X : 𝔤₀) (g : G) (x : Vf) :
      HasDerivAt (fun t : ℝ => R (D.pointsExp C (t • X)) (R g x.val))
        (R g (a (D.realAdjoint g⁻¹ X) x)) 0 := by
    have h := ((R g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (ha (D.realAdjoint g⁻¹ X) x)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change R (D.pointsExp C (t • X)) (R g x.val) =
      R g (R (D.pointsExp C (t • D.realAdjoint g⁻¹ X)) x.val)
    have he : D.pointsExp C (t • D.realAdjoint g⁻¹ X) =
        g⁻¹ * D.pointsExp C (t • X) * g := by
      rw [← LinearMap.map_smul, pointsExp_realAdjoint D C, inv_inv]
    rw [he, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      ← mul_assoc g, mul_inv_cancel_left]
  have hcomm (X : LinearMap.ker ν') (t : ℝ) (x : V) :
      B (R (D.pointsExp C (t • X.val)) x) = R (D.pointsExp C (t • X.val)) (B x) := by
    refine commute_oneParameter_of_compactFinite R P.continuous_action
      (fun s => D.pointsExp C (s • X.val)) (continuous_pointsExp_smul D C X.val)
      (by rw [zero_smul, D.pointsExp_zero C]) (pointsExp_smul_add D C X.val) K₀ μ
      (dense_harrisCompactFactor_finiteWeights D C) B ?_ ?_ t x
    · intro z hz y hy
      let zf : Vf := ⟨z, hz⟩
      rw [hy.unique (ha X.val zf), hBa X zf]
      exact ha X.val ⟨B z, hBf z hz⟩
    · intro z hz s
      let zf : Vf := ⟨z, hz⟩
      let g := D.pointsExp C (s • X.val)
      let p (k : K₀) := k.val * g
      have hp : Continuous p := continuous_subtype_val.mul continuous_const
      have hc : Continuous (fun k : K₀ => D.realAdjoint (p k)⁻¹ X.val) :=
        (continuous_realAdjoint_fixed D X.val).comp hp.inv
      let w (k : K₀) : V := a (D.realAdjoint (p k)⁻¹ X.val) zf
      have hd : Continuous (fun k : K₀ => R (p k) (w k)) :=
        P.continuous_action.comp (hp.prodMk ((hcontA zf).comp hc))
      refine ⟨⟨fun k => R (p k) (w k), hd⟩, fun k => ?_⟩
      change HasDerivAt (fun t : ℝ => R (D.pointsExp C (t • X.val)) (R k.val (R g z)))
        (R (p k) (w k)) 0
      have he : R (p k) z = R k.val (R g z) := by
        change R (k.val * g) z = R k.val (R g z)
        rw [map_mul, mul_apply_eq_comp]
      rw [← he]
      exact htranslate X.val (p k) zf
  let H : Subgroup G :=
    { carrier := {g | Commute B (R g)}
      one_mem' := by
        change Commute B (R 1)
        rw [map_one]
        exact Commute.one_right B
      mul_mem' {g h} hg hh := by
        change Commute B (R (g * h))
        rw [map_mul]
        exact hg.mul_right hh
      inv_mem' {g} hg := by
        change Commute B (R g) at hg
        change Commute B (R g⁻¹)
        have he : B * R g⁻¹ * R g = R g⁻¹ * B * R g := by
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, mul_assoc, hg.eq,
            ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        exact ((R.toHomUnits g).isUnit.mul_right_cancel he) }
  intro g hg x
  have hHg : g ∈ H := multiplier_eq_one_mem_of_exp D C H
    (fun X => ContinuousLinearMap.ext fun x => by
      simpa only [one_smul, mul_apply_eq_comp] using hcomm X 1 x) hg
  exact DFunLike.congr_fun (show Commute B (R g) from hHg).eq x

end Langlands.Shimura.KottwitzReal
