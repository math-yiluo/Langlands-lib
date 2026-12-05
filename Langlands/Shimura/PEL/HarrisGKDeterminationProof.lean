import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Representation.Archimedean.UnitaryIndexTwoIntertwiner
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Determination of Harris real representations up to the multiplier sign -/

noncomputable section

open Algebra NumberField MeasureTheory Set
open scoped Classical TensorProduct InnerProductSpace Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.FiniteVectors

section HilbertSum

variable {G U V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (P : G →* (U →L[ℂ] U)) (Q : G →* (V →L[ℂ] V))

local notation "H" => WithLp 2 (U × V)
local notation "pairEquiv" => WithLp.prodContinuousLinearEquiv 2 ℂ U V
local notation "fstL" => WithLp.fstL 2 ℂ U V
local notation "sndL" => WithLp.sndL 2 ℂ U V

private def sumAction : G →* (H →L[ℂ] H) where
  toFun g := (pairEquiv).symm.toContinuousLinearMap.comp (((P g).prodMap (Q g)).comp
    (pairEquiv).toContinuousLinearMap)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change WithLp.toLp 2 (P 1 x.fst, Q 1 x.snd) = x
    rw [map_one, map_one, one_apply_eq_self, one_apply_eq_self]
    rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    change WithLp.toLp 2 (P (g * h) x.fst, Q (g * h) x.snd) =
      WithLp.toLp 2 (P g (P h x.fst), Q g (Q h x.snd))
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]

private theorem sumAction_continuous (hP : IsContinuousRepresentation P)
    (hQ : IsContinuousRepresentation Q) : IsContinuousRepresentation (sumAction P Q) := by
  change Continuous (fun p : G × H => (pairEquiv).symm (P p.1 p.2.fst, Q p.1 p.2.snd))
  exact (pairEquiv).symm.continuous.comp
    ((hP.comp (continuous_fst.prodMk ((fstL).continuous.comp continuous_snd))).prodMk
    (hQ.comp (continuous_fst.prodMk ((sndL).continuous.comp continuous_snd))))

variable (K : Subgroup G)

private theorem sumAction_isAdmissible (hP : Langlands.Archimedean.IsAdmissible P K)
    (hQ : Langlands.Archimedean.IsAdmissible Q K) :
    Langlands.Archimedean.IsAdmissible (sumAction P Q) K := by
  intro m a ha
  let W₁ := intertwiners P K m a
  let W₂ := intertwiners Q K m a
  let : FiniteDimensional ℂ W₁ := hP m a ha
  let : FiniteDimensional ℂ W₂ := hQ m a ha
  let L : intertwiners (sumAction P Q) K m a →ₗ[ℂ] W₁ × W₂ :=
    { toFun := fun T =>
        (⟨(fstL).toLinearMap.comp T.val, fun k x => congrArg WithLp.fst (T.prop k x)⟩,
         ⟨(sndL).toLinearMap.comp T.val, fun k x => congrArg WithLp.snd (T.prop k x)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L fun T S h => Subtype.ext (LinearMap.ext fun x => ?_)
  apply (pairEquiv).injective
  apply Prod.ext
  · exact congrArg (fun p : W₁ × W₂ => p.1.val x) h
  · exact congrArg (fun p : W₁ × W₂ => p.2.val x) h

omit [TopologicalSpace G] in
private theorem sumAction_isFiniteVector_iff (x : H) :
    IsFiniteVector (normCompactRepresentation K (sumAction P Q)) x ↔
      IsFiniteVector (normCompactRepresentation K P) x.fst ∧
      IsFiniteVector (normCompactRepresentation K Q) x.snd := by
  let ρ := normCompactRepresentation K (sumAction P Q)
  let ρ₁ := normCompactRepresentation K P
  let ρ₂ := normCompactRepresentation K Q
  let p₁ : ρ.IntertwiningMap ρ₁ := (fstL).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (fun _ _ => rfl)
  let p₂ : ρ.IntertwiningMap ρ₂ := (sndL).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (fun _ _ => rfl)
  let i₁ : ρ₁.IntertwiningMap ρ := ((pairEquiv).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.inl ℂ U V)).intertwiningMap_of_isIntertwiningMap _ _ (fun k u => by
      change WithLp.toLp 2 (P k.val u, (0 : V)) = WithLp.toLp 2 (P k.val u, Q k.val 0)
      rw [map_zero])
  let i₂ : ρ₂.IntertwiningMap ρ := ((pairEquiv).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.inr ℂ U V)).intertwiningMap_of_isIntertwiningMap _ _ (fun k v => by
      change WithLp.toLp 2 ((0 : U), Q k.val v) = WithLp.toLp 2 (P k.val 0, Q k.val v)
      rw [map_zero])
  constructor
  · intro hx
    exact ⟨hx.map p₁, hx.map p₂⟩
  · rintro ⟨hx, hy⟩
    have he : i₁ x.fst + i₂ x.snd = x := by
      apply (pairEquiv).injective
      rw [map_add]
      change (x.fst, (0 : V)) + ((0 : U), x.snd) = (x.fst, x.snd)
      rw [Prod.mk_add_mk, add_zero, zero_add]
    exact he ▸ (hx.map i₁).add (hy.map i₂)

end HilbertSum

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₀" => harrisCompactFactor D C
local notation "ν'" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔤₀" => D.realLieAlgebra

variable {D C} {P Q : RealRepresentation.{u,v,w,h} D C}
  (hP : P.IsUnitaryOnNormOne) (hQ : Q.IsUnitaryOnNormOne)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (hχP : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (hχQ : HasCentralCharacter D.rationalInvolution Q.linearAction χ)

include hP hQ hχP hχQ in
private theorem exists_intertwiner_multiplierOne
    {M : Type h} [AddCommGroup M] [Module ℂ M] [Nontrivial M]
    (ρM : Representation ℂ K∞ M) (πM : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M)
    (f : M →ₗ[ℂ] P.finitePart.toSubmodule) (hf : Function.Injective f)
    (hfK : ∀ k x, f (ρM k x) = P.compactAction k (f x))
    (hfL : ∀ X x, f (πM X x) = P.lie X (f x))
    (j : M →ₗ[ℂ] Q.finitePart.toSubmodule) (hj : Function.Injective j)
    (hjK : ∀ k x, j (ρM k x) = Q.compactAction k (j x))
    (hjL : ∀ X x, j (πM X x) = Q.lie X (j x)) :
    ∃ B : P.Space →L[ℂ] Q.Space, B ≠ 0 ∧
      ∀ g : G, multiplier σ g = 1 → ∀ x, B (P.action g x) = Q.action g (B x) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := (σ).points_t2Space ℝ
  let : CompactSpace K₀ := compactSpace_harrisCompactFactor D C
  let : MeasurableSpace K₀ := borel K₀
  let : BorelSpace K₀ := ⟨rfl⟩
  let μ : Measure K₀ := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let V := WithLp 2 (P.Space × Q.Space)
  let R := sumAction P.action Q.action
  let ρ := normCompactRepresentation K₀ R
  let Vf := (FiniteVectors.subrepresentation ρ).toSubmodule
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ P.Space Q.Space
  let q : M →ₗ[ℂ] V := e.symm.toLinearEquiv.toLinearMap.comp
    ((P.finitePart.toSubmodule.subtype.comp f).prod (Q.finitePart.toSubmodule.subtype.comp j))
  have hR : IsContinuousRepresentation R := sumAction_continuous _ _ P.continuous_action Q.continuous_action
  have hRU (g : G) (hg : multiplier σ g = 1) (x y : V) :
      ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    let z : normOne σ := ⟨g, by change multiplier σ g ^ 2 = 1; rw [hg, one_pow]⟩
    simp only [WithLp.prod_inner_apply]
    change ⟪P.action g x.fst, P.action g y.fst⟫_ℂ + ⟪Q.action g x.snd, Q.action g y.snd⟫_ℂ = _
    rw [hP z x.fst y.fst, hQ z x.snd y.snd]
    exact (WithLp.prod_inner_apply x y).symm
  have hfin (x : V) : x ∈ Vf ↔ x.fst ∈ P.finitePart.toSubmodule ∧ x.snd ∈ Q.finitePart.toSubmodule :=
    (sumAction_isFiniteVector_iff P.action Q.action K₀ x).trans
      (and_congr (isFiniteVector_harrisCompactFactor_iff P hχP _)
        (isFiniteVector_harrisCompactFactor_iff Q hχQ _))
  have hqf (m : M) : q m ∈ Vf := (hfin _).mpr ⟨(f m).prop, (j m).prop⟩
  let W₀ : Subrepresentation ρ :=
    { toSubmodule := q.range
      apply_mem_toSubmodule := fun k x hx => by
        obtain ⟨m, rfl⟩ := hx
        let k' : K∞ := ⟨k.val, k.prop.1⟩
        refine ⟨ρM k' m, ?_⟩
        change WithLp.toLp 2 ((f (ρM k' m)).val, (j (ρM k' m)).val) =
          WithLp.toLp 2 (P.action k.val (f m).val, Q.action k.val (j m).val)
        rw [hfK, hjK]
        rfl }
  let W := W₀.toSubmodule.topologicalClosure
  let : CompleteSpace W := W₀.toSubmodule.isClosed_topologicalClosure.completeSpace_coe
  let B := W.starProjection
  have hWf : ∀ x ∈ W₀.toSubmodule, IsFiniteVector ρ x := by rintro _ ⟨m, rfl⟩; exact hqf m
  have hadm : Langlands.Archimedean.IsAdmissible R K₀ := sumAction_isAdmissible _ _ _
    (isAdmissible_harrisCompactFactor P hχP) (isAdmissible_harrisCompactFactor Q hχQ)
  have hrecover (x : V) (hx : x ∈ W) (hxf : x ∈ Vf) : x ∈ W₀.toSubmodule :=
    mem_compactSubrepresentation_of_mem_closure K₀ R hR μ hadm W₀ hWf hx hxf
  have hWK (k : K₀) (x : V) (hx : x ∈ W) : R k.val x ∈ W :=
    map_mem_closure (R k.val).continuous hx (fun y hy => W₀.apply_mem_toSubmodule k hy)
  have hnorm (k : K₀) (x : V) : ‖ρ k x‖ = ‖x‖ := by
    have he : ‖R k.val x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hRU k.val k.prop.2]
    change ‖R k.val x‖ = ‖x‖
    nlinarith [norm_nonneg (R k.val x), norm_nonneg x]
  have hBK (k : K₀) (x : V) : B (ρ k x) = ρ k (B x) :=
    Langlands.Analysis.starProjection_map_of_invariant ρ hnorm W hWK k x
  let Bfin : ρ.IntertwiningMap ρ := B.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ hBK
  have hBf (x : V) (hx : x ∈ Vf) : B x ∈ Vf := (show IsFiniteVector ρ x from hx).map Bfin
  have hBW (x : V) (hx : x ∈ Vf) : B x ∈ W₀.toSubmodule :=
    hrecover _ (W.starProjection_apply_mem _) (hBf x hx)
  let u (v : Vf) : P.finitePart.toSubmodule := ⟨v.val.fst, ((hfin v.val).mp v.property).1⟩
  let v (x : Vf) : Q.finitePart.toSubmodule := ⟨x.val.snd, ((hfin x.val).mp x.property).2⟩
  let a (X : 𝔤₀) (x : Vf) : V := WithLp.toLp 2
    ((P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (u x)).val, (Q.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (v x)).val)
  have ha (X : 𝔤₀) (x : Vf) :
      HasDerivAt (fun t : ℝ => R (D.pointsExp C (t • X)) x.val) (a X x) 0 := by
    have hp := P.differentiates X (u x)
    have hq := Q.differentiates X (v x)
    exact (e.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hp.prodMk hq)
  have haW (X : 𝔤₀) (x : Vf) (hx : x.val ∈ W₀.toSubmodule) : a X x ∈ W₀.toSubmodule := by
    obtain ⟨m, hm⟩ := hx
    have hu : u x = f m := Subtype.ext (congrArg WithLp.fst hm).symm
    have hv : v x = j m := Subtype.ext (congrArg WithLp.snd hm).symm
    refine ⟨πM ((1 : ℂ) ⊗ₜ[ℝ] X) m, ?_⟩
    change WithLp.toLp 2 ((f _).val, (j _).val) = a X x
    simp only [hfL, hjL, a, hu, hv]
  have hExp (X : LinearMap.ker ν') (t : ℝ) :
      multiplier σ (D.pointsExp C (t • X.val)) = 1 := multiplier_pointsExp_of_ker D C (t • X)
  have hskew (X : LinearMap.ker ν') (x y : Vf) :
      ⟪a X.val x, y.val⟫_ℂ = -⟪x.val, a X.val y⟫_ℂ := by
    have hd := (ha X.val x).inner ℂ (ha X.val y)
    have he : (fun t : ℝ => ⟪R (D.pointsExp C (t • X.val)) x.val,
        R (D.pointsExp C (t • X.val)) y.val⟫_ℂ) = fun _ => ⟪x.val, y.val⟫_ℂ :=
      funext fun t => hRU _ (hExp X t) _ _
    rw [he, zero_smul, D.pointsExp_zero C, map_one, one_apply_eq_self, one_apply_eq_self] at hd
    have hz : ⟪x.val, a X.val y⟫_ℂ + ⟪a X.val x, y.val⟫_ℂ = 0 :=
      hd.unique (hasDerivAt_const (0 : ℝ) _)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have hBa (X : LinearMap.ker ν') (x : Vf) :
      B (a X.val x) = a X.val ⟨B x.val, hBf _ x.prop⟩ := by
    let bx : Vf := ⟨B x.val, hBf _ x.prop⟩
    refine W.eq_starProjection_of_mem_of_inner_eq_zero
      (W₀.toSubmodule.le_topologicalClosure (haW X.val bx (hBW x.val x.prop))) fun y hy => ?_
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
          rfl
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
    have hj₀ : Function.Injective j₀ := Subtype.val_injective
    obtain ⟨L', hL'⟩ := j₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj₀)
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
    refine commute_oneParameter_of_compactFinite R hR (fun s => D.pointsExp C (s • X.val))
      (continuous_pointsExp_smul D C X.val) (by rw [zero_smul, D.pointsExp_zero C])
      (pointsExp_smul_add D C X.val) K₀ μ (dense_harrisCompactFactor_finiteWeights D C) B ?_ ?_ t x
    · intro z hz y hy
      let zf : Vf := ⟨z, hz⟩
      rw [hy.unique (ha X.val zf), hBa X zf]
      exact ha X.val ⟨B z, hBf z hz⟩
    · intro z hz s
      let zf : Vf := ⟨z, hz⟩
      let g := D.pointsExp C (s • X.val)
      let p (k : K₀) := k.val * g
      have hp : Continuous p := continuous_subtype_val.mul continuous_const
      have hpInv : Continuous (fun k : K₀ => (p k)⁻¹) := hp.inv
      have hAd : Continuous (fun g : G => D.realAdjoint g X.val) :=
        continuous_realAdjoint_fixed D X.val
      have hc : Continuous (fun k : K₀ => D.realAdjoint (p k)⁻¹ X.val) := hAd.comp hpInv
      let w (k : K₀) : V := a (D.realAdjoint (p k)⁻¹ X.val) zf
      have hw : Continuous w := (hcontA zf).comp hc
      have hd : Continuous (fun k : K₀ => R (p k) (w k)) := by
        change Continuous ((fun v : G × V => R v.1 v.2) ∘ fun k : K₀ => (p k, w k))
        exact hR.comp (hp.prodMk hw)
      refine ⟨⟨fun k => R (p k) (w k), hd⟩, fun k => ?_⟩
      change HasDerivAt (fun t : ℝ => R (D.pointsExp C (t • X.val)) (R k.val (R g z)))
        (R (p k) (w k)) 0
      have he : R (p k) z = R k.val (R g z) := by
        change R (k.val * g) z = R k.val (R g z)
        rw [map_mul, mul_apply_eq_comp]
      rw [← he]
      exact htranslate X.val (p k) zf
  let S : Subgroup G :=
    { carrier := {g | Commute B (R g)}
      one_mem' := by change Commute B (R 1); rw [map_one]; exact Commute.one_right B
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
  have hS (g : G) (hg : multiplier σ g = 1) : Commute B (R g) :=
    multiplier_eq_one_mem_of_exp D C S
      (fun X => ContinuousLinearMap.ext fun x => by simpa only [one_smul, mul_apply_eq_comp] using hcomm X 1 x) hg
  let i : P.Space →L[ℂ] V := e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ P.Space).prod (0 : P.Space →L[ℂ] Q.Space))
  let pr : V →L[ℂ] Q.Space := WithLp.sndL 2 ℂ P.Space Q.Space
  let T := pr.comp (B.comp i)
  refine ⟨T, ?_, ?_⟩
  · intro hT
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    let x := (f m).val
    have hx : x ≠ 0 := by
      intro h
      apply hm
      apply hf
      exact Subtype.ext (h.trans (congrArg Subtype.val (map_zero f).symm))
    have hfi : i x ∈ Vf := (hfin _).mpr ⟨(f m).property, Q.finitePart.toSubmodule.zero_mem⟩
    obtain ⟨m', hm'⟩ := hBW (i x) hfi
    have hy : (j m').val = 0 := (congrArg WithLp.snd hm').trans
      (congrArg (fun a : P.Space →L[ℂ] Q.Space => a x) hT)
    have hm'0 : m' = 0 := hj (Subtype.ext (hy.trans (congrArg Subtype.val (map_zero j).symm)))
    have hb0 : B (i x) = 0 := hm'.symm.trans (by rw [hm'0, map_zero])
    have hqW : q m ∈ W := W₀.toSubmodule.le_topologicalClosure ⟨m, rfl⟩
    have h := W.starProjection_inner_eq_zero (i x) (q m) hqW
    change ⟪i x - B (i x), q m⟫_ℂ = 0 at h
    rw [hb0, sub_zero, WithLp.prod_inner_apply] at h
    change ⟪x, x⟫_ℂ + ⟪(0 : Q.Space), (j m).val⟫_ℂ = 0 at h
    rw [inner_zero_left, add_zero] at h
    exact hx (inner_self_eq_zero.mp h)
  · intro g hg x
    have h := congrArg (fun U : V →L[ℂ] V => pr (U (i x))) (hS g hg).eq
    change T (P.action g x) = Q.action g (T x)
    have he : R g (i x) = i (P.action g x) := by
      change WithLp.toLp 2 (P.action g x, Q.action g 0) = WithLp.toLp 2 (P.action g x, 0)
      rw [map_zero]
    change pr (B (R g (i x))) = Q.action g (pr (B (i x))) at h
    rwa [he] at h

private def sliceSign (s : AlgebraInvolution ℚ A) : normOne s →* ℂ :=
  Complex.ofRealHom.toMonoidHom.comp ((Units.coeHom ℝ).comp ((multiplier s).comp (normOne s).subtype))

omit [IsScalarTower E F A] in
private theorem sliceSign_values (g : normOne σ) : sliceSign σ g = 1 ∨ sliceSign σ g = -1 := by
  have hu : multiplier σ g.val ^ 2 = 1 := g.prop
  have h : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) hu
  rcases sq_eq_one_iff.mp h with h | h
  · left
    change ((multiplier σ g.val : ℝ) : ℂ) = 1
    rw [h, Complex.ofReal_one]
  · right
    change ((multiplier σ g.val : ℝ) : ℂ) = -1
    rw [h, Complex.ofReal_neg, Complex.ofReal_one]

omit [IsScalarTower E F A] in
private theorem multiplierSign_normalized (g : G) : sliceSign σ (normalized σ g) = multiplierSign D g := by
  have hs : ((scale σ g : ℝˣ) : ℝ) ^ 2 = |(multiplier σ g : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hν : (multiplier σ (normalized σ g).val : ℝ) =
      |(multiplier σ g : ℝ)|⁻¹ * (multiplier σ g : ℝ) := by
    change (multiplier σ ((scalarPoint σ (scale σ g))⁻¹ * g) : ℝ) = _
    rw [map_mul, map_inv, multiplier_scalarPoint, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, hs]
  unfold multiplierSign
  change ((multiplier σ (normalized σ g).val : ℝ) : ℂ) = _
  rw [hν]
  split_ifs with hp
  · rw [abs_of_pos hp, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  · have hn := lt_of_le_of_ne (le_of_not_gt hp) (multiplier σ g).ne_zero
    rw [abs_of_neg hn, inv_neg, neg_mul, inv_mul_cancel₀ hn.ne, Complex.ofReal_neg, Complex.ofReal_one]

variable (D C)

/-- The common irreducible Harris module determines the real representation up to the
sign of its multiplier. -/
theorem harrisGKDetermination : HarrisGKDeterminationStatement.{u,v,w,h} D C := by
  intro P Q hP hQ χ hχP hχQ M _ _ ρM πM _ hm f hf hfK hfL j hj hjK hjL
  let : Nontrivial M := hm.1
  obtain ⟨B, hB, h⟩ := exists_intertwiner_multiplierOne hP hQ hχP hχQ ρM πM f hf hfK hfL j hj hjK hjL
  let R := P.action.comp (normOne σ).subtype
  let S := Q.action.comp (normOne σ).subtype
  have hk (g : normOne σ) (hg : sliceSign σ g = 1) (x : P.Space) :
      B (R g x) = S g (B x) := by
    change ((multiplier σ g.val : ℝ) : ℂ) = 1 at hg
    exact h g.val (Units.ext (Complex.ofReal_injective (hg.trans Complex.ofReal_one.symm))) x
  rcases unitary_equivalent_or_quadratic_twist R S hP hQ
    (P.isTopologicallyIrreducible_normOne hχP) (Q.isTopologicallyIrreducible_normOne hχQ)
    (sliceSign σ) (sliceSign_values (D := D)) B hB hk with h | ⟨e, he⟩
  · exact Or.inl ((P.isEquivalent_iff_on_normOne hχP hχQ).mpr h)
  · right
    refine ⟨e, fun g x => ?_⟩
    let z := scalarCentral σ (scale σ g)
    let a := normalized σ g
    have hh := he a x
    change e (P.action a.val x) = sliceSign σ a • Q.action a.val (e x) at hh
    rw [← scalarPoint_mul_normalized σ g, map_mul, map_mul]
    change e (P.action z.val (P.action a.val x)) =
      multiplierSign D (scalarPoint σ (scale σ g) * a.val) • Q.action z.val (Q.action a.val (e x))
    rw [scalarPoint_mul_normalized, show P.action z.val (P.action a.val x) =
      (χ z : ℂ) • P.action a.val x from hχP z _, show Q.action z.val (Q.action a.val (e x)) =
      (χ z : ℂ) • Q.action a.val (e x) from hχQ z _, map_smul, hh,
      ← multiplierSign_normalized (D := D) g, smul_comm]

end Langlands.Shimura.KottwitzReal
