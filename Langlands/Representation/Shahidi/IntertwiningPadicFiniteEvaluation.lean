import Langlands.Representation.Shahidi.IntertwiningPadicFunctional
import Langlands.Representation.Clifford.RestrictionEndomorphismBound

/-! # Evaluation of a finite sum of coefficients of the p-adic intertwining operator -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.PadicField.TopologicalData

open GeneralLinear HarmonicAnalysis MeasureTheory Representation Shahidi SmoothWeakIntegral
open scoped BigOperators

universe uF uV

section TensorMaps

variable {K : Type uF} [Field K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  {V V' W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear m K) V} {π' : Representation ℂ (GeneralLinear m K) V'}
  (τ : Representation ℂ (GeneralLinear n K) W)

private def pairMapFirst (a : π.IntertwiningMap π') :
    (pairRepresentation hm hn π τ).IntertwiningMap (pairRepresentation hm hn π' τ) :=
  FiniteTensor.externalMap (ρ := pairFamily π τ) (σ := pairFamily π' τ)
    (fun i => match i with
      | 0 => a
      | 1 => IntertwiningMap.id τ)

variable (π) in
private theorem pairProj_single {d : ℕ} (i j : Fin d)
    (x : PiTensorProduct ℂ (pairCarrier V W)) :
    pairMapFirst hm hn τ (Clifford.piProj (fun _ : Fin d => π) i)
      (pairMapFirst hm hn τ (Clifford.piSingle (fun _ : Fin d => π) j) x) =
      if i = j then x else 0 := by
  let P := pairMapFirst hm hn τ (Clifford.piProj (fun _ : Fin d => π) i)
  let J := pairMapFirst hm hn τ (Clifford.piSingle (fun _ : Fin d => π) j)
  have h (z : ∀ k, pairCarrier V W k) :
      P (J (PiTensorProduct.tprod ℂ z)) = if i = j then PiTensorProduct.tprod ℂ z else 0 := by
    dsimp only [P, J, pairMapFirst]
    rw [FiniteTensor.externalMap_tprod, FiniteTensor.externalMap_tprod]
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      subst i
      congr 1
      funext k
      fin_cases k
      · change (Pi.single j (z 0) : Fin d → V) j = z 0
        exact Pi.single_eq_same j _
      · rfl
    · rw [ite_eq_right hij]
      apply (PiTensorProduct.tprod ℂ).map_coord_zero (0 : Fin 2)
      change (Pi.single j (z 0) : Fin d → V) i = 0
      simp [hij]
  change P (J x) = _
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c z =>
    rw [map_smul, map_smul, h]
    split_ifs <;> simp only [smul_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs <;> simp only [add_zero]

end TensorMaps

section Local

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{uF} p} (T : K.TopologicalData)
  {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : ℂ)
  {V V' W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear m K.Carrier) V}
  {π' : Representation ℂ (GeneralLinear m K.Carrier) V'}
  (τ : Representation ℂ (GeneralLinear n K.Carrier) W)

set_option maxHeartbeats 600000 in
private def mapSourceFirst (a : π.IntertwiningMap π')
    (f : T.ShahidiSourceSpace hm hn s π τ) : T.ShahidiSourceSpace hm hn s π' τ := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup (m + n)
  let P := (twoBlocks m n hm hn).parabolic K.Carrier
  let J := pairMapFirst hm hn τ a
  let a' : (T.shahidiSourceInducing hm hn s π τ).IntertwiningMap
      (T.shahidiSourceInducing hm hn s π' τ) :=
    { toLinearMap := J.toLinearMap
      isIntertwining' := fun q => LinearMap.ext fun z => by
        change J (T.shahidiSourceInducing hm hn s π τ q z) =
          T.shahidiSourceInducing hm hn s π' τ q (J z)
        rw [T.isSourceCovariance_shahidiSource hm hn s π τ q z,
          T.isSourceCovariance_shahidiSource hm hn s π' τ q (J z), map_smul]
        exact congrArg (_ • ·) (J.isIntertwining _ _ ((twoBlocks m n hm hn).leviProjection K.Carrier q) z) }
  exact Induction.smoothInducedMap P a' f

private theorem mapSourceFirst_eval (a : π.IntertwiningMap π')
    (f : T.ShahidiSourceSpace hm hn s π τ) (g : GeneralLinear (m + n) K.Carrier) :
    T.shahidiSourceEval hm hn s π' τ (mapSourceFirst T hm hn s τ a f) g =
      pairMapFirst hm hn τ a (T.shahidiSourceEval hm hn s π τ f g) := rfl

variable [MeasurableSpace K.Carrier] [MeasurableAdd₂ K.Carrier] [MeasurableMul K.Carrier]

/-- A finite family of algebraic coefficient functionals tests the sum of intertwining
values whenever its summed scalar integrand is integrable. -/
def ShahidiIntertwiningFiniteEvaluationStatement : Prop :=
  letI := T.topology
  ∀ [BorelSpace (Matrix (Fin n) (Fin m) K.Carrier)]
    {μ : Measure (Matrix (Fin n) (Fin m) K.Carrier)} [μ.IsAddHaarMeasure]
    (hμ : IsModulusScaling hm hn T.shahidiAbsoluteValue μ)
    (hπ : IsSmooth π) (hτ : IsSmooth τ) (d : ℕ)
    (f : Fin d → T.shahidiSourceDomain hm hn s π τ μ) (g : GeneralLinear (m + n) K.Carrier)
    (Λ : Fin d → Module.Dual ℂ (PiTensorProduct ℂ (pairCarrier V W))),
    MeasureTheory.Integrable (fun x => ∑ i, Λ i (T.shahidiSourceEval hm hn s π τ (f i).val
      (blockWeyl m n K.Carrier * intertwiningUnipotent m n K.Carrier x * g))) μ →
    (∫ x, ∑ i, Λ i (T.shahidiSourceEval hm hn s π τ (f i).val
      (blockWeyl m n K.Carrier * intertwiningUnipotent m n K.Carrier x * g)) ∂μ) =
      ∑ i, Λ i (pairFlip.symm (T.shahidiTargetEval hm hn s π τ
        (T.shahidiIntertwining hm hn s π τ hμ hπ hτ (f i)) g))

set_option maxHeartbeats 900000 in
theorem shahidiIntertwining_eval_finset :
    T.ShahidiIntertwiningFiniteEvaluationStatement hm hn s (π := π) τ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup (m + n)
  let := T.leviTopologicalGroup (twoBlocks m n hm hn)
  intro _ μ _ hμ hπ hτ d f g Λ hΛ
  let ρ := Clifford.piRepresentation (fun _ : Fin d => π)
  have hρ : IsSmooth ρ := by
    intro z
    choose U hU using fun i => hπ (z i)
    refine ⟨OpenSubgroup.iInfOfFinite U, fun k => ?_⟩
    funext i
    exact hU i ⟨k, OpenSubgroup.iInfOfFinite_le U i k.property⟩
  let j (i : Fin d) := pairMapFirst hm hn τ (Clifford.piSingle (fun _ : Fin d => π) i)
  let q (i : Fin d) := pairMapFirst hm hn τ (Clifford.piProj (fun _ : Fin d => π) i)
  let L : Module.Dual ℂ (PiTensorProduct ℂ (pairCarrier (Fin d → V) W)) :=
    ∑ i, (Λ i).comp (q i).toLinearMap
  have hL (z : Fin d → PiTensorProduct ℂ (pairCarrier V W)) :
      L (∑ i, j i (z i)) = ∑ i, Λ i (z i) := by
    have hq (i : Fin d) : q i (∑ l, j l (z l)) = z i := by
      rw [map_sum]
      simp only [q, j, pairProj_single]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, hq]
  let b : T.ShahidiSourceSpace hm hn s ρ τ :=
    ∑ i, mapSourceFirst T hm hn s τ (Clifford.piSingle (fun _ : Fin d => π) i) (f i).val
  have hb (y : GeneralLinear (m + n) K.Carrier) :
      T.shahidiSourceEval hm hn s ρ τ b y =
        ∑ i, j i (T.shahidiSourceEval hm hn s π τ (f i).val y) := by
    change (T.shahidiSourceFunction hm hn s ρ τ) (∑ i, mapSourceFirst T hm hn s τ
      (Clifford.piSingle (fun _ : Fin d => π) i) (f i).val) y = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mapSourceFirst_eval T hm hn s τ _ _ y
  let point (y : GeneralLinear (m + n) K.Carrier) (x : Matrix (Fin n) (Fin m) K.Carrier) :=
    blockWeyl m n K.Carrier * intertwiningUnipotent m n K.Carrier x * y
  let value (i : Fin d) (y : GeneralLinear (m + n) K.Carrier) :=
    pairFlip.symm (T.shahidiTargetEval hm hn s π τ
      (T.shahidiIntertwining hm hn s π τ hμ hπ hτ (f i)) y)
  have hWeak : HasIntertwiningIntegral m n (pairRepresentation hm hn ρ τ) μ
      (T.shahidiSourceEval hm hn s ρ τ b) (fun y => ∑ i, j i (value i y)) := by
    intro y ℓ
    have h (i : Fin d) := ((T.hasIntegral_shahidiIntertwining hm hn s hμ hπ hτ (f i) y).map
      (j i)) ℓ
    have hInt : ∀ i ∈ Finset.univ, MeasureTheory.Integrable
        (fun x => ℓ.val (j i (T.shahidiSourceEval hm hn s π τ (f i).val (point y x)))) μ :=
      fun i _ => (h i).1
    simp only [intertwiningIntegrand_apply, hb, map_sum]
    exact ⟨integrable_finsetSum _ hInt, (integral_finsetSum _ hInt).trans
      (Finset.sum_congr rfl fun i _ => (h i).2)⟩
  have hDom : b ∈ T.shahidiSourceDomain hm hn s ρ τ μ :=
    (mem_convergenceDomain hm hn ρ τ μ b).mpr (mem_intertwiningDomain.mpr ⟨_, hWeak⟩)
  let b' : T.shahidiSourceDomain hm hn s ρ τ μ := ⟨b, hDom⟩
  have hOut : pairFlip.symm (T.shahidiTargetEval hm hn s ρ τ
        (T.shahidiIntertwining hm hn s ρ τ hμ hρ hτ b') g) = ∑ i, j i (value i g) :=
    HasIntegral.unique (T.leviCompactOpenCofinal (twoBlocks m n hm hn))
      (isSmooth_pairRepresentation hm hn hρ hτ)
      (T.hasIntegral_shahidiIntertwining hm hn s hμ hρ hτ b' g) (hWeak g)
  have hScalar (x : Matrix (Fin n) (Fin m) K.Carrier) :
      L (T.shahidiSourceEval hm hn s ρ τ b (point g x)) =
        ∑ i, Λ i (T.shahidiSourceEval hm hn s π τ (f i).val (point g x)) :=
    (congrArg L (hb (point g x))).trans (hL _)
  have hInt : MeasureTheory.Integrable
      (fun x => L (T.shahidiSourceEval hm hn s ρ τ b'.val (point g x))) μ :=
    hΛ.congr (ae_of_all _ fun x => (hScalar x).symm)
  have hEval := T.shahidiIntertwining_eval_linear hm hn s ρ τ hμ hρ hτ b' g L hInt
  refine (integral_congr_ae (ae_of_all _ fun x => (hScalar x).symm)).trans ?_
  exact hEval.symm.trans ((congrArg L hOut).trans (hL _))

end Local

end Langlands.PadicField.TopologicalData
