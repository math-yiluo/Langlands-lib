import Langlands.Representation.Archimedean.NormContinuousDual
import Langlands.Representation.Archimedean.RealContragredientProof
import Langlands.Representation.Archimedean.RealSmoothCompactFiniteDensity
import Langlands.Representation.Archimedean.RealSmoothGKModule

/-! # The compact-finite contragredient of a real Banach realization -/

noncomputable section

open Langlands.KFiniteDual MeasureTheory
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator MonoidAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealSmoothBanachDual

open DerivativeSmoothVectors

attribute [local instance 100] LieRing.ofAssociativeRing

section Pairing

variable {A B C : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  (P : Aˣ →* (B →L[ℂ] B)) (Q : Aˣ →* (C →L[ℂ] C))

local notation "J" => 𝓘(ℝ, A)
local notation "δ" => derivativeCLM J P []
local notation "δ'" => derivativeCLM J Q []

omit [CompleteSpace B] in
private theorem hasDerivAt_emptyWord_line (hP : IsContinuousRepresentation P)
    (X : A) (v : DerivativeSmoothVectors J P) :
    HasDerivAt (fun t : ℝ => δ (unitsChartAction P (1 + t • X, v)))
      (δ (operator J P X v)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => 1 + t • X) X 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : A)
  have h := hasDerivAt_unitsChartOrbit P hP 1 v hc (by simp)
  rw [Langlands.Analysis.hasDerivAt_iff_tendsto_slope_tvs] at h ⊢
  let a := fun t : ℝ => unitsChartAction P (1 + t • X, v)
  let e := (derivativeCLM J P []).restrictScalars ℝ
  simp only [inv_one, Units.val_one, one_mul, map_one, Module.End.one_apply] at h
  have he := (e.continuous.tendsto _).comp h
  change Filter.Tendsto (slope ((e : _ →ₗ[ℝ] B) ∘ a) 0) _
    (nhds (e (operator J P X v)))
  exact he.congr (fun t => (e.toLinearMap.slope_comp a 0 t).symm)

omit [CompleteSpace B] [CompleteSpace C] in
private theorem invariant_operator (hP : IsContinuousRepresentation P)
    (hQ : IsContinuousRepresentation Q) (F : C →L[ℝ] (B →L[ℝ] ℂ))
    (hF : ∀ g u w, F (Q g w) (P g u) = F w u)
    (X : A) (v : DerivativeSmoothVectors J P) (w : DerivativeSmoothVectors J Q) :
    F (δ' w) (δ (operator J P X v)) + F (δ' (operator J Q X w)) (δ v) = 0 := by
  let c := fun t : ℝ => (unitsValueChart A).symm (1 + t • X)
  have hL := F.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_emptyWord_line Q hQ X w)
  have h := hL.clm_apply (hasDerivAt_emptyWord_line P hP X v)
  have hc : c 0 = 1 := by
    simpa only [c, zero_smul, add_zero, Units.val_one] using unitsValueChart_symm_val (1 : Aˣ)
  have he (t : ℝ) : F (δ' (unitsChartAction Q (1 + t • X, w)))
      (δ (unitsChartAction P (1 + t • X, v))) = F (δ' w) (δ v) := hF (c t) (δ v) (δ' w)
  have hz := h.unique ((hasDerivAt_const (0 : ℝ) (F (δ' w) (δ v))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall he))
  change F (δ' (operator J Q X w)) (P (c 0) (δ v)) +
    F (Q (c 0) (δ' w)) (δ (operator J P X v)) = 0 at hz
  simpa only [hc, map_one, one_apply_eq_self, add_comm] using hz

end Pairing

universe uV uE

variable (n : ℕ) {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E))

local notation "G" => Langlands.GeneralLinear n ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" => matrixModel ℝ n
local notation "S" => NormContinuousDual.representation R
local notation "D" => DerivativeSmoothVectors I R
local notation "D'" => DerivativeSmoothVectors I S
local notation "ε" => derivativeCLM I R []
local notation "ε'" => derivativeCLM I S []
private def compactDualRep : Representation ℂ K D' :=
  (DerivativeSmoothVectors.representation I S).comp (Unitary.toUnits : K →* G)

private theorem denseRange_compactFinite (P : G →* (E →L[ℂ] E)) [CompleteSpace E]
    (hP : IsContinuousRepresentation P) :
    DenseRange (fun v : smoothKFinite ℝ n P => derivativeCLM I P [] v.val) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  have hD : DenseRange (derivativeCLM I P []) :=
    (dense_smoothVectors_units P (Measure.haar : Measure G) hP).denseRange_val.comp
      (toSmooth I P).surjective.denseRange continuous_subtype_val
  have hK : DenseRange (Subtype.val : smoothKFinite ℝ n P → DerivativeSmoothVectors I P) := by
    rw [DenseRange, Subtype.range_coe]
    exact realSmoothCompactFiniteDensity n E P hP
  exact hD.comp hK (derivativeCLM I P []).continuous

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V)
  (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (j : V →ₗ[ℂ] DerivativeSmoothVectors (matrixModel ℝ n) R)

-- The compact action alone suffices for restriction of functionals.
private def CompactEquivariant : Prop :=
  ∀ (k : K) v, j (ρ k v) =
    DerivativeSmoothVectors.representation I R (Unitary.toUnits k) (j v)

local notation "j₀" => (LinearMap.comp (ContinuousLinearMap.toLinearMap (derivativeCLM I R [])) j)

private def restrictLinear (q : V →ₗ[ℂ] E) : D' →ₗ[ℂ] Module.Dual ℂ V := by
  refine { toFun := fun L => (ε' L).val.toLinearMap.comp q, map_add' := ?_, map_smul' := ?_ }
  · intro L L'
    apply LinearMap.ext
    intro v
    change (ε' (L + L')).val (q v) = (ε' L).val (q v) + (ε' L').val (q v)
    rw [map_add]
    rfl
  · intro c L
    apply LinearMap.ext
    intro v
    change (ε' (c • L)).val (q v) = c • (ε' L).val (q v)
    rw [map_smul]
    rfl

private theorem restriction_compact (hj : CompactEquivariant n R ρ j)
    (k : K) (L : D') :
    restrictLinear n R j₀ (compactDualRep n R k L) =
      ρ.dual k (restrictLinear n R j₀ L) := by
  apply LinearMap.ext
  intro v
  change (S (Unitary.toUnits k) (ε' L)).val (ε (j v)) = (ε' L).val (ε (j (ρ k⁻¹ v)))
  rw [NormContinuousDual.representation_apply, ← map_inv (Unitary.toUnits : K →* G), hj k⁻¹]
  rfl

private def restrictIntertwiner (hj : CompactEquivariant n R ρ j) :
    Representation.IntertwiningMap (compactDualRep n R) ρ.dual :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (compactDualRep n R) ρ.dual
    (restrictLinear n R j₀) (restriction_compact n R ρ j hj)

/-- Restriction of a compact-finite smooth functional to the algebraic compact-finite dual. -/
def restriction (hj : CompactEquivariant n R ρ j) :
    smoothKFinite ℝ n S →ₗ[ℂ] kDual ρ := by
  let T := restrictIntertwiner n R ρ j hj
  refine (T.toLinearMap.comp (smoothKFinite ℝ n S).subtype).codRestrict (kDual ρ) ?_
  intro L
  exact (show FiniteVectors.IsFiniteVector (compactDualRep n R) L.val from L.property).map T

@[simp] theorem restrict_apply_apply (hj : CompactEquivariant n R ρ j)
    (L : smoothKFinite ℝ n S) (v : V) :
    (restriction n R ρ j hj L).val v = (ε' L.val).val (ε (j v)) := rfl

private theorem injective_emptyWord {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : G →* (B →L[ℂ] B)) : Function.Injective (derivativeCLM I P []) := by
  intro x y h
  apply (toSmooth I P).injective
  apply Subtype.ext
  exact h

theorem restrict_injective (hj : CompactEquivariant n R ρ j) (hd : DenseRange j₀) :
    Function.Injective (restriction n R ρ j hj) := by
  intro L L' h
  apply Subtype.ext
  apply injective_emptyWord n S
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply congrFun (hd.equalizer (ε' L.val).val.continuous (ε' L'.val).val.continuous ?_) v
  exact funext fun w => congrArg (fun a : kDual ρ => a.val w) h

variable [CompleteSpace E]

private theorem dualContinuous (hR : IsContinuousRepresentation R) : IsContinuousRepresentation S := by
  let : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  exact NormContinuousDual.isContinuousRepresentation R hR

theorem restrict_surjective (hR : IsContinuousRepresentation R)
    (hj : CompactEquivariant n R ρ j) (hinj : Function.Injective j)
    (hgk : IsRealGKModule n ρ π) (hadm : IsAdmissibleGKModule ρ) :
    Function.Surjective (restriction n R ρ j hj) := by
  let : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  let : CompleteSpace (NormContinuousDual.space R) := NormContinuousDual.completeSpace R hR
  let : IsSemisimpleModule ℂ[K] ρ.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule hgk.1 hgk.2.1
  let K' := compactDualRep n R
  let F := FiniteVectors.subrepresentation K'
  let T := restrictIntertwiner n R ρ j hj
  let W : Subrepresentation ρ.dual :=
    { toSubmodule := F.toSubmodule.map T.toLinearMap
      apply_mem_toSubmodule := by
        intro k w
        rintro ⟨L, hL, rfl⟩
        exact ⟨K' k L, F.apply_mem_toSubmodule k hL,
          LinearMap.congr_fun (T.isIntertwining' k) L⟩ }
  have hW : ∀ w ∈ W, FiniteVectors.IsFiniteVector ρ.dual w := by
    rintro _ ⟨L, hL, rfl⟩
    exact (show FiniteVectors.IsFiniteVector K' L from hL).map T
  have hsep (v : V) (hv : ∀ L ∈ W, L v = 0) : v = 0 := by
    by_contra hn
    have hv₀ : ε (j v) ≠ 0 := fun h => hn <| hinj <|
      (injective_emptyWord n R) (by simpa only [map_zero] using h)
    obtain ⟨L, hL⟩ := NormContinuousDual.separates R hR hv₀
    have hd := denseRange_compactFinite n S (dualContinuous n R hR)
    have he : (fun Q : NormContinuousDual.space R => Q.val (ε (j v))) = fun _ => (0 : ℂ) := by
      apply hd.equalizer ((ContinuousLinearMap.apply ℂ ℂ (ε (j v))).continuous.comp
        continuous_subtype_val) continuous_const
      funext Q
      exact hv (T Q.val) ⟨Q.val, Q.property, rfl⟩
    exact hL (congrFun he L)
  intro w
  obtain ⟨L, hL, hw⟩ := Langlands.KFiniteDual.mem_of_separating
    (Langlands.KFiniteDual.finiteDimensional_block hgk.1 hgk.2.1 hadm) W hW hsep w.property
  exact ⟨⟨L, hL⟩, Subtype.ext hw⟩

/-- Evaluation is infinitesimally invariant on both genuine smooth carriers. -/
theorem evaluation_operator (hR : IsContinuousRepresentation R) (X : M) (v : D) (L : D') :
    (ε' L).val (ε (operator I R X v)) + (ε' (operator I S X L)).val (ε v) = 0 := by
  let B : NormContinuousDual.space R →L[ℝ] (E →L[ℝ] ℂ) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E ℂ ℝ ℝ).toContinuousLinearMap.comp
      ((NormContinuousDual.space R).subtypeL.restrictScalars ℝ)
  have hB (g : G) (w : E) (q : NormContinuousDual.space R) : B (S g q) (R g w) = B q w := by
    change (S g q).val (R g w) = q.val w
    rw [NormContinuousDual.representation_apply, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel, map_one, one_apply_eq_self]
  exact invariant_operator R S hR (dualContinuous n R hR) B hB X v L

/-- A dense, injective admissible realization identifies the genuine smooth compact-finite
contragredient with the algebraic compact-finite dual. -/
def equiv (hR : IsContinuousRepresentation R)
    (hj : IsSmoothGKIntertwiner ℝ n R ρ π j) (hd : DenseRange j₀) (hinj : Function.Injective j)
    (hgk : IsRealGKModule n ρ π) (hadm : IsAdmissibleGKModule ρ) :
    smoothKFinite ℝ n S ≃ₗ[ℂ] kDual ρ :=
  LinearEquiv.ofBijective (restriction n R ρ j hj.1)
    ⟨restrict_injective n R ρ j hj.1 hd, restrict_surjective n R ρ π j hR hj.1 hinj hgk hadm⟩

set_option maxHeartbeats 800000 in
theorem equiv_symm_isSmoothGKIntertwiner (hR : IsContinuousRepresentation R)
    (hj : IsSmoothGKIntertwiner ℝ n R ρ π j) (hd : DenseRange j₀) (hinj : Function.Injective j)
    (hgk : IsRealGKModule n ρ π) (hadm : IsAdmissibleGKModule ρ) :
    let e := equiv n R ρ π j hR hj hd hinj hgk hadm
    IsSmoothGKIntertwiner ℝ n S (kDualRep ρ) (RealContragredient.dualLie hgk)
      ((smoothKFinite ℝ n S).subtype.comp e.symm.toLinearMap) := by
  intro e
  have hS := dualContinuous n R hR
  have he (L : smoothKFinite ℝ n S) (v : V) :
      (e L).val v = (ε' L.val).val (ε (j v)) := rfl
  constructor
  · intro k w
    have h (L : smoothKFinite ℝ n S) :
        e (smoothKFiniteRepresentation ℝ n S k L) = kDualRep ρ k (e L) := by
      apply Subtype.ext
      change restrictLinear n R j₀ (compactDualRep n R k L.val) =
        ρ.dual k (restrictLinear n R j₀ L.val)
      exact restriction_compact n R ρ j hj.1 k L.val
    have hw : e.symm (kDualRep ρ k w) = smoothKFiniteRepresentation ℝ n S k (e.symm w) := by
      apply e.injective
      rw [e.apply_symm_apply, h, e.apply_symm_apply]
    exact congrArg Subtype.val hw
  · intro X w
    let Y : ℂ ⊗[ℝ] M := (1 : ℂ) ⊗ₜ[ℝ] X
    have h (L : smoothKFinite ℝ n S) :
        e (RealSmoothGK.lieAction n S hS Y L) = RealContragredient.dualLie hgk Y (e L) := by
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      change (e (RealSmoothGK.lieAction n S hS Y L)).val v =
        (RealContragredient.dualLie hgk Y (e L)).val v
      rw [RealContragredient.dualLie_apply_apply, he, he]
      rw [RealSmoothGK.lieAction_one_tmul, hj.2 X]
      exact eq_neg_of_add_eq_zero_right (evaluation_operator n R hR X (j v) L.val)
    have hw : e.symm (RealContragredient.dualLie hgk Y w) =
        RealSmoothGK.lieAction n S hS Y (e.symm w) := by
      apply e.injective
      rw [e.apply_symm_apply, h, e.apply_symm_apply]
    exact (congrArg Subtype.val hw).trans (RealSmoothGK.lieAction_one_tmul n S hS X (e.symm w))

/-- The algebraic compact-finite dual of a dense admissible real realization identifies with
the compact-finite vectors of its smooth norm-continuous contragredient. -/
def RealSmoothBanachDualStatement : Prop :=
  ∀ (m : ℕ) (F : Type uE) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (P : Langlands.GeneralLinear m ℝ →* (F →L[ℂ] F))
    (U : Type uV) [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (Matrix.unitaryGroup (Fin m) ℝ) U)
    (τ : (ℂ ⊗[ℝ] Matrix (Fin m) (Fin m) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ U)
    (a : U →ₗ[ℂ] DerivativeSmoothVectors (matrixModel ℝ m) P)
    (h : IsRealGKModule m σ τ), IsAdmissibleGKModule σ → IsContinuousRepresentation P →
    IsSmoothGKIntertwiner ℝ m P σ τ a → Function.Injective a →
    DenseRange ((derivativeCLM (matrixModel ℝ m) P []).toLinearMap.comp a) →
    ∃ e : kDual σ ≃ₗ[ℂ] smoothKFinite ℝ m (NormContinuousDual.representation P),
      IsSmoothGKIntertwiner ℝ m (NormContinuousDual.representation P)
        (kDualRep σ) (RealContragredient.dualLie h)
        ((smoothKFinite ℝ m (NormContinuousDual.representation P)).subtype.comp e.toLinearMap) ∧
      ∀ L v, ((derivativeCLM (matrixModel ℝ m) (NormContinuousDual.representation P) [])
        (e L).val).val ((derivativeCLM (matrixModel ℝ m) P []) (a v)) = L.val v

theorem realSmoothBanachDual : RealSmoothBanachDualStatement.{uV, uE} := by
  intro m F _ _ _ P U _ _ σ τ a h hadm hP ha hinj hd
  let e := equiv m P σ τ a hP ha hd hinj h hadm
  refine ⟨e.symm, equiv_symm_isSmoothGKIntertwiner m P σ τ a hP ha hd hinj h hadm, ?_⟩
  intro L v
  exact congrArg (fun q : kDual σ => q.val v) (e.apply_symm_apply L)

end Langlands.Archimedean.RealSmoothBanachDual
