import Langlands.Endoscopy.GlobalPacket.Exhaustion.RestrictedHilbert
import Langlands.Analysis.PositiveKernelHilbert
import Langlands.Representation.Unitary.TemperedComponentGNS
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Completion and continuity of the Hilbert restricted product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.Analysis Filter
open scoped ComplexConjugate InnerProductSpace TensorProduct Topology Classical

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

namespace UnitaryFactors
variable {A I : Type} [Group A] [TopologicalSpace A] (P : UnitaryFactors.{w} A I)

private def coeff (x y : P.Family) : ℂ := ∏ᶠ i, ⟪x.val i, y.val i⟫_ℂ

private theorem coeff_eq (x y : P.Family) (S : Finset I)
    (hx : ∀ i ∉ S, x.val i = P.unit i) (hy : ∀ i ∉ S, y.val i = P.unit i) :
    P.coeff x y = ∏ i ∈ S, ⟪x.val i, y.val i⟫_ℂ := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  by_contra h
  apply hi
  change ⟪x.val i, y.val i⟫_ℂ = 1
  rw [hx i h, hy i h]
  exact inner_self_eq_one_of_norm_eq_one (P.normalized i)

private theorem coeff_conj (x y : P.Family) : conj (P.coeff y x) = P.coeff x y := by
  obtain ⟨S, hs⟩ := x.property
  obtain ⟨T, ht⟩ := y.property
  have hx : ∀ i ∉ S ∪ T, x.val i = P.unit i := fun i h => hs i (fun hi => h (Finset.mem_union_left _ hi))
  have hy : ∀ i ∉ S ∪ T, y.val i = P.unit i := fun i h => ht i (fun hi => h (Finset.mem_union_right _ hi))
  rw [P.coeff_eq x y _ hx hy, P.coeff_eq y x _ hy hx, map_prod]
  exact Finset.prod_congr rfl fun i _ => inner_conj_symm _ _

variable [Nonempty I]

private theorem finite_gram (S : Finset I) :
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (v : P.Family → V), ∀ x y, ⟪v x, v y⟫_ℂ = ∏ i ∈ S, ⟪x.val i, y.val i⟫_ℂ := by
  induction S using Finset.induction_on with
  | empty =>
    let i := Classical.arbitrary I
    refine ⟨P.H i, inferInstance, inferInstance, fun _ => P.unit i, fun x y => ?_⟩
    rw [Finset.prod_empty]
    exact inner_self_eq_one_of_norm_eq_one (P.normalized i)
  | @insert i S hi ih =>
    obtain ⟨V, _, _, v, hv⟩ := ih
    refine ⟨P.H i ⊗[ℂ] V, inferInstance, inferInstance, fun x => x.val i ⊗ₜ[ℂ] v x, ?_⟩
    intro x y
    rw [TensorProduct.inner_tmul, hv, Finset.prod_insert hi]

private theorem coeff_nonneg (f : P.Family →₀ ℂ) : 0 ≤ (kernelForm P.coeff f f).re := by
  choose s hs using fun x : P.Family => x.property
  let S := f.support.biUnion s
  have h (x : P.Family) (hx : x ∈ f.support) : ∀ i ∉ S, x.val i = P.unit i :=
    fun i hi => hs x i fun h' => hi (Finset.mem_biUnion.mpr ⟨x, hx, h'⟩)
  obtain ⟨V, _, _, v, hv⟩ := P.finite_gram S
  have e : kernelForm P.coeff f f = kernelForm
      (fun x y => ⟪(ContinuousLinearMap.id ℂ V) (v x), v y⟫_ℂ) f f := by
    unfold kernelForm
    refine Finsupp.sum_congr fun x hx => Finsupp.sum_congr fun y hy => ?_
    rw [P.coeff_eq x y S (h x hx) (h y hy), ← hv]
    rfl
  rw [e, kernelForm_inner]
  exact @inner_self_nonneg ℂ V _ _ _ (f.sum fun i a => a • v i)

private def kernel : PositiveKernel P.Family :=
  ⟨P.coeff, P.coeff_conj, P.coeff_nonneg⟩

private theorem coeff_move (g : A) (x y : P.Family) :
    P.kernel (P.move g x) (P.move g y) = P.kernel x y := by
  change (∏ᶠ i, ⟪P.π i g (x.val i), P.π i g (y.val i)⟫_ℂ) = P.coeff x y
  unfold coeff
  congr 1
  funext i
  let l : P.H i →ₗᵢ[ℂ] P.H i := ⟨(P.π i g).toLinearMap, P.isometric i g⟩
  exact l.inner_map_map _ _

private def shift (g : A) := P.kernel.isometryOfMap P.kernel (P.move g) (P.coeff_move g)

private theorem shift_vec (g : A) (x : P.Family) :
    P.shift g (P.kernel.vec x) = P.kernel.vec (P.move g x) :=
  P.kernel.isometryOfMap_vec P.kernel _ _ _

private def actionHom : A →* (P.kernel.Space →L[ℂ] P.kernel.Space) where
  toFun g := (P.shift g).toContinuousLinearMap
  map_one' := by
    apply P.kernel.clm_ext_vec
    intro x
    change P.shift 1 (P.kernel.vec x) = P.kernel.vec x
    rw [P.shift_vec]
    congr 1
    exact Subtype.ext (funext fun i => by change P.π i 1 (x.val i) = x.val i; rw [map_one]; rfl)
  map_mul' g h := by
    apply P.kernel.clm_ext_vec
    intro x
    change P.shift (g * h) (P.kernel.vec x) = P.shift g (P.shift h (P.kernel.vec x))
    rw [P.shift_vec, P.shift_vec, P.shift_vec]
    congr 1
    refine Subtype.ext (funext fun i => ?_)
    change P.π i (g * h) (x.val i) = P.π i g (P.π i h (x.val i))
    rw [map_mul]
    rfl

private theorem scalar_continuous (x y : P.Family) :
    Continuous (fun g => ⟪P.actionHom g (P.kernel.vec x), P.kernel.vec y⟫_ℂ) := by
  obtain ⟨S, hs⟩ := x.property
  obtain ⟨T, ht⟩ := y.property
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨B, hb⟩ := P.fixed g
  let R := S ∪ T ∪ B
  have hc : Continuous (fun a => ∏ i ∈ R, ⟪P.π i a (x.val i), y.val i⟫_ℂ) := by
    refine continuous_finsetProd R fun i _ => ?_
    exact ((P.continuous i).comp (continuous_id.prodMk continuous_const)).inner continuous_const
  refine hc.continuousAt.congr ?_
  filter_upwards [hb] with a ha
  change _ = ⟪P.shift a (P.kernel.vec x), P.kernel.vec y⟫_ℂ
  rw [P.shift_vec, P.kernel.inner_vec_vec]
  symm
  refine P.coeff_eq (P.move a x) y R ?_ ?_
  · intro i hi
    simp only [R, Finset.mem_union, not_or] at hi
    change P.π i a (x.val i) = P.unit i
    rw [hs i hi.1.1]
    exact ha i hi.2
  · intro i hi
    simp only [R, Finset.mem_union, not_or] at hi
    exact ht i hi.1.2

private theorem orbit_continuous (x : P.Family) : Continuous fun g => P.actionHom g (P.kernel.vec x) := by
  let v := P.kernel.vec x
  have hn (g : A) : ‖P.actionHom g v‖ = ‖v‖ := (P.shift g).norm_map v
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hc : Continuous (fun h => ⟪P.actionHom h v, P.actionHom g v⟫_ℂ) := by
    have he : P.actionHom g v = P.kernel.vec (P.move g x) := P.shift_vec g x
    rw [he]
    exact P.scalar_continuous x _
  have hd : Continuous (fun h => dist (P.actionHom h v) (P.actionHom g v)) := by
    have he (h : A) : dist (P.actionHom h v) (P.actionHom g v) =
        Real.sqrt (‖v‖ ^ 2 - 2 * (⟪P.actionHom h v, P.actionHom g v⟫_ℂ).re + ‖v‖ ^ 2) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), @norm_sub_sq ℂ, hn, hn]
      rfl
    simp_rw [he]
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hc))
      |>.add continuous_const).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_self] using hd.tendsto g

end UnitaryFactors

/-- Complete the elementary Gram kernel and extend the simultaneous action. -/
theorem restrictedHilbert : RestrictedHilbertStatement.{w} := by
  intro A I _ _ _ _ _ _ _ P
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  refine ⟨{ V := P.kernel.Space
            vec := P.kernel.vec
            pairing := P.kernel.inner_vec_vec
            dense := P.kernel.dense_span_vec
            ρ := P.actionHom
            continuous := ?_
            isometric := fun g => (P.shift g).norm_map
            action := P.shift_vec }⟩
  apply TemperedComponent.isContinuousRepresentation_of_dense _ _ (Set.range P.kernel.vec)
    P.kernel.dense_span_vec
  · rintro _ ⟨x, rfl⟩
    exact P.orbit_continuous x
  · intro g
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact ((P.shift g).norm_map x).le

end Langlands.Endoscopy.GlobalPacket.Exhaustion
