import Langlands.Representation.RealReductive.CartanGalleryGraphStatement
import Langlands.Representation.RealReductive.PolynomialReciprocalGraphProof
import Langlands.Representation.RealReductive.PositiveAdjointExpProof
import Langlands.Representation.RealReductive.CartanGalleryJacobianProof

open Module Topology Langlands.RealReductive.AdjointEnd Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

namespace RealReductiveGroup.CartanRootFrame.Gallery

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {B : R.CartanRootFrame h} {f : Dual ℝ (h →ₗ[ℝ] ℂ)} (W : B.Gallery f)

local notation "L" => R.complexLieAlgebra
local notation "E" => Module.End ℂ L

private theorem line_smooth {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (c : C) (t : ℂ) : ContDiffAt ℂ 1 (fun z : ℂ => z • c) t :=
  contDiffAt_id.smul contDiffAt_const

private theorem root_exp (i : Fin W.n) :
    let x := fun z : ℂ => expAd L (z • B.b (W.order i).val)
    HasPolynomialCoordinates x ∧ ∀ t, ContDiffAt ℂ 1 x t := by
  let j := (W.order i).val
  let D := LinearMap.toSpanSingleton ℂ E (LieAlgebra.ad ℂ L (B.b j))
  let s := Finset.range (Fintype.card (Fin (finrank ℂ L)) + 1)
  have he : (fun z : ℂ => expAd L (z • B.b j)) =
      fun z => ∑ n ∈ s, (n.factorial : ℂ)⁻¹ • (D z) ^ n := by
    funext z
    have hb : B.b j ∈ Fgt B.b (f ∘ B.root) 0 := basis_mem_supp B.b (W.order i).property
    have hx := positiveAdjointExp L _ B.b _ (B.graded f) _
      ((Fgt B.b (f ∘ B.root) 0).smul_mem z hb)
    rw [hx.2.1, map_smul]
    rfl
  dsimp only
  rw [show (W.order i).val = j from rfl, he]
  constructor
  · apply HasPolynomialCoordinates.sum
    intro n _
    exact ((HasPolynomialCoordinates.linear (D.restrictScalars ℝ)).pow n).post
      (((n.factorial : ℂ)⁻¹ • (LinearMap.id : E →ₗ[ℂ] E)).restrictScalars ℝ)
  · intro t
    apply ContDiffAt.sum
    intro n _
    have hd : ContDiffAt ℂ 1 D t := by
      change ContDiffAt ℂ 1 (fun z : ℂ => z • LieAlgebra.ad ℂ L (B.b j)) t
      exact line_smooth (C := E) _ t
    exact (hd.pow n).const_smul _

private theorem multiplier_regular (i : Fin W.n) (r : Bool) :
    HasPolynomialCoordinates ((W.triple i).multiplier r) ∧
      ∀ t, ContDiffAt ℂ 1 ((W.triple i).multiplier r) t := by
  obtain ⟨hp, hs⟩ := W.root_exp i
  cases r with
  | false =>
    refine ⟨hp.comp (HasPolynomialCoordinates.linear (-LinearMap.id : ℂ →ₗ[ℝ] ℂ)), ?_⟩
    exact fun t => (hs (-t)).comp t contDiffAt_id.neg
  | true =>
    let x := fun z : ℂ => expAd L (z • B.b (W.order i).val)
    let M := x (-1) * expAd L (W.triple i).F * x (-1)
    exact ⟨hp.mul (.const M), fun t => (hs t).mul (contDiffAt_const (c := M))⟩

private noncomputable def steps (r : Fin W.n → Bool) : ReciprocalSteps E W.n where
  factor i := (W.triple i).multiplier (r i)
  polynomial i := (W.multiplier_regular i (r i)).1
  smooth i := (W.multiplier_regular i (r i)).2
  read i := (-(2 : ℂ)⁻¹) • ((B.b.coord (W.order i).val).comp
    (LinearMap.applyₗ (W.triple i).H))
  offset i := B.b.repr (W.triple i).H (W.order i).val / 2
  reciprocal := r

private theorem steps_read (r : Fin W.n → Bool) (i : Fin W.n) (U : E) :
    (W.steps r).read i U = -(B.b.repr (U (W.triple i).H) (W.order i).val) / 2 := by
  change -(2 : ℂ)⁻¹ * B.b.repr (U (W.triple i).H) (W.order i).val = _
  ring

variable {W} {T : Module.End ℂ R.complexLieAlgebra} (D : W.Run T)

private theorem op_eq (k : ℕ) (hk : k ≤ W.n) :
    (W.steps D.branch).op k (T, D.arg) = D.op k := by
  induction k with
  | zero => exact D.start.symm
  | succ k ih =>
    let i : Fin W.n := ⟨k, hk⟩
    rw [ReciprocalSteps.op_step _ i]
    rw [show D.op (k+1) = _ from D.step i]
    simp only [i, ih (Nat.le_of_succ_le hk)]
    rfl

private theorem param_eq : (W.steps D.branch).param (T, D.arg) = D.param := by
  funext i
  rw [ReciprocalSteps.param, W.steps_read, op_eq D i.val i.isLt.le, D.read_param,
    RootTriple.parameter, map_sub, Finsupp.sub_apply]
  change _ + B.b.repr (W.triple i).H (W.order i).val / 2 = _
  ring

private theorem residual_eq : (W.steps D.branch).residual (T, D.arg) = 0 := by
  funext i
  have he := D.equation i
  rw [ReciprocalSteps.residual, param_eq D]
  change (if D.branch i then D.param i * D.arg i - 1 else D.arg i - D.param i) = 0
  split at he <;> simp [*]

end RealReductiveGroup.CartanRootFrame.Gallery

private theorem section_tangent {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : E} {b : Y} {a : E → Y} {p : E × Y → Y}
    (hp : ContDiffAt ℂ 1 p (T, b)) (ha : a T = b) (hd : ContDiffAt ℂ 1 a T)
    (hz : ∀ᶠ U in 𝓝 T, p (U, a U) = 0) (U : E) :
    fderiv ℂ p (T, b) (U, fderiv ℂ a T U) = 0 := by
  subst b
  have h := (hp.differentiableAt one_ne_zero).hasFDerivAt.comp T
    ((hasFDerivAt_id (𝕜 := ℂ) T).prodMk (hd.differentiableAt one_ne_zero).hasFDerivAt)
  have he : (fun V => p (V, a V)) =ᶠ[𝓝 T] fun _ => 0 := hz
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_const] at hh
  exact DFunLike.congr_fun (h.fderiv.symm.trans hh) U

open RealReductiveGroup.CartanRootFrame.Gallery in
theorem cartanGalleryGraph {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanGalleryGraphStatement R := by
  intro h B f W r L E Y
  obtain ⟨hp, hq, hall⟩ := polynomialReciprocalGraph E W.n (W.steps r)
  refine ⟨_, _, hp, hq, ?_⟩
  intro T D hr x
  subst r
  obtain ⟨dp, dq, ⟨a, ha, hd, hz⟩, hv⟩ := hall x (residual_eq D)
  refine ⟨param_eq D, ⟨a, ha, hd.restrict_scalars ℝ, hz⟩, ?_⟩
  let S := W.steps D.branch
  let lift : E →ₗ[ℂ] E × Y := LinearMap.id.prod (fderiv ℂ a T).toLinearMap
  have hl (U : E) : fderiv ℂ S.residual x (lift U) = 0 :=
    section_tangent dp ha hd hz U
  let J := (fderiv ℂ S.param x).toLinearMap.comp lift
  refine ⟨J, ?_, ?_⟩
  · intro v h0
    rw [(dp.differentiableAt one_ne_zero).fderiv_restrictScalars ℝ] at h0
    rw [(dq.differentiableAt one_ne_zero).fderiv_restrictScalars ℝ]
    refine ⟨(hv v h0).1, ?_⟩
    have he : v - lift v.1 = 0 := by
      refine Prod.ext (sub_self _) ((hv _ ?_).1 (sub_self _))
      rw [map_sub, hl, sub_zero]
      exact h0
    change fderiv ℂ S.param x v = fderiv ℂ S.param x (lift v.1)
    exact congrArg _ (sub_eq_zero.mp he)
  · let U := fun j => T * LieAlgebra.ad ℂ L (B.b (W.order j).val)
    let V := fun k j => fderiv ℂ (S.op k) x (lift (U j))
    let M := Matrix.of fun i j => J (U j) i
    have he := cartanGalleryJacobian R h B f W T D V M
      (fun j => (hv _ (hl (U j))).2.1)
      (fun i j => ((hv _ (hl (U j))).2.2 i).1.trans (W.steps_read _ i _))
      (fun i j hij => ((hv _ (hl (U j))).2.2 i).2 hij)
    exact he.2.2

end Langlands.RealReductive
