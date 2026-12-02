import Langlands.Shimura.Unitary.PointsSplit

/-! # Local images of open subgroups of finite adelic similitudes -/

noncomputable section

universe u

set_option autoImplicit false

open Filter Topology Langlands.Global
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

local notation "V" => FinitePlace ℚ
local notation "S" => FiniteAdeles ℚ
local instance : DecidableEq V := Classical.decEq _

private def placeIdempotent (v : V) : S :=
  RestrictedProduct.structureMap (FiniteCompletion ℚ)
    (fun w : V => w.adicCompletionIntegers ℚ) cofinite (Pi.single v 1)

private theorem placeIdempotent_apply (v w : V) :
    placeIdempotent v w = if w = v then 1 else 0 := by
  change ((Pi.single v 1 : ∀ j : V, j.adicCompletionIntegers ℚ) w).val =
    if w = v then 1 else 0
  by_cases h : w = v
  · subst w
    simp
  · simp [h]

private theorem tendsto_placeIdempotent : Tendsto placeIdempotent cofinite (𝓝 (0 : S)) := by
  have h : Tendsto (fun v : V => Pi.single v (1 : v.adicCompletionIntegers ℚ)) cofinite
      (𝓝 (0 : ∀ w : V, w.adicCompletionIntegers ℚ)) := by
    apply tendsto_pi_nhds.mpr
    intro w
    apply (tendsto_congr' (f₂ := fun _ : V => (0 : w.adicCompletionIntegers ℚ)) ?_).mpr
      tendsto_const_nhds
    have hw : ∀ᶠ v : V in cofinite, v ≠ w := by simp
    filter_upwards [hw] with v hv
    exact Pi.single_eq_of_ne hv.symm _
  have hc : Continuous (RestrictedProduct.structureMap (FiniteCompletion ℚ)
      (fun w : V => w.adicCompletionIntegers ℚ) cofinite) :=
    RestrictedProduct.isEmbedding_structureMap.continuous
  exact (hc.tendsto _).comp h

/-- Use the first adele at `v` and the second adele at every other place. -/
private def selectPlace (v : V) : S × S →ₐ[ℚ] S where
  toFun x := ⟨fun w => if w = v then x.1 w else x.2 w,
    (IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x.1 |>.and
      (IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x.2)).mono
      fun w hw => by
        change (if w = v then x.1 w else x.2 w) ∈ w.adicCompletionIntegers ℚ
        by_cases h : w = v
        · rw [ite_eq_left h]
          exact hw.1
        · rw [ite_eq_right h]
          exact hw.2⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro w
    change (if w = v then 1 else 1) = (1 : FiniteCompletion ℚ w)
    split <;> rfl
  map_zero' := by
    apply RestrictedProduct.ext
    intro w
    change (if w = v then 0 else 0) = (0 : FiniteCompletion ℚ w)
    split <;> rfl
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro w
    change (if w = v then x.1 w * y.1 w else x.2 w * y.2 w) =
      (if w = v then x.1 w else x.2 w) * (if w = v then y.1 w else y.2 w)
    split <;> rfl
  map_add' x y := by
    apply RestrictedProduct.ext
    intro w
    change (if w = v then x.1 w + y.1 w else x.2 w + y.2 w) =
      (if w = v then x.1 w else x.2 w) + (if w = v then y.1 w else y.2 w)
    split <;> rfl
  commutes' r := by
    apply RestrictedProduct.ext
    intro w
    change (if w = v then (algebraMap ℚ S r) w else (algebraMap ℚ S r) w) =
      (algebraMap ℚ S r) w
    split <;> rfl

private theorem finiteEvaluation_comp_selectPlace (v : V) :
    (finiteEvaluation v).comp (selectPlace v) =
      (finiteEvaluation v).comp (AlgHom.fst ℚ S S) := by
  apply AlgHom.ext
  intro x
  change (if v = v then x.1 v else x.2 v) = x.1 v
  simp

private theorem tendsto_selectPlace (x : S × S) :
    Tendsto (fun v => selectPlace v x) cofinite (𝓝 x.2) := by
  have h (v : V) : selectPlace v x = placeIdempotent v * (x.1 - x.2) + x.2 := by
    apply RestrictedProduct.ext
    intro w
    change (if w = v then x.1 w else x.2 w) =
      placeIdempotent v w * (x.1 w - x.2 w) + x.2 w
    by_cases hw : w = v <;> simp [placeIdempotent_apply, hw]
  simp_rw [h]
  simpa using (tendsto_placeIdempotent.mul_const (x.1 - x.2)).add_const x.2

variable {A : Type u} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local instance : TopologicalSpace (S ⊗[ℚ] A) := moduleTopology S (S ⊗[ℚ] A)

private theorem tendsto_changeCoefficients_selectPlace (x : (S × S) ⊗[ℚ] A) :
    Tendsto (fun v => changeCoefficients (selectPlace v) x) cofinite
      (𝓝 (changeCoefficients (AlgHom.snd ℚ S S) x)) := by
  have : ContinuousAdd (S ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd S _
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [changeCoefficients_tmul]
    have hc : Continuous fun t : S => t ⊗ₜ[ℚ] a := by
      let f : S →ₗ[S] (S ⊗[ℚ] A) :=
        LinearMap.id.smulRight ((1 : S) ⊗ₜ[ℚ] a)
      convert IsModuleTopology.continuous_of_linearMap f using 1
      funext t
      simp [f, TensorProduct.smul_tmul']
    exact (hc.tendsto _).comp (tendsto_selectPlace s)
  | add x y hx hy => simpa only [map_add] using hx.add hy

private theorem tendsto_pointsMap_selectPlace (x : σ.Points (S × S)) :
    Tendsto (fun v => σ.pointsMap (selectPlace v) x) cofinite
      (𝓝 (σ.pointsMap (AlgHom.snd ℚ S S) x)) := by
  apply Topology.IsInducing.tendsto_nhds_iff Topology.IsInducing.subtypeVal |>.mpr
  refine Filter.Tendsto.prodMk_nhds ?_ ?_
  · apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    exact (tendsto_changeCoefficients_selectPlace (x.1.1 : (S × S) ⊗[ℚ] A)).prodMk_nhds
      ((MulOpposite.continuous_op.tendsto _).comp
        (tendsto_changeCoefficients_selectPlace ((x.1.1⁻¹ : ((S × S) ⊗[ℚ] A)ˣ) :
          (S × S) ⊗[ℚ] A)))
  · apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    exact (tendsto_selectPlace (x.1.2 : S × S)).prodMk_nhds
      ((MulOpposite.continuous_op.tendsto _).comp
        (tendsto_selectPlace ((x.1.2⁻¹ : (S × S)ˣ) : S × S)))

/-- Every finite adelic similitude has local component in the image of an open subgroup
at all but finitely many places. -/
def FiniteAdelicLocalImageStatement [Module.Finite ℚ A] : Prop :=
  ∀ (K : OpenSubgroup σ.FiniteAdelicPoints) (g : σ.FiniteAdelicPoints),
    ∀ᶠ v in cofinite, σ.finiteLocalMap v g ∈ K.toSubgroup.map (σ.finiteLocalMap v).toMonoidHom

/-- The cofinite local image assertion follows by inserting a single local component. -/
theorem eventually_finiteLocalMap_mem_map [Module.Finite ℚ A] :
    FiniteAdelicLocalImageStatement σ := by
  intro K g
  let a : (σ.baseChange S).similitudes := g
  let b : (σ.baseChange S).similitudes := 1
  let x := σ.prodPoint a b
  have hs : σ.pointsMap (AlgHom.snd ℚ S S) x = 1 := σ.pointsMap_snd_prodPoint a b
  have ht := σ.tendsto_pointsMap_selectPlace x
  rw [hs] at ht
  filter_upwards [ht (K.isOpen.mem_nhds K.one_mem)] with v hv
  refine ⟨σ.pointsMap (selectPlace v) x, hv, ?_⟩
  change σ.pointsMap (finiteEvaluation v) (σ.pointsMap (selectPlace v) x) =
    σ.pointsMap (finiteEvaluation v) g
  have hf : σ.pointsMap (AlgHom.fst ℚ S S) x = g := σ.pointsMap_fst_prodPoint a b
  rw [pointsMap_apply_apply, finiteEvaluation_comp_selectPlace, ← pointsMap_apply_apply,
    hf]

end Langlands.Shimura.AlgebraInvolution
