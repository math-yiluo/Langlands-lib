import Langlands.Automorphic.BlockShapeLeviSliceDifferential
import Langlands.Covering.MetaplecticInducedFiniteRepresentatives

/-! # Differentiating separated archimedean Levi slices -/

noncomputable section

open Filter Topology Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic
open scoped TensorProduct

universe u w

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} (B : BlockShape r)

private def restrictLeviSlice : SmoothFunctions K r →ₗ[ℂ] (B.Levi (InfiniteAdeles K) → ℂ) where
  toFun f x := f.val (B.leviEmbedding (InfiniteAdeles K) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section SingleBlock

variable {J : Type w} [Fintype J] (i : Fin B.length)

private def weightedBlockSlices (c : J → B.Levi (InfiniteAdeles K) → ℂ) :
    (J → SmoothFunctions K (B.size i)) →ₗ[ℂ] (B.Levi (InfiniteAdeles K) → ℂ) where
  toFun f x := ∑ j, c j x * (f j).val (x i)
  map_add' f g := by
    funext x
    change (∑ j, c j x * ((f j).val (x i) + (g j).val (x i))) =
      (∑ j, c j x * (f j).val (x i)) + ∑ j, c j x * (g j).val (x i)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    change (∑ j, c j x * (a * (f j).val (x i))) = a * ∑ j, c j x * (f j).val (x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem restrictLeviSlice_realDifferential
    {c : J → B.Levi (InfiniteAdeles K) → ℂ}
    (hc : ∀ j (x : B.Levi (InfiniteAdeles K)) a, c j (x * Pi.mulSingle i a) = c j x)
    (X : RealLieAlgebra K (B.size i)) {f : SmoothFunctions K r}
    {g : J → SmoothFunctions K (B.size i)}
    (h : restrictLeviSlice B f =ᶠ[𝓝 1] weightedBlockSlices B i c g) :
    restrictLeviSlice B (smoothDifferential K r (blockShapeRealLieInclusion K B i X) f) =ᶠ[𝓝 1]
      weightedBlockSlices B i c (fun j => smoothDifferential K (B.size i) X (g j)) := by
  classical
  filter_upwards [h.eventually_nhds] with x hx
  let Y := blockShapeRealLieInclusion K B i X
  let a := infiniteOneParameter K (B.size i) X
  let k := B.leviEmbedding (InfiniteAdeles K)
  have ha : Continuous a := continuous_infiniteOneParameter K (B.size i) X
  have hcurve : Tendsto (fun t : ℝ => x * Pi.mulSingle i (a t)) (𝓝 0) (𝓝 x) := by
    have hcont : Continuous fun t : ℝ => x * Pi.mulSingle i (a t) :=
      ((continuous_mulSingle (A := fun j => InfiniteAdelicGL K (B.size j)) i).comp ha).const_mul x
    have ht := hcont.continuousAt (x := 0)
    simpa only [a, infiniteOneParameter_zero, Pi.mulSingle_one, mul_one] using ht.tendsto
  have heq : (fun t => f.val (k x * infiniteOneParameter K r Y t)) =ᶠ[𝓝 0]
      fun t => ∑ j, c j x * (g j).val (x i * a t) := by
    filter_upwards [hcurve.eventually hx] with t ht
    let b : B.Levi (InfiniteAdeles K) := Pi.mulSingle i (a t)
    have hb : (x * b) i = x i * a t := by
      simp only [b, Pi.mul_apply, Pi.mulSingle_eq_same]
    have hk : k (x * b) = k x * infiniteOneParameter K r Y t := by
      rw [map_mul, mul_right_inj]
      exact (infiniteOneParameter_blockShapeRealLieInclusion K B i X t).symm
    change f.val (k (x * b)) = ∑ j, c j (x * b) * (g j).val ((x * b) i) at ht
    rw [← hk, ← hb]
    simpa only [b, hc] using ht
  have hf := hasDerivAt_smooth_oneParameter K r f Y (k x) 0
  simp only [infiniteOneParameter_zero, mul_one] at hf
  have hg (j : J) : HasDerivAt (fun t => c j x * (g j).val (x i * a t))
      (c j x * (smoothDifferential K (B.size i) X (g j)).val (x i)) 0 := by
    have hj := hasDerivAt_smooth_oneParameter K (B.size i) (g j) X (x i) 0
    rw [infiniteOneParameter_zero, mul_one] at hj
    exact hj.const_mul (c j x)
  exact (hf.congr_of_eventuallyEq heq.symm).unique (HasDerivAt.fun_sum fun j _ => hg j)

private theorem restrictLeviSlice_enveloping
    {c : J → B.Levi (InfiniteAdeles K) → ℂ}
    (hc : ∀ j (x : B.Levi (InfiniteAdeles K)) a, c j (x * Pi.mulSingle i a) = c j x)
    (D : EnvelopingAlgebra K (B.size i)) {f : SmoothFunctions K r}
    {g : J → SmoothFunctions K (B.size i)}
    (h : restrictLeviSlice B f =ᶠ[𝓝 1] weightedBlockSlices B i c g) :
    restrictLeviSlice B (envelopingAction K r (blockShapeEnvelopingInclusion K B i D) f) =ᶠ[𝓝 1]
      weightedBlockSlices B i c (fun j => envelopingAction K (B.size i) D (g j)) := by
  let L := restrictLeviSlice (K := K) B
  let R := weightedBlockSlices (K := K) B i c
  let A := envelopingAction K r
  let C := envelopingAction K (B.size i)
  let I := blockShapeEnvelopingInclusion K B i
  let a := envelopingGenerator K r
  let b := envelopingGenerator K (B.size i)
  let d := blockShapeComplexLieInclusion K B i
  have hgen (X : ComplexLieAlgebra K (B.size i))
      (f : SmoothFunctions K r) (g : J → SmoothFunctions K (B.size i))
      (h : L f =ᶠ[𝓝 1] R g) :
      L (A (a (d X)) f) =ᶠ[𝓝 1] R (fun j => C (b X) (g j)) := by
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      have hX : z ⊗ₜ[ℝ] X = z • complexify K (B.size i) X := by
        simp only [complexify_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hX]
      have hg : (fun j => C (b (z • complexify K (B.size i) X)) (g j)) =
          z • (fun j => C (b (complexify K (B.size i) X)) (g j)) := by
        funext j
        simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply]
      rw [hg, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
      have hreal := restrictLeviSlice_realDifferential B i hc X h
      rw [show d (complexify K (B.size i) X) =
        complexify K r (blockShapeRealLieInclusion K B i X) from
        blockShapeComplexLieInclusion_complexify K B i X]
      simp only [A, C, a, b, envelopingAction_real_generator, map_smul]
      filter_upwards [hreal] with x hx
      exact congrArg (z * ·) hx
    | add X Y hX hY =>
      have hg : (fun j => C (b (X + Y)) (g j)) =
          (fun j => C (b X) (g j)) + fun j => C (b Y) (g j) := by
        funext j
        simp only [map_add, LinearMap.add_apply, Pi.add_apply]
      rw [hg, map_add]
      simpa only [map_add, LinearMap.add_apply] using hX.add hY
  change L (A (I D) f) =ᶠ[𝓝 1] R (fun j => C D (g j))
  induction D using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing f g with
  | algebraMap z =>
    have hg : (fun j => C (algebraMap ℂ _ z) (g j)) = z • g := by
      funext j
      simp only [AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply]
    rw [hg, map_smul, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    filter_upwards [h] with x hx
    exact congrArg (z * ·) hx
  | «ι» X =>
    have hI : I (b X) = a (d X) := Langlands.Algebra.LieEnvelopingEquiv.map_generator d X
    change L (A (I (b X)) f) =ᶠ[𝓝 1] R (fun j => C (b X) (g j))
    rw [hI]
    exact hgen X f g h
  | mul D E hD hE =>
    simp only [map_mul, Module.End.mul_apply]
    exact hD (hE h)
  | add D E hD hE =>
    have hg : (fun j => C (D + E) (g j)) =
        (fun j => C D (g j)) + fun j => C E (g j) := by
      funext j
      simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    rw [hg, map_add]
    simpa only [map_add, LinearMap.add_apply] using (hD h).add (hE h)

end SingleBlock

/-- The product of block enveloping operators in the order of the block shape. -/
def orderedBlockEnveloping (D : ∀ i, EnvelopingAlgebra K (B.size i)) :
    EnvelopingAlgebra K r :=
  (List.ofFn fun i => blockShapeEnvelopingInclusion K B i (D i)).prod

section SeparatedSlices

variable {J : Type w} [Fintype J]

private theorem restrictLeviSlice_envelopingSingle (i : Fin B.length)
    (D : EnvelopingAlgebra K (B.size i)) (a : J → ℂ) {f : SmoothFunctions K r}
    (g : J → ∀ l, SmoothFunctions K (B.size l))
    (h : restrictLeviSlice B f =ᶠ[𝓝 1]
      fun x => ∑ j, a j * ∏ l, (g j l).val (x l)) :
    restrictLeviSlice B (envelopingAction K r (blockShapeEnvelopingInclusion K B i D) f) =ᶠ[𝓝 1]
      fun x => ∑ j, a j * ∏ l,
        (Function.update (g j) i (envelopingAction K (B.size i) D (g j i)) l).val (x l) := by
  classical
  let c (j : J) (x : B.Levi (InfiniteAdeles K)) := a j * ∏ l ∈ Finset.univ.erase i, (g j l).val (x l)
  have hc (j : J) (x : B.Levi (InfiniteAdeles K)) (y : InfiniteAdelicGL K (B.size i)) :
      c j (x * Pi.mulSingle i y) = c j x := by
    apply congrArg (a j * ·)
    refine Finset.prod_congr rfl fun l hl => ?_
    have hli := (Finset.mem_erase.mp hl).1
    change (g j l).val (x l * (Pi.mulSingle (M := fun k => InfiniteAdelicGL K (B.size k)) i y) l)
      = (g j l).val (x l)
    rw [Pi.mulSingle_eq_of_ne hli, mul_one]
  have hweighted (q : J → SmoothFunctions K (B.size i)) :
      weightedBlockSlices B i c q = fun x => ∑ j, a j * ∏ l, (Function.update (g j) i (q j) l).val (x l) := by
    funext x
    refine Finset.sum_congr rfl fun j _ => ?_
    change (a j * ∏ l ∈ Finset.univ.erase i, (g j l).val (x l)) * (q j).val (x i) = _
    let b (l : Fin B.length) := (Function.update (g j) i (q j) l).val (x l)
    have hb : b i = (q j).val (x i) := by simp [b]
    have hprod : (∏ l ∈ Finset.univ.erase i, (g j l).val (x l)) =
        ∏ l ∈ Finset.univ.erase i, b l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      simp [b, (Finset.mem_erase.mp hl).1]
    rw [mul_assoc, hprod, ← hb, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hg : restrictLeviSlice B f =ᶠ[𝓝 1] weightedBlockSlices B i c (fun j => g j i) := by
    rw [hweighted]
    simpa only [Function.update_eq_self] using h
  rw [← hweighted]
  exact restrictLeviSlice_enveloping B i hc D hg

/-- Differentiating a separated slice germ by an ordered product of block operators acts
on each block factor of each summand. -/
theorem orderedBlockEnveloping_action_at_one
    (D : ∀ i, EnvelopingAlgebra K (B.size i)) (a : J → ℂ) {f : SmoothFunctions K r}
    (g : J → ∀ l, SmoothFunctions K (B.size l))
    (h : (fun x => f.val (B.leviEmbedding (InfiniteAdeles K) x)) =ᶠ[𝓝 1]
      fun x => ∑ j, a j * ∏ l, (g j l).val (x l)) :
    (envelopingAction K r (orderedBlockEnveloping B D) f).val 1 =
      ∑ j, a j * ∏ l, (envelopingAction K (B.size l) (D l) (g j l)).val 1 := by
  change restrictLeviSlice B f =ᶠ[𝓝 1] _ at h
  have hlist (s : List (Fin B.length)) (hs : s.Nodup) :
      restrictLeviSlice B
        (envelopingAction K r (s.map fun i => blockShapeEnvelopingInclusion K B i (D i)).prod f)
        =ᶠ[𝓝 1] fun x => ∑ j, a j * ∏ l,
          (if l ∈ s then envelopingAction K (B.size l) (D l) (g j l) else g j l).val (x l) := by
    induction s with
    | nil =>
      simpa only [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, List.not_mem_nil,
        ↓reduceIte] using h
    | cons i s ih =>
      obtain ⟨his, hs⟩ := List.nodup_cons.mp hs
      let q (j : J) (l : Fin B.length) :=
        if l ∈ s then envelopingAction K (B.size l) (D l) (g j l) else g j l
      have hstep := restrictLeviSlice_envelopingSingle B i (D i) a q (ih hs)
      have hq (j : J) :
          Function.update (q j) i (envelopingAction K (B.size i) (D i) (q j i)) =
            fun l => if l ∈ i :: s then envelopingAction K (B.size l) (D l) (g j l) else g j l := by
        funext l
        by_cases hli : l = i
        · subst l
          simp [q, his]
        · simp [q, hli]
      simpa only [hq, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply] using hstep
  have hs : (List.ofFn (id : Fin B.length → Fin B.length)).Nodup :=
    List.nodup_ofFn_ofInjective Function.injective_id
  have hm (l : Fin B.length) : l ∈ List.ofFn (id : Fin B.length → Fin B.length) :=
    List.mem_ofFn.mpr ⟨l, rfl⟩
  have hfinal := (hlist _ hs).eq_of_nhds
  simpa only [hm, ite_true, List.map_ofFn, Function.comp_id, orderedBlockEnveloping,
    restrictLeviSlice, LinearMap.coe_mk, AddHom.coe_mk, map_one, Pi.one_apply] using hfinal

end SeparatedSlices

end Langlands.Covering.GenuineAutomorphic
