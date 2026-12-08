import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedPartialInduction

/-! # Tensor decomposition of a coarse slice of a refined vector -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

private theorem productSpan_partial_finiteDimensional {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Type} {V : ∀ i, Submodule ℂ (X i → ℂ)} {φ : (∀ i, X i) → ℂ}
    (hφ : φ ∈ productSpan V) (i : ι) :
    ∃ A : Submodule ℂ (X i → ℂ), FiniteDimensional ℂ A ∧
      ∀ m : ∀ j, X j, (fun x => φ (Function.update m i x)) ∈ A := by
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨w, _, rfl⟩ := hψ
    let U (j : ι) := Submodule.span ℂ {w j}
    have hw : (fun (m : ∀ j, X j) => ∏ j, w j (m j)) ∈ productSpan U :=
      Submodule.subset_span ⟨w, fun j => Submodule.mem_span_singleton_self _, rfl⟩
    exact ⟨U i, inferInstance, fun m => partial_mem_of_mem_productSpan U _ hw i m⟩
  | zero =>
    exact ⟨⊥, inferInstance, fun _ => Submodule.zero_mem _⟩
  | add ψ ψ' _ _ hψ hψ' =>
    obtain ⟨A, hA, ha⟩ := hψ
    obtain ⟨A', hA', ha'⟩ := hψ'
    exact ⟨A ⊔ A', inferInstance, fun m => Submodule.add_mem_sup (ha m) (ha' m)⟩
  | smul c ψ _ hψ =>
    obtain ⟨A, hA, ha⟩ := hψ
    exact ⟨A, hA, fun m => Submodule.smul_mem _ c (ha m)⟩

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} (C : BlockRefinement B)
  (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ)
  (κ : ∀ i, CompactFactor F (B.size i))

private def innerLeviPart (m : B.Levi F) : ∀ i, (C i).Levi F :=
  fun i => (κ i).leviPart (C i) (m i)

private def innerCompactPart (m : B.Levi F) : B.Levi F :=
  fun i => (κ i).part (m i)

private theorem innerCompactPart_mem (m : B.Levi F) :
    innerCompactPart κ m ∈ leviCompact F B := by
  intro i _
  exact (κ i).part_mem (m i)

private theorem slice_outer_eq_slice_refined (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ∀ u ∈ (B.flatten C).unipotentSubgroup F, ∀ g, f (u * g) = f g) (m : B.Levi F) :
    slice B s f 1 m =
      (∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ)) (innerLeviPart C κ m i)) *
        slice (B.flatten C) (refinedParameter B C v s) f
          (B.leviEmbedding F (innerCompactPart κ m))
          ((flattenedLeviProductEquiv F B C).symm (innerLeviPart C κ m)) := by
  let a := innerLeviPart C κ m
  let k := innerCompactPart κ m
  let a' : B.Levi F := fun i => (C i).leviEmbedding F (a i)
  choose u hu he using fun i => eq_unipotent_mul_leviEmbedding ((κ i).parabolicPart (C i) (m i))
  have hm : m = u * (a' * k) := by
    funext j
    change m j = u j * ((C j).leviEmbedding F
      ((C j).leviProjection F ((κ j).parabolicPart (C j) (m j))) * (κ j).part (m j))
    rw [← mul_assoc, ← he j, (κ j).parabolicPart_mul_part]
  have hc : inducingCharacter B s m = inducingCharacter B s a' := by
    conv_lhs => rw [hm]
    rw [inducingCharacter_mul, inducingCharacter_mul,
      inducingCharacter_eq_one_of_mem_blockUnipotent C s hu,
      inducingCharacter_eq_one s (innerCompactPart_mem κ m), one_mul, mul_one]
  have hval : f (B.leviEmbedding F m) = f (B.leviEmbedding F a' * B.leviEmbedding F k) := by
    conv_lhs => rw [hm]
    rw [map_mul, map_mul, hf _ (leviEmbedding_mem_flatten_unipotent C hu)]
  let E := flattenedLeviProductEquiv F B C
  change slice B s f 1 m =
    (∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ)) (a i)) *
      slice (B.flatten C) (refinedParameter B C v s) f (B.leviEmbedding F k) (E.symm a)
  rw [slice_flatten, E.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀, one_mul]
  · simp only [slice, mul_one, hc, hval, a']
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => inducingCharacter_ne_zero _ _

private theorem innerLeviPart_update (m : B.Levi F) (i : Fin B.length)
    (x : Langlands.GeneralLinear (B.size i) F) :
    innerLeviPart C κ (Function.update m i x) =
      Function.update (innerLeviPart C κ m) i ((κ i).leviPart (C i) x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [innerLeviPart, Function.update_self]
  · simp only [innerLeviPart, Function.update_of_ne hj]

private theorem innerCompactPart_update (m : B.Levi F) (i : Fin B.length)
    (x : Langlands.GeneralLinear (B.size i) F) :
    innerCompactPart κ (Function.update m i x) =
      blockSingle i ((κ i).part x) * Function.update (innerCompactPart κ m) i 1 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [innerCompactPart, Function.update_self, Pi.mul_apply, blockSingle_same, mul_one]
  · simp only [innerCompactPart, Function.update_of_ne hj, Pi.mul_apply, blockSingle_ne hj, one_mul]

private theorem innerCompactPart_update_mem (m : B.Levi F) (i : Fin B.length) :
    Function.update (innerCompactPart κ m) i 1 ∈ leviCompact F B := by
  intro j _
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact (unitaryCompact F (B.size i)).one_mem
  · rw [Function.update_of_ne hj]
    exact (κ j).part_mem (m j)

set_option maxHeartbeats 3000000 in
include κ in
private theorem slice_outer_partial_finiteDimensional (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite (flattenedBlocks (S := C) δ) (refinedParameter B C v s))
    (i : Fin B.length) :
    ∃ V : Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ), FiniteDimensional ℂ V ∧
      ∀ m : B.Levi F, (fun x => slice B s f 1 (Function.update m i x)) ∈ V := by
  let D := B.flatten C
  let t := refinedParameter B C v s
  let E := flattenedLeviProductEquiv F B C
  let ρ := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N => ρ k.val f)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  let b := Module.finBasis ℂ W
  let I := Fin (Module.finrank ℂ W)
  have horbit (k : unitaryCompact F N) : ρ k.val f ∈ W :=
    Submodule.subset_span ⟨k, rfl⟩
  have hW : W ≤ inducedSpace (flattenedBlocks (S := C) δ) t := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact rightTranslation_mem_inducedSpace hf.1 _
  have hstable (k : unitaryCompact F N) : W ≤ W.comap (ρ k.val) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    change ρ k.val (ρ l.val f) ∈ W
    rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
    exact horbit (k * l)
  let T (k : unitaryCompact F N) : W →ₗ[ℂ] W :=
    ((ρ k.val).comp W.subtype).codRestrict W fun w => hstable k w.2
  let ψ (w : W) (a : ∀ j, (C j).Levi F) := slice D t w.val 1 (E.symm a)
  have hψ (r : I) : ψ (b r) ∈ productSpan (fun j => leviProduct (δ j)) :=
    regroup_mem_productSpan C δ (((hW (b r).2).2 []).2 1)
  choose A hA hpart using fun r : I => productSpan_partial_finiteDimensional (hψ r) i
  let U := ⨆ r : I, A r
  have : FiniteDimensional ℂ U := inferInstance
  let L (a : ∀ j, (C j).Levi F) (x : (C i).Levi F) : W →ₗ[ℂ] ℂ :=
    (LinearMap.proj (E.symm (Function.update a i x))).comp ((sliceLinear t 1).comp W.subtype)
  have expand (P : W →ₗ[ℂ] ℂ) (w : W) :
      P w = ∑ r : I, b.repr w r * P (b r) := by
    calc
      P w = P (∑ r : I, b.repr w r • b r) := congrArg P (b.sum_repr w).symm
      _ = _ := by simp
  let Q (x : Langlands.GeneralLinear (B.size i) F) : unitaryCompact F N :=
    ⟨B.leviEmbedding F (blockSingle i ((κ i).part x)),
      leviEmbedding_mem_unitaryCompact_of_mem (blockSingle_mem_leviCompact ((κ i).part_mem x))⟩
  let aᵢ (x : Langlands.GeneralLinear (B.size i) F) := (κ i).leviPart (C i) x
  let χ (x : Langlands.GeneralLinear (B.size i) F) := inducingCharacter (C i)
    (fun j => (v i j : ℂ)) (aᵢ x)
  let M : (I → I → U) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) := {
    toFun q x := χ x * ∑ r : I, ∑ p : I, b.repr (T (Q x) (b r)) p * (q r p).val (aᵢ x)
    map_add' q q' := by
      funext x
      simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
    map_smul' c q := by
      funext x
      simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply,
        ← Finset.mul_sum, mul_left_comm] }
  refine ⟨LinearMap.range M, inferInstance, fun m => ?_⟩
  let a := innerLeviPart C κ m
  let k₀ : unitaryCompact F N :=
    ⟨B.leviEmbedding F (Function.update (innerCompactPart κ m) i 1),
      leviEmbedding_mem_unitaryCompact_of_mem (innerCompactPart_update_mem κ m i)⟩
  let w₀ : W := ⟨ρ k₀.val f, horbit k₀⟩
  let q (r p : I) : U :=
    ⟨b.repr w₀ r • (fun y => ψ (b p) (Function.update a i y)),
      Submodule.smul_mem _ _ (le_iSup A p (hpart p a))⟩
  let d := ∏ j ∈ Finset.univ.erase i, inducingCharacter (C j) (fun l => (v j l : ℂ)) (a j)
  refine ⟨d • q, ?_⟩
  rw [map_smul]
  funext x
  have hk : ρ (B.leviEmbedding F (innerCompactPart κ (Function.update m i x))) f =
      (T (Q x) w₀).val := by
    change ρ _ f = ρ (Q x).val (ρ k₀.val f)
    rw [← Module.End.mul_apply, ← map_mul, innerCompactPart_update, map_mul]
  have hc : (∏ j, inducingCharacter (C j) (fun l => (v j l : ℂ))
      (Function.update a i (aᵢ x) j)) = χ x * d := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hu : ∀ u ∈ D.unipotentSubgroup F, ∀ g, f (u * g) = f g := (hf.1.2 []).1
  rw [slice_outer_eq_slice_refined C v κ s hu, slice_eq_slice_rightTranslation,
    innerLeviPart_update, hc]
  change (d • M q) x = χ x * d * slice D t
    (ρ (B.leviEmbedding F (innerCompactPart κ (Function.update m i x))) f) 1
    (E.symm (Function.update a i (aᵢ x)))
  rw [hk]
  change d * (χ x * ∑ r : I, ∑ p : I,
    b.repr (T (Q x) (b r)) p * (b.repr w₀ r * L a (aᵢ x) (b p))) =
      χ x * d * L a (aᵢ x) (T (Q x) w₀)
  rw [show L a (aᵢ x) (T (Q x) w₀) =
      ∑ r : I, b.repr w₀ r * L a (aᵢ x) (T (Q x) (b r)) from
    expand ((L a (aᵢ x)).comp (T (Q x))) w₀]
  rw [← mul_assoc, mul_comm d (χ x)]
  apply congrArg (fun z : ℂ => χ x * d * z)
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [expand (L a (aᵢ x)) (T (Q x) (b r)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

include κ in
/-- The coarse slice of a compact-finite refined vector at the identity
belongs to the product of the compact-finite inner inductions. -/
theorem slice_outer_mem_leviSpan (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite (flattenedBlocks (S := C) δ) (refinedParameter B C v s)) :
    slice B s f 1 ∈ leviSpan (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))) := by
  choose V hV hpart using fun i => slice_outer_partial_finiteDimensional C δ v κ s hf i
  let U (i : Fin B.length) := V i ⊓ inducedKFinite (δ i) (fun j => (v i j : ℂ))
  have hUfin (i : Fin B.length) : FiniteDimensional ℂ (U i) :=
    Submodule.finiteDimensional_of_le (inf_le_left : U i ≤ V i)
  refine leviSpan_mono (fun _ => inf_le_right) (mem_leviSpan_of_partial (A := U) fun m i => ?_)
  exact ⟨hpart i m, refinedSlicePartial_mem_inducedKFinite C δ v s m i hf⟩

end Langlands.NormalizedIntertwining.Archimedean
