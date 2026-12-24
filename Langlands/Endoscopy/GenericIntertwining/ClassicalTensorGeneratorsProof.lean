import Langlands.Endoscopy.GenericIntertwining.ClassicalTensorGenerators

/-! # Spanning by maps from a single general linear factor -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence Weil.Local Parameter Parameter.LocalKind GLNormalization GLBlocks
open scoped Classical TensorProduct

/-- The maps varying one slot of a pure tensor supply the GL generators. -/
theorem classicalTensorGenerators : ClassicalTensorGeneratorsStatement := by
  intro p hp F c ι dec s k H M hH hM e V vA vM π W wA wM σ U uA uM δ ht D dG dT f φ hφ
    r w hw n τ y hc
  obtain ⟨q⟩ := ht
  let : TopologicalSpace (GeneralLinear (s k) F.Carrier) :=
    F.canonicalGeneralLinearTopology (s k)
  let : IsTopologicalGroup (GeneralLinear (s k) F.Carrier) :=
    F.canonicalGeneralLinearTopologicalGroup (s k)
  obtain ⟨φ', he, A, hA, ⟨j⟩⟩ := hφ
  let inc := e.comp ((MonoidHom.inl _ H).comp
    (MonoidHom.mulSingle (fun i => GeneralLinear (s i) F.Carrier) k))
  apply top_unique
  intro v hv
  clear hv
  obtain ⟨z, rfl⟩ := q.symm.toLinearEquiv.surjective v
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul t u =>
    induction t using PiTensorProduct.induction_on with
    | add _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hx hy
    | smul_tprod a b =>
      rw [← TensorProduct.smul_tmul', map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      let l := q.symm.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _).flip u ∘ₗ
        (PiTensorProduct.tprod ℂ).toLinearMap b k ∘ₗ j.toLinearEquiv.toLinearMap
      refine ⟨s k, inc, A, φ', r, w, l, j.symm (b k), rfl, hA, hw, ?_, ?_, ?_⟩
      · rw [he]; exact hc
      · intro h v
        have hslot : (fun i => σ i
            ((Pi.mulSingle k h : ∀ i, GeneralLinear (s i) F.Carrier) i)
            (Function.update b k (j v) i)) =
            Function.update b k (j (A.obj.representation h v)) := by
          funext i
          by_cases hi : i = k
          · subst i
            rw [Pi.mulSingle_eq_same, Function.update_self, Function.update_self]
            exact (j.toIntertwiningMap.isIntertwining _ _ h v).symm
          · rw [Pi.mulSingle_eq_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi,
              map_one]; rfl
        have hq := q.symm.toIntertwiningMap.isIntertwining _ _ (Pi.mulSingle k h, 1)
          (PiTensorProduct.tprod ℂ (Function.update b k (j v)) ⊗ₜ[ℂ] u)
        simp only [Induction.BinaryTensor.external_tmul, FiniteTensor.external_tprod, hslot,
          map_one, Module.End.one_apply] at hq
        exact hq.symm
      · change q.symm (PiTensorProduct.tprod ℂ (Function.update b k (j (j.symm (b k)))) ⊗ₜ[ℂ] u) = _
        rw [j.apply_symm_apply, Function.update_eq_self]; rfl

end Langlands.Endoscopy.GenericIntertwining
