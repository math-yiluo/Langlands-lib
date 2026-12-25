import Langlands.Endoscopy.GenericIntertwining.ClassicalExternalGenerators

/-! # Spanning by the individual slots of a pure external tensor product -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence Weil.Local Parameter Parameter.LocalKind GLNormalization GLBlocks
open scoped Classical

theorem classicalExternalGenerators : ClassicalExternalGeneratorsStatement := by
  intro p hp F c ι dec s k M hM e V vA vM π W wA wM σ ht D dG dT f φ hφ r w hw n τ y hc
  obtain ⟨q⟩ := ht
  let : TopologicalSpace (GeneralLinear (s k) F.Carrier) :=
    F.canonicalGeneralLinearTopology (s k)
  let : IsTopologicalGroup (GeneralLinear (s k) F.Carrier) :=
    F.canonicalGeneralLinearTopologicalGroup (s k)
  obtain ⟨φ', he, A, hA, ⟨j⟩⟩ := hφ
  let inc := e.comp (MonoidHom.mulSingle (fun i => GeneralLinear (s i) F.Carrier) k)
  apply top_unique
  intro v hv
  clear hv
  obtain ⟨z,rfl⟩ := q.symm.toLinearEquiv.surjective v
  induction z using PiTensorProduct.induction_on with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul_tprod a b =>
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    let l := q.symm.toLinearEquiv.toLinearMap ∘ₗ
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
      have hq := q.symm.toIntertwiningMap.isIntertwining _ _ (Pi.mulSingle k h)
        (PiTensorProduct.tprod ℂ (Function.update b k (j v)))
      simp only [FiniteTensor.external_tprod,hslot] at hq
      exact hq.symm
    · change q.symm (PiTensorProduct.tprod ℂ (Function.update b k (j (j.symm (b k))))) = _
      rw [j.apply_symm_apply,Function.update_eq_self]; rfl

end Langlands.Endoscopy.GenericIntertwining
