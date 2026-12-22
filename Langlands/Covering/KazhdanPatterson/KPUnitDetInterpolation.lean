import Langlands.Covering.KazhdanPatterson.KPUnitDetCharacter
import Langlands.TraceFormula.ArchimedeanCharacterKernels
import Langlands.TraceFormula.L2Factorization.TraceInduction

/-! # Interpolation by determinant-norm-one tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical InnerProductSpace
open MeasureTheory Set

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace KPUnitDetRep

variable {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]

attribute [local irreducible] IsTraceClass operatorTrace

theorem character_eq_iff (P Q : KPUnitDetRep K n) :
    P.character hn m = Q.character hn m ↔ P.Equivalent Q := by
  constructor
  · intro h
    obtain ⟨_,hh⟩ := Q.separate hn m (fun _ : Unit => P) (fun _ => 1) 1 (by
      intro f
      simpa only [h, Fintype.sum_unique] using
        (hasSum_fintype (fun _ : Unit => 1 * P.character hn m f)))
    exact (hh one_ne_zero).choose_spec
  · rintro ⟨e,he⟩
    funext f
    have hh : P.test hn m f = (e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Q.test hn m f) ∘L e.toContinuousLinearEquiv.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro w
      change P.test hn m f w = e.symm (Q.test hn m f (e w))
      apply e.injective
      rw [LinearIsometryEquiv.apply_symm_apply, test_apply, test_apply]
      change e.toLinearIsometry _ = _
      rw [← e.toLinearIsometry.integral_comp_comm]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
        exact (map_smul e (f.val u) (P.act u w)).trans (congrArg (f.val u • ·) (he u w)))
    unfold character
    rw [hh]
    exact (L2Factorization.operatorTrace_conj e _ (Q.test_traceClass hn m f)).2

/-- Character as a linear functional on full kernels through their split averages. -/
def characterMap (P : KPUnitDetRep K n) : SmoothCompactKernel K n →ₗ[ℂ] ℂ := by
  let T := integratedLinearMap m (P.extend_irreducible hn).1 (P.isIntegrated_ofKernel hn m)
  have hT (k : SmoothCompactKernel K n) : IsTraceClass (T k) := P.test_traceClass hn m _
  refine { toFun := fun k => operatorTrace (T k), map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rw [map_add, operatorTrace_add _ _ (hT f) (hT g)]
  · intro c f
    rw [map_smul, operatorTrace_smul c _ (hT f)]
    rfl

theorem characterMap_apply (P : KPUnitDetRep K n) (k : SmoothCompactKernel K n) :
    P.characterMap hn m k = P.character hn m (KPUnitDetTest.ofKernel hn k) := rfl

/-- A finite family of distinct characters can be prescribed simultaneously. -/
theorem interpolate_injective {ι : Type*} [Fintype ι] (P : ι → KPUnitDetRep K n)
    (hi : Function.Injective fun i => (P i).character hn m) (v : ι → ℂ) :
    ∃ f : KPUnitDetTest K hn, ∀ i, (P i).character hn m f = v i := by
  classical
  let A := LinearMap.pi (fun i => (P i).characterMap hn m)
  let W := LinearMap.range A
  suffices h : v ∈ W by
    obtain ⟨k,hk⟩ := h
    exact ⟨KPUnitDetTest.ofKernel hn k, fun i => congrFun hk i⟩
  by_contra hv
  have hnz : W.mkQ v ≠ 0 := mt (Submodule.Quotient.mk_eq_zero W).mp hv
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hnz
  let L := φ.comp W.mkQ
  let c : ι → ℂ := fun i => L (Pi.single i 1)
  have expand (w : ι → ℂ) : ∑ i, c i * w i = L w := by
    have ew : (∑ i, w i • (Pi.single i (1 : ℂ) : ι → ℂ)) = w := by
      funext j
      rw [Finset.sum_apply, Fintype.sum_eq_single j]
      · simp
      · intro i hij
        simp [Ne.symm hij]
    calc
      _ = L (∑ i, w i • (Pi.single i (1 : ℂ) : ι → ℂ)) := by
        simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
      _ = _ := congrArg L ew
  have rel (f : KPUnitDetTest K hn) : ∑ i, c i * (P i).character hn m f = 0 := by
    rw [expand (fun i => (P i).character hn m f)]
    change φ (W.mkQ _) = 0
    rw [show W.mkQ (fun i => (P i).character hn m f) = 0 from
      (Submodule.Quotient.mk_eq_zero W).mpr ⟨f.lift, by
        funext i
        change (P i).character hn m (KPUnitDetTest.ofKernel hn f.lift) = _
        rw [KPUnitDetTest.ofKernel_lift]⟩, map_zero]
  have hc (i : ι) : c i = 0 := by
    have hs := ((P i).separate hn m P c 0 (by
      intro f
      rw [zero_mul, ← rel f]
      exact hasSum_fintype _)).1
    let j : {u // (P u).Equivalent (P i)} := ⟨i,(character_eq_iff hn m _ _).mp rfl⟩
    exact (hasSum_single (f := fun k : {u // (P u).Equivalent (P i)} => c k.val) j
      (fun k hk => (hk (Subtype.ext (hi ((character_eq_iff hn m _ _).mpr k.property)))).elim)).unique hs
  apply hφ
  change L v = 0
  rw [← expand]
  simp [hc]

/-- Repetitions and infinitely many indices are allowed if only finitely many
characters occur. The desired values must respect unitary equivalence. -/
theorem interpolate {ι : Type*} (P : ι → KPUnitDetRep K n)
    (hf : (Set.range fun i => (P i).character hn m).Finite)
    (v : ι → ℂ) (hv : ∀ i j, (P i).Equivalent (P j) → v i = v j) :
    ∃ f : KPUnitDetTest K hn, ∀ i, (P i).character hn m f = v i := by
  classical
  let R := Set.range (fun i => (P i).character hn m)
  let : Fintype R := hf.fintype
  choose u hu using fun x : R => x.property
  obtain ⟨f,hf⟩ := interpolate_injective hn m (fun x : R => P (u x)) (by
    intro x y h
    exact Subtype.ext ((hu x).symm.trans (h.trans (hu y)))) (fun x => v (u x))
  refine ⟨f, fun i => ?_⟩
  let x : R := ⟨_,i,rfl⟩
  exact (congrFun (hu x).symm f).trans ((hf x).trans
    (hv _ _ ((character_eq_iff hn m _ _).mp (hu x))))

end KPUnitDetRep
end Langlands.KazhdanPatterson
