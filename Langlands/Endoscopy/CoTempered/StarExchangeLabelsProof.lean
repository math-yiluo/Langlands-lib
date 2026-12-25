import Langlands.Endoscopy.CoTempered.StarExchangeLabels
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.BlockRealization

/-! # Recovering Weil classes and lengths from the swapped trace -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k

namespace StarExchange

private theorem scaled {G : Type u} [Group G] [TopologicalSpace G]
    (A B : ContinuousObjects.{u,0} G) {a b : IrreducibleBasis.{u,0} G}
    (ha : weilConstituents A = {a}) (hb : weilConstituents B = {b})
    {m n : ℕ} (hm : 0 < m)
    (ht : ∀ g, A.val.representation.character g * m = B.val.representation.character g * n) :
    a = b ∧ m = n := by
  have eq : m • coefficients A = n • coefficients B := by
    apply sub_eq_zero.mp
    apply weilExactTrace_separates
    intro g
    rw [map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
      weilExactTrace_coefficients, weilExactTrace_coefficients, sub_eq_zero,
      nsmul_eq_mul, nsmul_eq_mul, mul_comm, ht, mul_comm]
  have h := DFunLike.congr_fun eq a
  rw [Finsupp.smul_apply, Finsupp.smul_apply, ← weilConstituents_count, ← weilConstituents_count,
    ha, hb] at h
  have h' : a = b := by
    by_contra he
    simp [he, hm.ne'] at h
  subst b
  exact ⟨rfl, by simpa using h⟩

private theorem restrict {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    {m n : ℕ+} (X : WeilArthurBlock F E m n) (triv : ∀ d, X.φ.val (1,d) = 1)
    (w : weilSubgroup F E) :
    Matrix.trace (X.A.val ((w,1),1)).val = X.weil.val.representation.character w * n.val := by
  have he : X.φ.val (w,1) = wdWeil (artinNorm F E) X.φ w := by
    symm
    change X.φ.val (w,(artinNorm F E).diagonal w) = _
    rw [show (w,(artinNorm F E).diagonal w) = (w,(1 : SL₂)) * (1,(artinNorm F E).diagonal w) by simp,
      map_mul, triv, mul_one]
  have ht : X.weil.val.representation.character w = Matrix.trace (X.φ.val (w,1)).val := by
    rw [he]
    exact Matrix.trace_toLin'_eq _
  have hn : Matrix.trace (GlobalGL.arthurHom n 1).val = n.val := by simp
  rw [ht, ← hn, Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Matrix.trace, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => X.tensor (w,1) 1 j j l l

end StarExchange

set_option maxHeartbeats 2400000 in
theorem starExchangeLabels : StarExchangeLabelsStatement.{u,g,r,i,o,w,t,v,k} := by
  intro V _ _ K B x p W X T R L d σ hp hd hσ hc hi H
  obtain ⟨_,_,_,e,he,_,_⟩ := swapLabels (B := B) p.residual d.φ σ d.swapped hp hd hσ hi
  have matched (j : (B.P p.residual).I) (k : (B.P d.original).I)
      (h : (B.P d.original).block k = σ ((B.P p.residual).block j)) :
      L.label d.original k = (R.label j, B.C.arthurDim ((B.P p.residual).block j)) := by
    have hB := H.label k
    unfold matrixConstituents at hB
    split at hB
    next hcont =>
      let A : ContinuousObjects.{u,0} (weilSubgroup X.D.factors.F X.D.factors.E) :=
        ⟨matrixObject (H.base k),hcont⟩
      have hA : weilConstituents (R.block j).weil = {R.basis (R.label j)} := by
        rw [R.weil]
        exact weilConstituents_irreducible _ (R.block j).simple
      have hh := StarExchange.scaled A (R.block j).weil hB hA (H.pos k)
        (n := B.C.arthurDim ((B.P p.residual).block j)) (by
          intro w
          obtain ⟨y,rfl⟩ := T.field₀.move.surjective w
          have eq := H.trace_eq k y 1 1
          rw [h, hσ.trace, R.identifies, StarExchange.restrict _ (R.trivialDeligne j)] at eq
          have ht : A.val.representation.character (T.field₀.move y) =
              Matrix.trace ((H.base k) (T.field₀.move y)).val := Matrix.trace_toLin'_eq _
          rw [ht]
          simpa [H.pos k] using eq.symm)
      exact Prod.ext (R.basis.injective hh.1) hh.2
    next => simp at hB
  let idx := fun j => σ ((B.P p.residual).block j)
  let v := fun j => (R.label j, B.C.arthurDim ((B.P p.residual).block j))
  let name := Function.extend idx v (fun _ => (X.block,1))
  have value (j) : name (idx j) = v j := by
    unfold name Function.extend
    rw [dite_eq_left (show ∃ j', idx j' = idx j from ⟨j,rfl⟩)]
    exact (matched _ (e j) ((he j).trans (Classical.choose_spec
      (show ∃ j', idx j' = idx j from ⟨j,rfl⟩)).symm)).symm.trans (matched j _ (he j))
  refine ⟨⟨σ,hσ.trace,hσ.good,name,?_,value,hc⟩,rfl⟩
  intro k
  obtain ⟨j,rfl⟩ := e.surjective k
  exact (matched j _ (he j)).trans ((value j).symm.trans (congrArg name (he j).symm))

end Langlands.Endoscopy.CoTempered
