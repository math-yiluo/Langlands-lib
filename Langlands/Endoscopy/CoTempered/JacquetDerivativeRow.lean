import Langlands.Endoscopy.CoTempered.JacquetPreimage
import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.Classification.SwapLabels
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.BlockRealization

/-! # Reading the assigned derivative row from two label families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetPreimage
open Langlands.Endoscopy.Classification PacketTable.AubertFamily Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open Langlands.Weil.Local StarFieldModels
open scoped Classical
universe u g r i o w t v k s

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

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {q : B.Presentation y}
    {W : Type w} {L : TableLabels B W} {τ : TableOcc B} {n : ℕ}
    {F : StarFactors.{u}} {base : V ≃ₜ* localWeilGroup F.F}
    {M : StarFieldModels (F.place base) B}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B n} {A : U.Bases}

private theorem atIdentity (d : M.TrivialDeligne x) (j : (B.P x).I) (z : x.G.Weil) :
    Matrix.trace ((B.block x.G x.field_eq ((B.P x).block j)).val ((z,1),1)).val =
      (weilBlock d (good_mem x j)).weil.val.representation.character (M.models.weil x.G x.field_eq z) *
      B.C.arthurDim ((B.P x).block j) := by
  let b := (B.P x).block j
  let v := M.models.weil x.G x.field_eq z
  let n : ℕ+ := ⟨_,B.C.arthurPos b⟩
  have he : Matrix.trace ((B.block x.G x.field_eq b).val ((z,1),1)).val =
      Matrix.trace ((M.rep b).val ((v,1),1)).val := by
    simpa only [v,MulEquiv.symm_apply_apply] using M.models.trace x.G x.field_eq b v 1 1
  have ht : (weilBlock d (good_mem x j)).weil.val.representation.character v =
      Matrix.trace ((M.first b).val (v,1)).val := by
    rw [first_eq d (good_mem x j) v 1]
    exact Matrix.trace_toLin'_eq _
  have hn : Matrix.trace (GlobalGL.arthurHom n 1).val = (n.val : ℂ) := by simp
  rw [he, ht]
  change _ = _ * (n.val : ℂ)
  refine Eq.trans ((finProdFinEquiv (m := B.C.lDim b) (n := B.C.arthurDim b)).sum_comp
    (fun i => ((M.rep b).val ((v,1),1)).val i i)).symm ?_
  rw [← hn, Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => M.tensor b (v,1) 1 i i k k

variable (names : WeilLabels A M) (full : Function.Surjective names.names)
    (b : W ↪ (F.place base).Label)

/-- Express the Weil labels of the original equation in the infinitesimal
classes of the assigned family. The same map works at every rank. -/
def fieldBasis : W ↪ U.R.Class :=
  b.trans (Equiv.ofBijective names.names ⟨names.names.injective,full⟩).symm.toEmbedding

set_option maxHeartbeats 800000 in
/-- On the two sides of the exchange the trace at the identity of both
special linear factors recovers the Weil name and the length simultaneously. -/
theorem Coordinates.ofField (labels : SwapLabelsStatement.{t,v,k,i,g,r,o})
    (h : x.G.degree ≤ n) (co : x.G.CoTempered x.ψ)
    (σ : Equiv.Perm B.C.Block) (ex : ExchangesAt B x σ)
    (comp : SwapComponent σ (U.source x h co).swap) (pres : ∀ z, B.Presents z)
    (lin : LinearIndependent ℂ (fun d : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq d).val z).val))
    (e : StarCoordinates F x.G base)
    (H : TemperedBlockLabels L b (U.source x h co).swap.original e) :
    Nonempty (Coordinates (U.source x h co) L (fieldBasis names full b)) := by
  apply Coordinates.ofLabels labels _ _ _ σ ex comp pres lin (A x h co)
  intro j k hk
  have hB := H.label k
  unfold matrixConstituents at hB
  split at hB
  next hc =>
    let D : ContinuousObjects.{u,0} (weilSubgroup F.F F.E) := ⟨matrixObject (H.base k),hc⟩
    let J := weilBlock (names.trivial x h co) (good_mem x j)
    have hJ : weilConstituents J.weil = {names.names ((A x h co).base j)} := by
      rw [names.label]
      exact weilConstituents_irreducible _ J.simple
    have eq := scaled D J.weil hB hJ (H.pos k) (n := B.C.arthurDim ((B.P x).block j)) (by
      intro v
      obtain ⟨z,rfl⟩ := e.move.surjective v
      have he : M.models.weil x.G x.field_eq z = e.move z := by
        apply Subtype.ext
        exact (M.agrees x z).trans (e.agrees z).symm
      have ht := H.trace_eq k z 1 1
      rw [hk,ex.trace,atIdentity (names.trivial x h co) j z,he] at ht
      have hv : D.val.representation.character (e.move z) =
          Matrix.trace ((H.base k) (e.move z)).val := Matrix.trace_toLin'_eq _
      rw [hv]
      simp only [map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin,
        PNat.toPNat'_coe (H.pos k)] at ht
      exact ht.symm)
    refine ⟨?_,eq.2⟩
    let f := Equiv.ofBijective names.names ⟨names.names.injective,full⟩
    exact (congrArg f.symm eq.1).trans (f.symm_apply_apply _)
  next => simp at hB

/-- Recover the target coordinates from the field labels on the actual
occurrence. The row is the assigned row of the smaller residual key. -/
def fieldCoordinates (P : JacquetPreimage q τ) (h : τ.key.G.degree ≤ n)
    (labels : SwapLabelsStatement.{t,v,k,i,g,r,o})
    (σ : Equiv.Perm B.C.Block) (ex : ExchangesAt B q.residual σ)
    (comp : SwapComponent σ (P.row U h).swap) (pres : ∀ z, B.Presents z)
    (lin : LinearIndependent ℂ (fun d : B.C.Block => fun z =>
      Matrix.trace ((B.block q.residual.G q.residual.field_eq d).val z).val))
    (e : StarCoordinates F q.residual.G base)
    (temp : ∀ y : Key K, y.G.Tempered y.ψ → ∀ e' : StarCoordinates F y.G base,
      Nonempty (TemperedBlockLabels L b y e')) :
    Coordinates (P.row U h) L (fieldBasis names full b) :=
  (Coordinates.ofField names full b labels (P.bound h) P.co σ ex comp pres lin e
    (temp (P.row U h).swap.original (P.row U h).swap.tempered e).some).some

end Langlands.Endoscopy.CoTempered.JacquetPreimage
