import Langlands.Endoscopy.CoTempered.StarGoodBlocks
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # From packet occurrences to the multiset of good blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k

namespace StarGoodBlocks

private theorem continuous_gl (X : StarFactors.{u}) : (matrixObject X.ρ).IsContinuous := by
  have hc : Continuous (fun w => (X.ρ w).val) := by
    apply continuous_matrix
    intro i j
    let l : Fin X.a := ⟨0, X.a.pos⟩
    have h := (Units.continuous_val.comp X.δ.property.2.1).matrix_elem
      (finProdFinEquiv (i,l)) (finProdFinEquiv (j,l))
    convert h using 1
    funext w
    exact (X.deligne w 1 i j l l |>.trans (by simp [GlobalGL.arthurEntry, l])).symm
  let V := Fin X.h → ℂ
  let _ := moduleTopology ℂ (Module.End ℂ V)
  let _ := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
  let _ : IsModuleTopology ℂ (Matrix (Fin X.h) (Fin X.h) ℂ) :=
    inferInstanceAs (IsModuleTopology ℂ (Fin X.h → Fin X.h → ℂ))
  exact (IsModuleTopology.continuous_of_linearMap
    (Matrix.toLinAlgEquiv' (n := Fin X.h) (R := ℂ)).toLinearMap).comp hc

private theorem matrix_rank {G : Type u} [Group G] {n : ℕ} (ρ : G →* ComplexGL n) :
    (matrixObject ρ).rank = n := by
  change Module.finrank ℂ (Fin n → ℂ) = n
  simp

section
variable {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    {m n : ℕ+} (X : WeilArthurBlock F E m n)

private theorem block_trace (triv : ∀ d, X.φ.val (1,d) = 1)
    (w : weilSubgroup F E) (d z : SL₂) :
    Matrix.trace (X.A.val ((w,d),z)).val =
      traceFunction (representative X.base) w * ∑ l, GlobalGL.arthurEntry n z l l := by
  have hw (d' : SL₂) : X.φ.val (w,d') = X.φ.val (w,1) := by
    calc
      _ = X.φ.val ((w,1) * (1,d')) := by simp
      _ = _ := by rw [map_mul, triv, mul_one]
  have he : X.φ.val (w,d) = wdWeil (artinNorm F E) X.φ w :=
    (hw d).trans (hw _).symm
  obtain ⟨f⟩ := (basisOf_eq_iff X.weil X.simple X.base).mp rfl
  rw [← traceFunction_eq_of_equiv f]
  have htrace : traceFunction X.weil.val w = Matrix.trace (X.φ.val (w,d)).val := by
    rw [he]
    exact Matrix.trace_toLin'_eq _
  rw [htrace]
  change (∑ j, (X.A.val ((w,d),z)).val j j) =
    (∑ j, (X.φ.val (w,d)).val j j) * _
  rw [← (finProdFinEquiv (m := m.val) (n := n.val)).sum_comp
    (fun j => (X.A.val ((w,d),z)).val j j), Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => X.tensor (w,d) z j j l l

end

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p} (A : StarGoodBlocks T)
    {W : Type w} (names : W ≃ IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E))

private theorem same_value (cat : BlockTraceCatalog B) (j k : (B.P p.residual).I)
    (hj : A.label names j = A.label names k)
    (hl : B.C.arthurDim ((B.P p.residual).block j) = B.C.arthurDim ((B.P p.residual).block k)) :
    B.sign p.residual T.inducingOcc (e j) = B.sign p.residual T.inducingOcc (e k) := by
  have hbase : (A.block j).base = (A.block k).base := names.symm.injective hj
  have hn : (⟨_, B.C.arthurPos ((B.P p.residual).block j)⟩ : ℕ+) =
      ⟨_, B.C.arthurPos ((B.P p.residual).block k)⟩ := Subtype.ext hl
  have hb : (B.P p.residual).block j = (B.P p.residual).block k := by
    apply (cat p.residual p.residual _ _).mpr
    intro w w' hw d z
    have he : T.field₀.move w = T.field₀.move w' := by
      apply Subtype.ext
      rw [T.field₀.agrees, T.field₀.agrees, hw]
    rw [A.identifies, A.identifies, he, block_trace _ (A.trivialDeligne j),
      block_trace _ (A.trivialDeligne k), hbase]
    exact congrArg (fun n : ℕ+ => traceFunction (representative (A.block k).base)
      (T.field₀.move w') * ∑ l, GlobalGL.arthurEntry n z l l) hn
  exact congrArg ((B.packet p.residual).pairing T.inducingOcc)
    ((B.P p.residual).family.gen_eq (i := j) (j := k) hb)

private theorem dim_label (j : (B.P p.residual).I) :
    (names (A.label names j)).1.val = B.C.lDim ((B.P p.residual).block j) := by
  rw [label, names.apply_symm_apply]
  exact matrix_rank (wdWeil (artinNorm D.factors.F D.factors.E) (A.block j).φ)

private theorem degree :
    ((A.blocks names).map fun z => (names z.1).1.val * z.2).sum = D.factors.n := by
  refine Eq.trans ?_ ((B.degree p.residual).trans T.degree₀)
  simp only [blocks, ofFamily, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
    A.good, Multiset.map_zero, zero_add, add_zero, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro j _
  exact congrArg (· * _) (A.dim_label names j)

end StarGoodBlocks

theorem starGoodBlocks : StarGoodBlocksStatement.{u,g,r,i,o,w,t,v,k} := by
  intro V _ _ K B cat x p D T A W names
  let ρ : ContinuousObjects.{u,0} (weilSubgroup D.factors.F D.factors.E) :=
    ⟨_, StarGoodBlocks.continuous_gl D.factors⟩
  let b := names.symm (basisOf ρ D.factors.simpleρ)
  have gl : matrixConstituents D.factors.ρ = {names b} := by
    rw [show names b = basisOf ρ D.factors.simpleρ from names.apply_symm_apply _]
    exact (show matrixConstituents D.factors.ρ = weilConstituents ρ from
      dite_eq_left ρ.property).trans (weilConstituents_irreducible ρ D.factors.simpleρ)
  let hit (z : W) (l : ℕ) (j : (B.P p.residual).I) :=
    A.label names j = z ∧ B.C.arthurDim ((B.P p.residual).block j) = l
  let f (z : W) (l : ℕ) := if h : ∃ j, hit z l j then
    B.sign p.residual T.inducingOcc (e h.choose) else 1
  refine ⟨f, b, A.degree names,
         { good := A.good, basis := names.toEmbedding, gl := gl, dimGL := ?_,
           label := A.label names, block := A.block, identifies := A.identifies,
           trivialDeligne := A.trivialDeligne, dual := ?_, weil := ?_,
           dim := A.dim_label names, blocks := rfl, values := ?_, parity := ?_ }, rfl, rfl⟩
  · change (names b).1.val = D.factors.h.val
    rw [show names b = basisOf ρ D.factors.simpleρ from names.apply_symm_apply _]
    exact StarGoodBlocks.matrix_rank D.factors.ρ
  · intro j
    have h := A.dual j
    dsimp only
    cases he : D.factors.lift <;> rw [he] at h <;> exact h
  · exact fun _ => names.apply_symm_apply _
  · intro j
    have he : ∃ k, hit (A.label names j) (B.C.arthurDim ((B.P p.residual).block j)) k :=
      ⟨j, rfl, rfl⟩
    exact (dite_eq_left he).trans (A.same_value names cat _ j he.choose_spec.1 he.choose_spec.2)
  · intro l hl
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hl
    have hz : A.label names j = b := congrArg Prod.fst hj
    have hlen : B.C.arthurDim ((B.P p.residual).block j) = l := congrArg Prod.snd hj
    subst l
    apply A.parity j
    rw [gl, ← hz, StarGoodBlocks.label, names.apply_symm_apply]

end Langlands.Endoscopy.CoTempered
