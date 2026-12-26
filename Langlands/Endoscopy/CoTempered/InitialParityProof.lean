import Langlands.Endoscopy.CoTempered.InitialParity
import Langlands.Endoscopy.CoTempered.InitialWeightsProof
import Langlands.Endoscopy.CoTempered.SegmentBlocks
import Langlands.Endoscopy.CoTempered.ShapeParityProof
import Langlands.Endoscopy.Classification.SwapWeil
import Langlands.Endoscopy.Parameter.ParityChangeBasisProof
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # Parity of tempered blocks on one infinitesimal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Parameter.GlobalGL MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne _root_.Matrix
open scoped Classical
universe u g r i o t v k

namespace InitialParity

section Tensor
variable {G : Type u} [Group G] [TopologicalSpace G] (D : ConjugationData G)
    {m n : ℕ+} {φ : LRep nonarchimedean G m}
    {A : ARep nonarchimedean G (m.val * n.val)}

private theorem same_class {N N' : ℕ} {X : ARep nonarchimedean G N}
    {Y : ARep nonarchimedean G N'}
    (h : (⟨N,aClassOf X⟩ : Σ d, AClass nonarchimedean G d) = ⟨N',aClassOf Y⟩) :
    (∀ z, Y.val z = 1 → X.val z = 1) ∧
    (∀ z, trace (X.val z).val = trace (Y.val z).val) ∧
    ∀ ε, HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) X.val ε ↔
      HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) Y.val ε := by
  have he : N = N' := congrArg Sigma.fst h
  subst N'
  have hc : aClassOf X = aClassOf Y := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨Q,hQ⟩ := Quotient.exact hc
  change ∀ z, Q * X.val z = Y.val z * Q at hQ
  have heq : Y.val = changeBasis X.val Q := by
    ext1 z
    change Y.val z = Q * X.val z * Q⁻¹
    rw [hQ z, mul_inv_cancel_right]
  refine ⟨fun z hz => mul_left_cancel (show Q * X.val z = Q * 1 by rw [hQ z,hz,one_mul,mul_one]),
    fun z => ?_,fun ε => ?_⟩
  · rw [heq]
    exact (trace_units_conj Q (X.val z).val).symm
  · rw [heq]
    exact ((parityChangeBasis _ _ _ X.val Q).2.1 ε).symm

private theorem swap_sign {N : ℕ} (X : ARep nonarchimedean G N) {ε : ℂ}
    (h : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) X.val ε) :
    HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) (swapRep X).val ε := by
  obtain ⟨hs,B,⟨hn,hi⟩,ht⟩ := h
  exact ⟨hs,B,⟨hn,fun ⟨⟨w,d⟩,a⟩ x y => hi ((w,a),d) x y⟩,ht⟩

private theorem tempered (h : TensorFormula m n φ A.val) (hn : n.val = 1) :
    TemperedA A := by
  intro a
  refine Eq.trans ?_ (show A.val (1,1) = 1 from map_one _)
  apply Units.ext
  ext i j
  obtain ⟨⟨x,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨y,s⟩,rfl⟩ := finProdFinEquiv.surjective j
  have hs : s.val = 0 := by omega
  rw [h,h]
  simp only [arthurEntry,hs,hn,Nat.sub_self,pow_zero]

private theorem column_equiv (h : TensorFormula m n φ A.val) (hn : n.val = 1) :
    Nonempty (FiniteRepresentation.Equiv
      (matrixObject (φ.val.comp (MonoidHom.fst (G × SL₂) SL₂))) (matrixObject A.val)) := by
  let j : Fin n := 0
  have hi := column_injective (m := m) j
  have hs : Function.Surjective (arthurColumn (m := m) j) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).mp hi
  let f := LinearEquiv.ofBijective _ ⟨hi,hs⟩
  refine ⟨Representation.Equiv.mk f fun z => LinearMap.ext fun x => ?_⟩
  change arthurColumn j ((φ.val z.1).val *ᵥ x) = (A.val z).val *ᵥ arthurColumn j x
  have he : A.val z = A.val (z.1,1) := by
    calc
      _ = A.val ((z.1,1) * (1,z.2)) := by simp
      _ = _ := by rw [map_mul,tempered h hn,mul_one]
  rw [he]
  exact (h.act_first z.1 j x).symm

private theorem exists_sign (h : TensorFormula m n φ A.val) (hn : n.val = 1)
    (hs : (matrixObject φ.val).IsIrreducible)
    (ht : ∀ z, trace (A.val z).val =
      trace (A.val (((D.prodTrivial SL₂).prodTrivial SL₂).c z)⁻¹).val) :
    ∃ ε, HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) A.val ε := by
  obtain ⟨e⟩ := column_equiv h hn
  have tr (z : G × SL₂) : trace (φ.val z).val = trace (A.val (z,1)).val := by
    have he := FiniteRepresentation.traceFunction_eq_of_equiv e
    rw [← trace_toLin'_eq, ← trace_toLin'_eq (A.val (z,1)).val]
    exact congrFun he (z,1)
  have ht' (z : G × SL₂) : trace (φ.val z).val = trace (φ.val ((D.prodTrivial SL₂).c z)⁻¹).val := by
    rw [tr,tr,ht]
    change trace (A.val ((((D.prodTrivial SL₂).c z)⁻¹,(1 : SL₂)⁻¹))).val = _
    rw [inv_one]
  obtain ⟨ε,hε⟩ := ShapeParity.exists_hasParity hs ht'
  refine ⟨ε, HasParity.pull e.symm ?_⟩
  exact hε.pullback (MonoidHom.fst (G × SL₂) SL₂) 1 (fun _ => rfl) (map_one _)
    (fun _ => Commute.one_left _) (by rw [one_mul,one_mul]; rfl)

private theorem trivial_first (h : TensorFormula m n φ A.val)
    (ht : ∀ z, A.val ((1,z),1) = 1) (z : SL₂) : φ.val (1,z) = 1 := by
  refine Eq.trans ?_ (show φ.val (1,1) = 1 from map_one _)
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  apply column_injective (0 : Fin n)
  change arthurColumn _ ((φ.val (1,z)).val *ᵥ x) = arthurColumn _ ((φ.val (1,1)).val *ᵥ x)
  rw [← h.act_first, ← h.act_first, ht, ht]

omit [TopologicalSpace G] in
private theorem trace_dual {N : ℕ} {ρ : G →* ComplexGL N} {ε : ℂ} (h : HasParity D ρ ε)
    (w : G) : trace (ρ w).val = trace (ρ (D.c w)⁻¹).val := by
  obtain ⟨_,B,hB,_⟩ := h
  obtain ⟨Q,hQ⟩ := (conjugateDualityPairing _ D N ρ).mpr ⟨B,hB⟩
  rw [← trace_units_conj Q, hQ, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv]

private theorem sl_trace (n : ℕ+) (a : SL₂) :
    (∑ j, arthurEntry n a j j) = ∑ j, arthurEntry n a⁻¹ j j := by
  have he := (arthurEntry_dual_simConj n).trace_eq a
  rw [trace_transpose] at he
  exact he.symm

end Tensor

section Weil
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n : ℕ+} {φ : LRep nonarchimedean (weilSubgroup F E) m}
    (D : ConjugationData (weilSubgroup F E))

private theorem graph {k : ℕ} {σ : LRep nonarchimedean (weilSubgroup F E) k}
    (ht : ∀ a, σ.val (1,a) = 1) (w : weilSubgroup F E) (z : SL₂) :
    σ.val (w,z) = wdWeil (artinNorm F E) σ w := by
  have he (a : SL₂) : σ.val (w,a) = σ.val (w,1) := by
    rw [show (w,a) = (w,1) * (1,a) by simp, map_mul,ht,mul_one]
  exact (he z).trans (he _).symm

private def model {A : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val)}
    (h : TensorFormula m n φ A.val) (hs : (matrixObject φ.val).IsIrreducible)
    (ht : ∀ a, φ.val (1,a) = 1) : WeilArthurBlock F E m n where
  φ := φ
  A := A
  tensor := h
  simple := by
    apply (Henniart.LocalNumerical.isIrreducible_comp_iff_of_forall_exists
      (matrixObject φ.val).representation ((MonoidHom.id _).prod (artinNorm F E).diagonal) ?_).mpr hs
    rintro ⟨w,z⟩
    refine ⟨w,?_⟩
    change Matrix.toLin' (wdWeil (artinNorm F E) φ w).val =
      Matrix.toLin' (φ.val (w,z)).val
    rw [graph ht w z]

variable (X : WeilArthurBlock F E m n)

private theorem base_sign (ht : ∀ a, X.φ.val (1,a) = 1) {ε : ℂ}
    (h : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) X.A.val ε) :
    HasParity D (wdWeil (artinNorm F E) X.φ) (ε * (-1) ^ (n.val - 1)) := by
  have hp := X.tensor.parity_first (G := weilSubgroup F E) (k := nonarchimedean)
    (D := D.prodTrivial SL₂) h
  let f : weilSubgroup F E →* weilSubgroup F E × SL₂ := (MonoidHom.id _).prod 1
  have he : wdWeil (artinNorm F E) X.φ = X.φ.val.comp f :=
    MonoidHom.ext fun w => (graph ht w 1).symm
  rw [he]
  exact hp.pullback f 1 (fun _ => rfl) (map_one _) (fun _ => Commute.one_left _)
    (by rw [one_mul,one_mul]; rfl)

private theorem block_trace (ht : ∀ a, X.φ.val (1,a) = 1) (w : weilSubgroup F E) (d a : SL₂) :
    trace (X.A.val ((w,d),a)).val =
      trace (wdWeil (artinNorm F E) X.φ w).val * ∑ j, arthurEntry n a j j := by
  rw [← graph ht w d, trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => X.tensor (w,d) a i i j j

private theorem block_dual (ht : ∀ a, X.φ.val (1,a) = 1) {ε : ℂ}
    (h : HasParity D (wdWeil (artinNorm F E) X.φ) ε) (w : weilSubgroup F E) (d a : SL₂) :
    trace (X.A.val ((w,d),a)).val = trace (X.A.val (((D.c w)⁻¹,d⁻¹),a⁻¹)).val := by
  rw [block_trace X ht, block_trace X ht, trace_dual D h w, sl_trace n a]

private theorem sign_pow {m' n' : ℕ+} (Y : WeilArthurBlock F E m' n')
    (ht : ∀ a, Y.φ.val (1,a) = 1) (hn : n.val % 2 = n'.val % 2)
    {ε δ : ℂ} (h : HasParity D (wdWeil (artinNorm F E) Y.φ) (ε * (-1) ^ (n.val - 1)))
    (hy : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) Y.A.val δ) :
    ε = δ := by
  have he := HasParity.unique Y.simple h (base_sign D Y ht hy)
  have ht' := congrArg (fun z : ℂ => z * (-1)) he
  simp only [mul_assoc, ← pow_succ] at ht'
  rw [Nat.sub_add_cancel (show 1 ≤ n.val from n.property),
    Nat.sub_add_cancel (show 1 ≤ n'.val from n'.property),
    neg_one_pow_eq_pow_mod_two n.val, neg_one_pow_eq_pow_mod_two n'.val, hn] at ht'
  exact mul_right_cancel₀ (by simp) ht'

end Weil

section Field
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) {b d : B.C.Block}

private theorem swapped_trivial (hb : B.C.arthurDim b = 1) (hd : M.Swapped b d) :
    ∀ a, (M.first d).val (1,a) = 1 := by
  apply trivial_first (M.tensor d)
  intro z
  exact (same_class (weilAction P.lift) (X := M.rep d) (Y := swapRep (M.rep b)) hd).1
    ((1,z),1) (tempered (M.tensor b) hb z)

private theorem swapped_weights (hd : M.Swapped b d) :
    infinitesimalClasses (aClassOf (M.rep d)) = infinitesimalClasses (aClassOf (M.rep b)) := by
  have he := congrArg (fun p : Σ n, AClass nonarchimedean (weilSubgroup P.F P.E) n =>
    infinitesimalClasses p.2) hd
  exact he.trans (infinitesimalClasses_swap (aClassOf (M.rep b)))

private theorem swapped_sign (hd : M.Swapped b d) {ε : ℂ}
    (h : HasParity (((weilAction P.lift).prodTrivial SL₂).prodTrivial SL₂) (M.rep b).val ε) :
    HasParity (((weilAction P.lift).prodTrivial SL₂).prodTrivial SL₂) (M.rep d).val ε :=
  ((same_class (weilAction P.lift) (X := M.rep d) (Y := swapRep (M.rep b)) hd).2.2 ε).mpr
    (swap_sign _ _ h)

private theorem original_sign (hb : B.C.arthurDim b = 1) (hd : M.Swapped b d)
    (ht : ∀ a, (M.first d).val (1,a) = 1) {η : ℂ}
    (hs : HasParity (weilAction P.lift) (wdWeil (artinNorm P.F P.E) (M.first d)) η) :
    ∃ δ, HasParity (((weilAction P.lift).prodTrivial SL₂).prodTrivial SL₂) (M.rep b).val δ := by
  apply exists_sign _ (M.tensor b) hb (M.simple b)
  rintro ⟨⟨w,z⟩,a⟩
  have he := (same_class (weilAction P.lift) (X := M.rep d) (Y := swapRep (M.rep b)) hd).2.1
  change trace ((swapRep (M.rep b)).val ((w,a),z)).val =
    trace ((swapRep (M.rep b)).val ((((weilAction P.lift).c w)⁻¹,a⁻¹),z⁻¹)).val
  rw [← he, ← he]
  exact block_dual _ (model (M.tensor d) (M.simple d) ht) ht hs w a z

end Field
end InitialParity

open InitialParity

theorem initialParity : InitialParityStatement.{u,g,r,i,o,t,v,k} := by
  intro V hV tV K B P M closed b c hb hc ρ hρ hρ' ε h
  obtain ⟨d,hd⟩ := closed b hb
  obtain ⟨e,he⟩ := closed c hc
  have td := swapped_trivial M hb hd
  have te := swapped_trivial M hc he
  let X := model (M.tensor d) (M.simple d) td
  let Y := model (M.tensor e) (M.simple e) te
  rw [← swapped_weights M hd] at hρ
  rw [← swapped_weights M he] at hρ'
  obtain ⟨hbase,hn⟩ := initialWeights X Y td te ρ hρ hρ'
  obtain ⟨f⟩ := X.equiv_of_base_eq Y hbase
  have hp := base_sign (weilAction P.lift) X td (swapped_sign M hd h)
  have hp' := HasParity.pull f.symm hp
  obtain ⟨δ,hδ⟩ := original_sign M hc he te hp'
  have heq : ε = δ := sign_pow (weilAction P.lift) Y te hn hp' (swapped_sign M he hδ)
  exact heq.symm ▸ hδ

end Langlands.Endoscopy.CoTempered
