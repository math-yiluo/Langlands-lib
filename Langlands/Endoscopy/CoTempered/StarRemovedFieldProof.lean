import Langlands.Endoscopy.CoTempered.StarRemovedField
import Langlands.Endoscopy.CoTempered.StarFieldProof
import Langlands.Endoscopy.CoTempered.VirtualGammaProof
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.ParameterConjugationProof

/-! # Constructing the removed parameters by change of basis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardModules
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter GlobalGL Matrix
universe u g r i o t v k a l


namespace StarCommonField

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem transport_tensor {m m' n : ℕ+}
    (φ : LRep nonarchimedean (weilSubgroup F E) m) (φ' : LRep nonarchimedean (weilSubgroup F E) m')
    (ψ : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val))
    (ht : TensorFormula m n φ ψ.val) (he : ∀ t, character φ t = character φ' t) :
    ∃ ψ' : ARep nonarchimedean (weilSubgroup F E) (m'.val * n.val),
      TensorFormula m' n φ' ψ'.val ∧ ∀ t, trace (ψ.val t).val = trace (ψ'.val t).val := by
  have hm : m = m' := by
    have h := he 1
    simpa [character] using h
  subst m'
  have hc := class_eq_of_character_eq ((completeReducibility F E _).1 φ)
    ((completeReducibility F E _).1 φ') he
  have eq : ψ.val = (blockRep n φ).val := by
    apply MonoidHom.ext
    rintro ⟨t,a⟩
    apply Units.ext
    ext i j
    obtain ⟨⟨u,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨v,s⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (ht t a u v r s).trans (tensorFormula_blockRep n φ t a u v r s).symm
  have hq : Quotient.mk (plusSetoid _ _ _) (blockRep n φ) =
      Quotient.mk (plusSetoid _ _ _) (blockRep n φ') := congrArg (blockClass n) hc
  obtain ⟨g,hg⟩ := Quotient.exact hq
  change ∀ t, g * (blockRep n φ).val t = (blockRep n φ').val t * g at hg
  rw [← eq] at hg
  have ha := ((parameterConjugation nonarchimedean (weilSubgroup F E) _).2
    _ _ g hg).2.2.2.2.2.mp ψ.property
  refine ⟨⟨_,ha⟩,tensorFormula_blockRep n φ',fun t => ?_⟩
  change trace (ψ.val t).val = trace ((blockRep n φ').val t).val
  rw [show ψ.val t = g⁻¹ * (blockRep n φ').val t * g by
    rw [mul_assoc, ← hg, inv_mul_cancel_left]]
  exact trace_units_conj' g _

private theorem tensor_one {m n : ℕ+}
    (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (ψ : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val))
    (ht : TensorFormula m n φ ψ.val) (hn : n.val = 1) (z : weilSubgroup F E × SL₂) :
    character (associatedArtinRep ψ) z = character φ z := by
  have h : n = 1 := Subtype.ext hn
  subst n
  change trace (ψ.val (z,(artinNorm F E).diagonal z.1)).val = _
  rw [trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, character, trace]
  apply Finset.sum_congr rfl
  intro i _
  let _ : Unique (Fin (1 : ℕ+)) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.sum_unique]
  simp only [Matrix.diag_apply]
  rw [ht]
  simp [arthurEntry]
end

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {P : StarPlace.{u,t} V}

private theorem central_trace (E : StarSegmentData P S) (ρ : Λ) (w : weilSubgroup P.F P.E)
    (d : SL₂) : character (E.segment (HalfSegment.central ρ 1)) (w,d) = trace (E.weil ρ w).val := by
  rw [character, trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, trace]
  apply Finset.sum_congr rfl
  intro i _
  let _ : Unique (Fin (HalfSegment.central ρ 1).len) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.sum_unique]
  simp only [Matrix.diag_apply]
  rw [E.coord.formula]
  simp [HalfSegment.central, arthurEntry]
  rfl

private theorem compatible (M : StarFieldModels P B) (C : BlockParameters B P.lift)
    (hC : C.rep = M.rep) (x : Key K) (e : x.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E))
    (he : ∀ w, (e w).val = P.base (ground x.G w)) : C.Compatible x e := by
  intro b _ w d a
  have hm : M.models.weil x.G x.field_eq w = e w := Subtype.ext ((M.agrees x w).trans (he w).symm)
  rw [hC, M.at_key x b w d a, hm]

private theorem middle {x : Key K} {label : B.C.Block → Λ} {s : HalfSegment Λ}
    (h : s ∈ centralPart ((B.P x).bad.bind (starString B label))) :
    s = HalfSegment.central s.ρ 1 := by
  obtain ⟨h,hm⟩ := Multiset.mem_filter.mp h
  obtain ⟨b,_,hb⟩ := Multiset.mem_bind.mp h
  unfold starString HalfMultisegment.gl at hb
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
  simp only [HalfSegment.translate] at hm ⊢
  rw [hm]
  rfl

end StarCommonField

open StarCommonField in
set_option maxHeartbeats 2200000 in
theorem starRemovedField : StarRemovedFieldStatement.{u,g,r,i,o,t,v,k,a,l} := by
  intro V _ _ L K Λ S A x p X T N y H hc dom Y
  obtain ⟨P,M,C,hC,ext,base,ψF,μ,selfDual,E⟩ := A
  dsimp only [domain, Fixes] at dom
  obtain ⟨⟨hp,_,_,_⟩,hw,hs⟩ := dom
  subst P
  let B := L.table K
  have co := StarFieldModels.residual_co M.models p (L.presents _ _) (L.presents _ _) hc
  let D := (B.P p.residual).bad.bind (starString B Y.label)
  have seg : H.ordinary.segment = E.segment := eq_of_heq hs
  have weil : H.ordinary.weil = E.weil := eq_of_heq hw
  have coord : SegmentCoordinates S X.factors.lift H.ordinary.weil H.ordinary.segment := by
    rw [weil,seg]
    exact E.coord
  have strings : ∀ A : SegmentParameters S X.factors.lift, A.rep = H.ordinary.segment →
      ∀ b ∈ (B.P p.residual).bad, C.String A b (starString B Y.label b) := by
    intro A hA b hb
    let n : ℕ+ := ⟨_,B.C.arthurPos b⟩
    refine ⟨Y.label b,1,n,rfl,?_⟩
    rw [hA,seg,hC]
    refine transport_tensor (m := ⟨_,B.C.lPos b⟩) (m' := S.deg (Y.label b) * 1) (n := n)
      (M.first b) _ (M.rep b) (M.tensor b) ?_
    rintro ⟨w,d⟩
    have hm : b ∈ (B.P p.residual).blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
    have h (z : SL₂) : (M.first b).val (w,z) = (M.first b).val (w,1) := by
      calc
        _ = (M.first b).val ((w,1) * (1,z)) := by simp
        _ = _ := by rw [map_mul, M.first_trivial _ (L.presents _ _) co b hm, mul_one]
    have he : (M.first b).val (w,d) = wdWeil (artinNorm X.factors.F X.factors.E) (M.first b) w :=
      (h d).trans (h _).symm
    exact (congrArg (fun r => trace r.val) he).trans
      ((Y.weil b hb w).trans (central_trace E (Y.label b) w d).symm)
  have central : ∀ s ∈ centralPart D, ∀ w,
      character (C.piece (Y.idx s)).2 w = character (H.ordinary.segment s) w := by
    rintro s h ⟨w,d⟩
    obtain ⟨hn,ht⟩ := Y.central s h
    have he := tensor_one _ _ (M.tensor (Y.idx s)) hn (w,d)
    have ht' := (ht w d).trans (central_trace E s.ρ w d).symm
    rw [← middle (B := B) (x := p.residual) (label := Y.label) h] at ht'
    rw [seg]
    unfold BlockParameters.piece
    rw [hC]
    exact he.trans ht'
  let Z : RemovedParameters H := ⟨Y.rank,D,Y.model,C,starString B Y.label,Y.idx,L.presents _ _,
    L.presents _ _,compatible M C hC _ _ T.field₀.agrees,
    compatible M C hC _ _ H.ordinary.coord.agrees,coord,strings,rfl,central⟩
  exact ⟨Z,rfl,rfl,HEq.rfl,HEq.rfl,rfl,rfl⟩

end Langlands.Endoscopy.CoTempered
