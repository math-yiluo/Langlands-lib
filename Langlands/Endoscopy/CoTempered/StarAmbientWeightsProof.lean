import Langlands.Endoscopy.CoTempered.StarAmbientWeights
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.BlockRealization

/-! # Accommodating an extra Weil label on the ambient row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l s

namespace StarPacketCase

set_option maxHeartbeats 2000000

private theorem tensorOne {m : ℕ} {n : ℕ+} (M : ComplexGL (m * n.val)) (R : ComplexGL m)
    (h : ∀ (i j : Fin m) (p q : Fin n),
      M.val (finProdFinEquiv (i,p)) (finProdFinEquiv (j,q)) =
        R.val i j * GlobalGL.arthurEntry n 1 p q) :
    Matrix.trace M.val = Matrix.trace R.val * n.val := by
  have hn : Matrix.trace (GlobalGL.arthurHom n 1).val = n.val := by simp
  rw [← hn, Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Matrix.trace, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => h j j p p

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators} {W : Type w}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

private theorem keptTrace (cat : BlockTraceCatalog B) (j : (B.P c.pres.residual).I)
    (w : c.key.G.Weil) :
    starBaseTrace B c.key (c.pres.keep j) w =
      (c.blocks.block j).weil.val.representation.character (c.T.field.move w) := by
  obtain ⟨v,hv⟩ := c.T.field₀.move.surjective (c.T.field.move w)
  have hw : ground c.key.G w = ground c.pres.residual.G v := by
    apply c.T.base.injective
    rw [← c.T.field.agrees,← c.T.field₀.agrees,hv]
  let X := c.blocks.block j
  let ν := artinNorm c.X.D.factors.F c.X.D.factors.E
  let z := c.T.field.move w
  have he : X.φ.val (z,1) = wdWeil ν X.φ z := by
    symm
    change X.φ.val (z,ν.diagonal z) = _
    rw [show (z,ν.diagonal z) = (z,(1 : SL₂)) * (1,ν.diagonal z) by simp,
      map_mul,c.blocks.trivialDeligne j,mul_one]
  have ht : X.weil.val.representation.character z = Matrix.trace (X.φ.val (z,1)).val := by
    rw [he]
    exact Matrix.trace_toLin'_eq _
  unfold starBaseTrace
  rw [show (B.P c.key).block (c.pres.keep j) = _ from c.pres.keeps j,
    (cat _ _ _ _).mp rfl w v hw 1 1,c.blocks.identifies,hv,ht,
    tensorOne (n := ⟨_,B.C.arthurPos ((B.P c.pres.residual).block j)⟩) _ _ (X.tensor (z,1) 1)]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (B.C.arthurPos _).ne')

private theorem addedTrace (k : (B.P c.key).I)
    (hk : (B.P c.key).block k = c.pres.gl c.T.j) (w : c.key.G.Weil) :
    starBaseTrace B c.key k w = Matrix.trace (c.X.D.factors.ρ (c.T.field.move w)).val := by
  let F := c.X.D.factors
  let z := c.T.field.move w
  unfold starBaseTrace
  rw [hk,c.T.adim,c.T.gl]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr F.b.pos.ne')).mpr
  refine (tensorOne (n := F.b) _ _ (F.arthur (z,1) 1)).trans ?_
  refine congrArg (fun a : ℂ => a * F.b.val) ?_
  refine (tensorOne (n := F.a) _ _ (F.deligne z 1)).trans ?_
  simp [F,c.X.gl,z]

private theorem addedIff (cat : BlockTraceCatalog B) (k : (B.P c.key).I)
    (hk : (B.P c.key).block k = c.pres.gl c.T.j) (j : (B.P c.pres.residual).I) :
    c.blocks.label j = c.X.block ↔
      starBaseTrace B c.key (c.pres.keep j) = starBaseTrace B c.key k := by
  have hρ := c.blocks.gl
  unfold matrixConstituents at hρ
  split at hρ
  next hcont =>
    let F := c.X.D.factors
    let ρ : ContinuousObjects.{u,0} (weilSubgroup F.F F.E) := ⟨matrixObject F.ρ,hcont⟩
    let X := c.blocks.block j
    have hb : basisOf ρ F.simpleρ = c.blocks.basis c.X.block := by
      simpa only [weilConstituents_irreducible ρ F.simpleρ,Multiset.singleton_inj] using
        (show weilConstituents ρ = _ from hρ)
    have tr (w) : starBaseTrace B c.key k w = ρ.val.representation.character (c.T.field.move w) :=
      (c.addedTrace k hk w).trans (Matrix.trace_toLin'_eq _).symm
    rw [← c.blocks.basis.injective.eq_iff,c.blocks.weil,← hb]
    constructor
    · intro he
      obtain ⟨f⟩ := (basisOf_eq_iff X.weil X.simple (basisOf ρ F.simpleρ)).mp he
      obtain ⟨g⟩ := (basisOf_eq_iff ρ F.simpleρ (basisOf ρ F.simpleρ)).mp rfl
      funext w
      rw [c.keptTrace cat,tr]
      exact congrFun ((traceFunction_eq_of_equiv f).trans (traceFunction_eq_of_equiv g).symm)
        (c.T.field.move w)
    · intro he
      have e := weilConstituents_of_trace X.weil ({()} : Multiset Unit) (fun _ => ρ) (by
        intro y
        obtain ⟨w,rfl⟩ := c.T.field.move.surjective y
        simpa only [Multiset.map_singleton, Multiset.sum_singleton] using
          (c.keptTrace cat j w).symm.trans ((congrFun he w).trans (tr w)))
      simpa [weilConstituents_irreducible X.weil X.simple,
        weilConstituents_irreducible ρ F.simpleρ,WeilArthurBlock.base,X] using e
  next => simp at hρ

end StarPacketCase

set_option maxHeartbeats 2000000 in
theorem starAmbientWeights : StarAmbientWeightsStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro weights V _ _ K B J Λ S R W ok c I X Y A D cat ha hd emb keeps
  obtain ⟨b,hb,_,_⟩ := weights c.blocks D hd emb
  have extend : ∃ e : W ↪ I.Class, (∀ j, e (c.blocks.label j) = D.base j) ∧
      ∀ k, (B.P c.key).block k = c.pres.gl c.T.j → e c.X.block = A.base k := by
    by_cases ex : ∃ k, (B.P c.key).block k = c.pres.gl c.T.j
    · obtain ⟨k,hk⟩ := ex
      let σ := Equiv.swap (b c.X.block) (A.base k)
      refine ⟨b.trans σ.toEmbedding,?_,?_⟩
      · intro j
        change σ (b (c.blocks.label j)) = D.base j
        have he : b (c.blocks.label j) = b c.X.block ↔ b (c.blocks.label j) = A.base k := by
          rw [b.injective.eq_iff,c.addedIff cat k hk,← ha,keeps,hb]
        by_cases h : b (c.blocks.label j) = b c.X.block
        · rw [h,show σ (b c.X.block) = A.base k from Equiv.swap_apply_left _ _,
            ← (he.mp h),hb]
        · exact (Equiv.swap_apply_of_ne_of_ne h (mt he.mpr h)).trans (hb j)
      · intro l hl
        change σ (b c.X.block) = A.base l
        refine (Equiv.swap_apply_left _ _).trans ((ha k l).mpr ?_)
        funext w
        rw [c.addedTrace k hk,c.addedTrace l hl]
    · exact ⟨b,hb,fun k hk => (ex ⟨k,hk⟩).elim⟩
  obtain ⟨e,he,ins⟩ := extend
  refine ⟨e,he,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := c.pres.places.surjective j
  unfold StarPacketCase.ambientName
  rw [Equiv.symm_apply_apply]
  rcases i with i|⟨i,v⟩
  · exact (he i).trans (keeps i).symm
  · have hi : i.val = c.T.j := by
      have h := c.T.one
      exact Fin.ext (by omega)
    exact ins _ ((c.pres.inserts i v).trans (congrArg c.pres.gl hi))

end Langlands.Endoscopy.CoTempered
