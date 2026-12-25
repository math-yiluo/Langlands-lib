import Langlands.Endoscopy.CoTempered.StarAubertWeights
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.Endoscopy.Parameter.BlockRealization
import Mathlib.Logic.Equiv.Fintype

/-! # Matching the finite set of weight bases -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k s

namespace StarReadsBases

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

private theorem extend {I : Type i} [Fintype I] {W : Type w} {Y : Type s}
    (a : W ↪ Y) (f : I → W) (g : I → Y) (h : ∀ j k, f j = f k ↔ g j = g k) :
    ∃ b : W ↪ Y, ∀ j, b (f j) = g j := by
  classical
  let F := Finset.univ.image f
  have pre (x : F) : ∃ j, f j = x.val := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp x.property
    exact ⟨j,e⟩
  choose j hj using pre
  have inj : Function.Injective (fun x => g (j x)) := by
    intro x y he
    exact Subtype.ext ((hj x).symm.trans (((h _ _).mpr he).trans (hj y)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : F => a x) (fun x => g (j x))
    (a.injective.comp Subtype.val_injective) inj
  refine ⟨a.trans σ.toEmbedding,fun i => ?_⟩
  let x : F := ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  exact (hσ x).trans ((h _ _).mp (hj x))

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (R : StarCaseRealization X T)

private theorem character (j : (B.P p.residual).I) (w : p.residual.G.Weil) :
    starBaseTrace B p.residual j w =
      (R.block j).weil.val.representation.character (T.field₀.move w) := by
  unfold starBaseTrace
  rw [R.identifies, restrict _ (R.trivialDeligne j)]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (B.C.arthurPos _).ne')

private theorem label_iff (j k : (B.P p.residual).I) :
    R.label j = R.label k ↔ starBaseTrace B p.residual j = starBaseTrace B p.residual k := by
  rw [← R.basis.injective.eq_iff, R.weil, R.weil]
  constructor
  · intro he
    obtain ⟨f⟩ := (basisOf_eq_iff (R.block j).weil (R.block j).simple (R.block k).base).mp he
    obtain ⟨g⟩ := (basisOf_eq_iff (R.block k).weil (R.block k).simple (R.block k).base).mp rfl
    funext w
    rw [character R, character R]
    exact congrFun ((traceFunction_eq_of_equiv f).trans (traceFunction_eq_of_equiv g).symm)
      (T.field₀.move w)
  · intro he
    have eq := weilConstituents_of_trace (R.block j).weil ({()} : Multiset Unit)
      (fun _ => (R.block k).weil) (by
        intro y
        obtain ⟨w,rfl⟩ := T.field₀.move.surjective y
        simpa only [Multiset.map_singleton, Multiset.sum_singleton] using
          (character R j w).symm.trans ((congrFun he w).trans (character R k w)))
    simpa [weilConstituents_irreducible (R.block j).weil (R.block j).simple,
      weilConstituents_irreducible (R.block k).weil (R.block k).simple,
      WeilArthurBlock.base] using eq

end StarReadsBases

theorem starAubertWeights : StarAubertWeightsStatement.{u,g,r,i,o,w,t,v,k,s} := by
  intro V _ _ K B x p W X T R I U D h emb
  obtain ⟨a⟩ := emb
  obtain ⟨b,hb⟩ := StarReadsBases.extend a R.label D.base
    (fun j k => (StarReadsBases.label_iff R j k).trans (h j k).symm)
  exact ⟨b,hb,fun j => by rw [hb,D.fixed],fun j hj => by rw [hb,D.middle j hj]⟩

end Langlands.Endoscopy.CoTempered
