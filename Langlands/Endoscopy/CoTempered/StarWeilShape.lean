import Langlands.Endoscopy.CoTempered.StarShapeProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # Weil representatives for the labels of an inducing packet -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.StarCaseRealization
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k

section
variable {q : ℕ} [Fact q.Prime] {F : PadicField.{u} q} {E : Extension F}
    {m n : ℕ+} {a : ℕ}

/-- A matrix model for a Weil class, with no Deligne action. -/
structure ModelsWeil (b : IrreducibleBasis.{u,0} (weilSubgroup F E))
    (ρ : LRep nonarchimedean (weilSubgroup F E) a) : Prop where
  trivial : ∀ d : SL₂, ρ.val (1,d) = 1
  simple : (matrixObject (wdWeil (artinNorm F E) ρ)).IsIrreducible
  class_eq : matrixConstituents (wdWeil (artinNorm F E) ρ) = {b}

variable {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    {ρ : LRep nonarchimedean (weilSubgroup F E) a}

theorem ModelsWeil.trace (h : ModelsWeil b ρ) (w : weilSubgroup F E) (d : SL₂) :
    Matrix.trace (ρ.val (w,d)).val = traceFunction (representative b) w := by
  have hc := h.class_eq
  unfold matrixConstituents at hc
  split at hc
  case isFalse => simp at hc
  rename_i cont
  let V : ContinuousObjects.{u,0} (weilSubgroup F E) :=
    ⟨matrixObject (wdWeil (artinNorm F E) ρ),cont⟩
  have he : basisOf V h.simple = b := by
    simpa only [Multiset.singleton_inj] using (weilConstituents_irreducible V h.simple).symm.trans hc
  obtain ⟨f⟩ := (basisOf_eq_iff V h.simple b).mp he
  have hw (z : SL₂) : ρ.val (w,z) = ρ.val (w,1) := by
    calc
      _ = ρ.val ((w,1) * (1,z)) := by simp
      _ = _ := by rw [map_mul,h.trivial,mul_one]
  have eq : ρ.val (w,d) = wdWeil (artinNorm F E) ρ w := (hw d).trans (hw _).symm
  rw [eq, ← traceFunction_eq_of_equiv f]
  exact (Matrix.trace_toLin'_eq _).symm

/-- Equality of the traces at every Deligne argument follows from the common
Weil class, even for two choices of coordinates and independently specified dimensions. -/
theorem ModelsWeil.trace_block (h : ModelsWeil b ρ) (Z : WeilArthurBlock F E m n)
    (ht : ∀ d, Z.φ.val (1,d) = 1) (he : b = Z.base) (w : weilSubgroup F E) (d : SL₂) :
    Matrix.trace (ρ.val (w,d)).val = Matrix.trace (Z.φ.val (w,d)).val := by
  have hz : ModelsWeil b Z.φ := ⟨ht,Z.simple,he.symm ▸ Z.singleton⟩
  exact (h.trace w d).trans (hz.trace w d).symm

private theorem of_block (Z : WeilArthurBlock F E m n) (ht : ∀ d, Z.φ.val (1,d) = 1)
    (he : b = Z.base) (ha : a = m.val) :
    ∃ σ : LRep nonarchimedean (weilSubgroup F E) a, ModelsWeil b σ := by
  subst a b
  exact ⟨Z.φ,ht,Z.simple,Z.singleton⟩

private theorem unused (N : ℕ) : ∃ σ : LRep nonarchimedean (weilSubgroup F E) N,
    ∀ d : SL₂, σ.val (1,d) = 1 := by
  refine ⟨⟨1,?_,?_,?_⟩,fun _ => rfl⟩
  · intro w
    change Module.End.IsSemisimple (Matrix.toLin' (1 : ComplexGL N).val)
    rw [Units.val_one,Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  · exact continuous_const
  · intro i j
    refine ⟨MvPolynomial.C ((1 : ComplexGL N).val i j),fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl
end

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (U : StarCaseRealization X T)

/-- One representation per label. Only labels occurring in the inducing
parameter are required to realize the prescribed basis class. -/
structure WeilFamily where
  rep : ∀ b, LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) (X.dim b)
  trivial : ∀ b (d : SL₂), (rep b).val (1,d) = 1
  realizes : ∀ j, ModelsWeil (U.basis (U.label j)) (rep (U.label j))

private theorem exists_at (b : W) :
    ∃ σ : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) (X.dim b),
      (∀ d : SL₂, σ.val (1,d) = 1) ∧ (b ∈ Set.range U.label → ModelsWeil (U.basis b) σ) := by
  by_cases h : b ∈ Set.range U.label
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨σ,hσ⟩ := of_block (U.block j) (U.trivialDeligne j) (U.weil j) (U.dim j)
    exact ⟨σ,hσ.trivial,fun _ => hσ⟩
  · obtain ⟨σ,hσ⟩ := unused (F := X.D.factors.F) (E := X.D.factors.E) (X.dim b)
    exact ⟨σ,hσ,fun e => False.elim (h e)⟩

def weilFamily : U.WeilFamily where
  rep b := (U.exists_at b).choose
  trivial b := (U.exists_at b).choose_spec.1
  realizes j := (U.exists_at (U.label j)).choose_spec.2 ⟨j,rfl⟩

variable {U}

theorem WeilFamily.agrees (R : U.WeilFamily) (j : (B.P p.residual).I)
    (w : weilSubgroup X.D.factors.F X.D.factors.E) (d : SL₂) :
    Matrix.trace ((R.rep (U.label j)).val (w,d)).val = Matrix.trace ((U.block j).φ.val (w,d)).val :=
  (R.realizes j).trace_block (U.block j) (U.trivialDeligne j) (U.weil j) w d

theorem WeilFamily.shape (R : U.WeilFamily)
    (pres : B.Presents p.residual) :
    InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep X.D.factors.ψ₀)
      R.rep (initialStrings X.φ₀) :=
  starShape directSumL U pres R.rep R.trivial (fun j w => R.agrees j w 1)

variable (U)

theorem exists_weil : ∃ ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E)
    (X.dim b), (∀ b (d : SL₂), (ρ b).val (1,d) = 1) ∧ ∀ j w,
    Matrix.trace ((ρ (U.label j)).val (w,1)).val = Matrix.trace ((U.block j).φ.val (w,1)).val :=
  ⟨U.weilFamily.rep,U.weilFamily.trivial,fun j w => U.weilFamily.agrees j w 1⟩

end Langlands.Endoscopy.CoTempered.StarCaseRealization
