import Langlands.Stabilization.Descent.CoefficientEquations
import Langlands.Stabilization.Spectral.Theorem.OrbitalCoefficients
import Langlands.Stabilization.Global.HeckeSize

/-! # The geometric transfer sum on a matching adelic family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 4500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization Langlands.Stabilization.Global
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization.Descent.GeometricCoefficients
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v w q

variable {F : Type} [Field F] [NumberField F]

/-- Use the same matrix representative with its two centre models. -/
structure MWDatum (F : Type) [Field F] [NumberField F] where
  W : Type
  [group : Group W]
  [topology : TopologicalSpace W]
  L : TwistedMatrixLGroup W
  a : W → ComplexGL L.n
  datum : EndoscopicDatum L a
  data : Coefficient.GlobalData F datum

attribute [instance] MWDatum.group MWDatum.topology

def MWDatum.ofData {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (H : Coefficient.GlobalData F D) :
    MWDatum F := ⟨W, L, a, D, H⟩

private theorem MWDatum.eq_weight {W W' : Type} [Group W] [Group W']
    [TopologicalSpace W] [TopologicalSpace W'] {L : TwistedMatrixLGroup W}
    {L' : TwistedMatrixLGroup W'} {a : W → ComplexGL L.n} {a' : W' → ComplexGL L'.n}
    {D : EndoscopicDatum L a} {D' : EndoscopicDatum L' a'}
    {H : Coefficient.GlobalData F D} {H' : Coefficient.GlobalData F D'}
    (h : MWDatum.ofData H = MWDatum.ofData H') :
    (Coefficient.mwCoefficient H : ℂ) = (Coefficient.mwCoefficient H' : ℂ) := by
  let w : MWDatum F → ℂ := fun x => (Coefficient.mwCoefficient x.data : ℂ)
  change w (MWDatum.ofData H) = w (MWDatum.ofData H')
  exact congrArg w h

namespace MWTransfer

variable {V : Finset (Place F)} {A C : Input F V} {D : A.X.Datum}
    (e : Term A C D)

/-- At a regular index the stable orbital integral on the second test is
prescribed by the matching row on a representative of the first test. -/
def Regular (x : A.ordinary.Q) (y : C.ordinary.Q) : Prop :=
  ∃ a, A.ordinary.classOf a = x ∧ ∀ j : e.rows.regular,
    C.stable.eval j.val (C.stable.classOf y) = e.rows.row j a

theorem evaluate (d : C.Class → Dist C.ordinary) (hs : ∀ Q, C.IsStable (d Q))
    (O : A.Class) (x : A.ordinary.Q) (y : C.ordinary.Q) (h : Regular e x y) :
    e.contribution C.lift d O x = (Coefficient.mwCoefficient e.globalData : ℂ) *
      e.unionSum d O y := by
  obtain ⟨a, rfl, ha⟩ := h
  have ht : e.rows.IsTransfer e.transfer :=
    (transferDescent _ _ e.rows e.hasMatches e.determines).exists.choose_spec
  have hy : e.transfer (A.ordinary.classOf a) = C.stable.classOf y :=
    e.determines.eq_of_eval_eq fun j => (ht a j).trans (ha j).symm
  have he : C.stable.classOf (C.lift.val (e.transfer (A.ordinary.classOf a))) =
      C.stable.classOf y := (LinearMap.congr_fun C.lift.property _).trans hy
  have hk := (Submodule.Quotient.eq C.stable.kernel).mp he
  change (Coefficient.mwCoefficient e.globalData : ℂ) *
    e.unionSum d O (C.lift.val (e.transfer (A.ordinary.classOf a))) = _
  congr 1
  unfold Term.unionSum
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun Q _ => sub_eq_zero.mp ?_
  rw [← map_sub]
  exact LinearMap.mem_ker.mp (hs Q.val hk)

/-- Restore the maximal datum precisely in the quasi-split inner case. -/
abbrev Index (R : System.{q} F V) (i : R.I) :=
  (R.family i).J ⊕ {_u : Unit // (R.input i).X.QuasiSplitInner}

end MWTransfer

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)}
    {I : Type w} {T : AdelicTwist F G} {S : AdelicSpectrum.{v,w} T K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (A : GeometricSide.{q} T K V)

/-- Compatibility at one level. The proper summands use common representatives
and regular orbital rows. The maximal summand uses the convention of VI.5.4. -/
structure MWTransfer where
  index : MWTransfer.Index A.C A.j ≃ ↥(B.E V)
  datum : ∀ j, MWDatum.ofData ((A.C.family A.j).term j).globalData =
    MWDatum.ofData (B.globalData (index (.inl j)).val)
  group : ∀ j, (A.C.input (A.C.child A.j j).val).G ≅ (B.source (index (.inl j)).val).H
  maximal : ∀ h, (B.datum (index (.inr h)).val).datum.dual = B.L.dual ∧
    B.weight (index (.inr h)).val = 1
  readTest : ∀ j, (B.source (index (.inl j)).val).twist.Test →
    (A.C.input (A.C.child A.j j).val).ordinary.Q
  rows : ∀ j (f : T.Test) g, (B.source (index (.inl j)).val).tests.IsMatch V f g →
    MWTransfer.Regular ((A.C.family A.j).term j) (A.tests f) (readTest j g)

namespace MWTransfer

variable {B A} (M : MWTransfer B A)

/-- Value before multiplication by the coefficient. The maximal datum
uses the original test, as in the remark of VI.5.4. -/
def value (O : A.Class) (f : T.Test) (g : HeckeRegroup.Tests B) : Index A.C A.j → ℂ
  | .inl j => ((A.C.family A.j).term j).unionSum (A.C.SA (A.C.child A.j j)) O
      (M.readTest j (g (M.index (.inl j)).val))
  | .inr h => A.C.SA ⟨A.j, h.property⟩ O (A.tests f)

/-- A geometric evaluation indexed by all the active adelic data. -/
def sum (weight : B.J → ℂ) (O : A.Class) (f : T.Test) (g : HeckeRegroup.Tests B) : ℂ :=
  ∑ j : ↥(B.E V), weight j.val * M.value O f g (M.index.symm j)

theorem weight (j : (A.C.family A.j).J) :
    (Coefficient.mwCoefficient ((A.C.family A.j).term j).globalData : ℂ) =
      B.weight (M.index (.inl j)).val :=
  MWDatum.eq_weight (M.datum j)

/-- Reindex VI.5.4, retaining only stability of the lower terms. -/
theorem endoscopic (hs : A.C.StableBelow A.j) (O : A.Class) (f : T.Test)
    (g : HeckeRegroup.Tests B) (hg : HeckeRegroup.Matching B V f g)
    (wgt : B.J → ℂ) (hw : ∀ j, wgt j = B.weight j) :
    A.C.AE A.j O (A.tests f) = M.sum wgt O f g := by
  unfold sum
  rw [← Equiv.sum_comp M.index, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, hw]
  unfold System.AE System.transferred
  rw [Pi.add_apply, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have e := evaluate _ _ (hs j) O _ _ (M.rows j f _ (hg _ (M.index (.inl j)).property))
    exact e.trans (congrArg (· * M.value O f g (.inl j)) (M.weight j))
  · by_cases hi : (A.C.input A.j).X.QuasiSplitInner
    · let _ : Unique {_u : Unit // (A.C.input A.j).X.QuasiSplitInner} :=
        ⟨⟨⟨(), hi⟩⟩, fun _ => Subsingleton.elim _ _⟩
      rw [dite_eq_left hi, Fintype.sum_unique, (M.maximal _).2, one_mul]
      rfl
    · let _ : IsEmpty {_u : Unit // (A.C.input A.j).X.QuasiSplitInner} :=
        ⟨fun h => hi h.property⟩
      rw [dite_eq_right hi, Fintype.sum_empty]
      rfl

end MWTransfer
end Langlands.Endoscopy.GlobalPacket.Exhaustion
