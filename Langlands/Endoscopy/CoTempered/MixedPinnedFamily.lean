import Langlands.Endoscopy.CoTempered.MixedPinnedPrincipal
import Langlands.Endoscopy.CoTempered.MixedImageFamily
import Langlands.Endoscopy.CoTempered.MixedSourceMatchingProof
import Langlands.Endoscopy.CoTempered.MixedAllSourceProof
import Langlands.Endoscopy.CoTempered.MixedTerminalSquareProof

/-! # Principal transfer for a family of pinned mixed charts -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
open TwistedAubert MixedSourceLevis MixedKeyRows
open MixedPrincipalImage MixedAmbientFamily MixedComparisonKeys MixedAllSource
universe u r i o w t v k a l uc ul n j
set_option maxHeartbeats 6400000
open Langlands.AlgebraicGeometry.PointTopology
namespace MixedPinnedFamily

/-- Both lists of rows and their principal comparison once a pair is available. -/
structure Rows {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} (D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a})
    (J : B.Duality) {nn : ℕ} {d : Fin nn → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (a b : Key K) : Prop where
  src : GLMatching R.σ R.square R.ψ R.c D Z a
  tgt : GLMatching R.σ R.square R.ψ R.c D (fun j => swapRep (Z j)) b
  positive : (GLMatching R.σ R.square R.ψ R.c D Z a →
    GLMatching R.σ R.square R.ψ R.c D (fun j => swapRep (Z j)) b →
    Nonempty (RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b)) →
    PositiveRows.{u,u,max (u+1) r,i,o,t,v,k,a,uc,ul} R.σ R.square R.continuous R.ψ R.c D J Z a b

/-- Use one pinned source complex in the prescribed charts whenever a pair exists.
Forward coverage and the involution are required only for marked targets. -/
inductive AtKeys
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} (D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a})
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    (T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀) (marked : Prop)
    {nn : ℕ} {d : Fin nn → ℕ} (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (a b : Key K) : Prop where
  | charts {hg : (B.P a).group = (B.P b).group}
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (C : ChartedKeys R.σ R.square R.ψ R.c D Z a b hg M)
    (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0))
    [(B.group a).haar.Regular] (A : (B.group a).ComponentChoice)
    (τ : Equiv.Perm (N.rows E₀)) (c : rationalPoints T₀ ≃ₜ* rationalPoints T₀)
    (coh : S.Coherent) (cen : S.CentralMeasures) (tor : S.TorusMeasures)
    {Y : Type u} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    (params : (MixedSourceMatching.localData M coh cen tor).Parameters Y)
    (ht : IsConnectedReductive T₀) (labels : OperatorLabels T O e)
    (geom : Nonempty (RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b) →
      ∃ (P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b) (U : C.Realization P)
        (cut : ∀ s, reflect s = s → CutLevi (U.Y.Y.atSource U.Y.groupIndex) s),
        MatrixRays (Z := O) (e := e) M C.C C.J cut)
    (sym : Symmetry M τ c) (align : ∀ z, C.J.e (c z) = act A (C.J.e z))
    (rev : MixedSourceMatching.Reverse.{u,j,u} params τ) (fwd : marked → params.Covered.{u,j,u})
    (hinv : marked → Function.Involutive (rationalPoints.mapEquiv α)) : AtKeys R D T marked Z a b

/-- Implications for ordinary operators, rational cuts and the projected tests. -/
structure Lemmas : Prop where
  rational : MixedSourceConnectedStatement.{t,v,k,i,u,max u r,o,a}
  extension : MixedSourceExtensionStatement.{t,v,k,i,u,max (u+1) r,o,a}
  standardCuts : MixedSourceStandardStatement.{u,max (u+1) r}
  conjugation : MixedSourceConjugationStatement.{u,max (u+1) r}
  rays : MixedMatrixRaysStatement.{t,v,k,i,u,max (u+1) r,o,a,u,ul}
  geometry : MixedSourceGeometryStatement.{t,v,k,i,u,max (u+1) r,o,a,u,ul}
  unique : ChartedSignStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u}
  chart : MixedPrincipalImage.ChartStatement.{t,v,k,i,u,max (u+1) r,o,a,u,u}
  trace : LateComponentTraceStatement.{u,max (u+1) r,max (u+1) r}

private theorem ordinary (hL : Lemmas.{u,r,i,o,t,v,k,a,uc,ul})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} {D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a}}
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀] [IsNonarchimedeanLocalField L₀]
    {T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀} {x : Key K}
    {O : D.OrderedCuts x 0} {e : O.rows.Relabel (D.packetRows x 0)} (labels : OperatorLabels T O e) :
    T.operators.models.Induction x 0 O.ambient ∧
      (∀ q ∈ standard x.G, StandardCut (O.ordinaryChart e q) L₀) ∧
      ∀ q ∈ standard x.G, ConjugateCuts (O.ordinaryChart e q) (O.ordinaryChart e (mate x.G q)) := by
  cases labels with
  | rational h j rank cuts =>
    refine hL.rational T.operators.models O e
      (T.chart _ h) (T.equiv _ h) (B.Y.connected _ h) j ?_ rank cuts
    simp only [Operators.models, dite_eq_right h]
    rfl
  | extension h hpos j rank action cuts std =>
    have hm : T.operators.models (B.P x).group = (T.extension _ h hpos).models := by
      simp only [Operators.models, dite_eq_left h, T.positive _ h hpos]
    obtain ⟨ind,conj⟩ := hL.extension
      T.operators.models O e (T.extension _ h hpos) j hm rank action cuts
    exact ⟨ind,std,conj⟩

/-- Principal transfer on the common charts, projected matching at the source
and a detecting test at each marked target satisfying ECR1. -/
theorem AtKeys.inputs (h : Lemmas.{u,r,i,o,t,v,k,a,uc,ul})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {R : MixedOperators.RowContext.{u,uc,ul} F E}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} {D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a}}
    {nn : ℕ} {d : Fin nn → ℕ} {Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {a b : Key K}
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀} {J : B.Duality} {marked : Prop}
    (hj : J = B.duality T.operators.models) (rows : AtKeys.{u,r,i,o,t,v,k,a,uc,ul,j} R D T marked Z a b) :
    Rows R D J Z a b ∧ MixedImageFactors.Projected D a ∧
      (marked → D.ECR1 b → MixedFactorSign.Nonvanishing D b) := by
  subst J
  cases rows with
  | @charts hg G₀ T₀ _ _ _ _ _ _ α Q E₀ S N M _ _ _ _ C O e _ A τ c coh cen tor Y _ _ params ht labels geom sym align rev fwd hinv =>
    have germs := mixedSourceMatching M coh cen tor τ marked params rev fwd
    have src := h.chart M τ D a C.C C.J marked C.uses germs
    refine ⟨⟨C.src.glMatching, C.tgt.glMatching, ?_⟩,
      ⟨A, MixedPrincipalImage.fixed_of_trace a A h.trace, (src.2 A c sym align).2.1⟩, ?_⟩
    · intro pairs
      obtain ⟨P, U, cut, matrix⟩ := geom (pairs C.src.glMatching C.tgt.glMatching)
      obtain ⟨ind, std, conj⟩ := ordinary h labels
      let data : U.MatrixData T.operators.models := ⟨O, e, ht, ind, std, conj, cut, matrix⟩
      exact data.positive h.standardCuts h.conjugation h.rays h.geometry h.unique terminalSquare
    · intro yes h1
      have fromGL := (h.chart M τ D b C.C' C.J' marked C.uses' germs).1 yes
      let w := C.C'.e
      have hinvol : Function.Involutive (D.gl b).twist := by
        intro x
        obtain ⟨g,rfl⟩ := w.surjective x
        change (D.gl b).twist ((D.gl b).twist (C.C'.e g)) = _
        rw [← C.C'.twist, ← C.C'.twist, hinv yes]
      have he : (⇑(D.gl b).twist) = w ∘ (rationalPoints.mapEquiv α) ∘ w.symm := by
        funext x
        change (D.gl b).twist x = C.C'.e (rationalPoints.mapEquiv α (C.C'.e.symm x))
        rw [C.C'.twist, ContinuousMulEquiv.apply_symm_apply]
      have hc : Continuous (D.gl b).twist := by
        rw [he]
        have hα : Continuous (rationalPoints.mapEquiv α) :=
          continuous_rationalPointMap L₀ α.hom.hom.hom
        exact w.continuous.comp (hα.comp w.symm.continuous)
      obtain ⟨f,hf⟩ := MixedAllSource.extended_test (D := D) (b := b) hc hinvol
      obtain ⟨t,hm⟩ := fromGL f
      exact MixedPrincipalImage.nonvanishing D b h1 hm (by rw [hf]; exact one_ne_zero)

end MixedPinnedFamily
end Langlands.Endoscopy.CoTempered
