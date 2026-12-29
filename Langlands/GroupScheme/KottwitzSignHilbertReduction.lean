import Langlands.GroupScheme.KillingDiagonal
import Langlands.GroupScheme.KottwitzHilbertReal
import Langlands.GroupScheme.KottwitzSignHilbertReductionStatement
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormExistenceProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerModelExtension

/-! # From the relative Hilbert sign at finite places to Kottwitz sign reciprocity -/

open NumberField CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped Classical

universe u
namespace Langlands.GroupScheme

variable {F : Type u} [Field F] [NumberField F]

omit [NumberField F] in
private theorem real_embedding (w : {w : InfinitePlace F // w.IsReal}) (x : F) :
    (InfinitePlace.Completion.ringEquivRealOfIsReal w.2).toRingHom
      (algebraMap F w.1.Completion x) = InfinitePlace.embedding_of_isReal w.2 x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2 ((WithAbs.equiv w.1.1).symm x)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The sign at a real place can be calculated from any two global Killing diagonals. -/
theorem kottwitzRealSign_eq_relative {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (q : QuasiSplitInnerForm G) [IsAffineHom q.model.X.hom] [LocallyOfFiniteType q.model.X.hom]
    {m n : ℕ} {a : Fin m → F} {b : Fin n → F} (ha : IsKillingDiagonal q.model a)
    (hb : IsKillingDiagonal G b) (w : {w : InfinitePlace F // w.IsReal})
    (qr : QuasiSplitInnerForm (baseChangeField G w.1.Completion)) [IsAffineHom qr.model.X.hom] :
    kottwitzRealSign G w.1.Completion (InfinitePlace.Completion.ringEquivRealOfIsReal w.2) qr =
      KottwitzHilbert.relative (KottwitzHilbert.real w) a b := by
  let K := w.1.Completion
  have : IsAffineHom (baseChangeField G K).X.hom := (hG.baseChange_fieldPoint _).isAffineHom
  have : IsAffineHom (baseChangeField q.model K).X.hom :=
    (q.isQuasiSplit.isConnectedReductive.baseChange_fieldPoint _).isAffineHom
  obtain ⟨e⟩ := q.nonempty_iso_model_fieldExtension K hG qr
  have ha' := (ha.baseChange K).of_iso e
  have hb' := hb.baseChange K
  rw [kottwitzRealSign, ← killingPositiveIndex_baseChangeField G K, ha'.index, hb'.index,
    KottwitzHilbert.real_relative]
  simp only [Function.comp_apply, K, real_embedding w]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Hilbert reciprocity gives the product formula from the finite-place comparison. -/
theorem kottwitzSignHilbertReduction : KottwitzSignHilbertReductionStatement.{u} := by
  intro h F _ _ G hG qf qr hqr
  obtain ⟨q⟩ := quasiSplitInnerFormExistence F G hG
  have hQ := q.isQuasiSplit.isConnectedReductive
  have := hG.isAffineHom
  have := hQ.isAffineHom
  have := hG.smooth
  have := hQ.smooth
  obtain ⟨m, a, ha⟩ := exists_killingDiagonal q.model
  obtain ⟨n, b, hb⟩ := exists_killingDiagonal G
  have hf (v : HeightOneSpectrum (𝓞 F)) : kottwitzRankSign (qf v) =
      KottwitzHilbert.relative (KottwitzHilbert.finite v) a b := by
    let K := v.adicCompletion F
    have hv : IsConnectedReductive (baseChangeField G K) := hG.baseChange_fieldPoint _
    have := hv.isAffineHom
    have : IsAffineHom (baseChangeField q.model K).X.hom := (hQ.baseChange_fieldPoint _).isAffineHom
    have := (qf v).isQuasiSplit.isConnectedReductive.isAffineHom
    obtain ⟨e⟩ := q.nonempty_iso_model_fieldExtension K hG (qf v)
    exact h v _ hv (qf v) a b ((ha.baseChange K).of_iso e) (hb.baseChange K)
  have hr (w : {w : InfinitePlace F // w.IsReal}) :
      (haveI := hqr w
       kottwitzRealSign G w.1.Completion (InfinitePlace.Completion.ringEquivRealOfIsReal w.2) (qr w)) =
      KottwitzHilbert.relative (KottwitzHilbert.real w) a b := by
    have := hqr w
    exact kottwitzRealSign_eq_relative hG q ha hb w (qr w)
  simp only [hf, hr]
  exact KottwitzHilbert.product a b

end Langlands.GroupScheme
