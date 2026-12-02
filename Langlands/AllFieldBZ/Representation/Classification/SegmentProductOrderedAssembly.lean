import Langlands.AllFieldBZ.Representation.Classification.SegmentProductRankZero
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof
import Langlands.Group.GL.RankReindex

/-! Ordered datum constructors and the rank-zero product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory
open scoped TensorProduct

namespace Langlands.AllFieldBZ.Classification.SegmentProductOrderedAssembly

open Langlands.GeneralLinear
open LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Derivative
open OrderedCuspidalProductNondegeneracy (headTailBridge)
open SegmentProductRankZero (zeroDatumLineEquiv)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Equality transport of a smooth object is the usual matrix rank reindexing. -/
private def rankCastEquiv {a b : ℕ} (h : a = b)
    (A : letI := T.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier)) :
    letI := T.topology
    Representation.Equiv (A.representation.comp
      (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).symm.toMonoidHom)
      ((generalLinearRankCast T h).obj A).representation := by
  letI := T.topology
  subst b
  rw [GeneralLinear.reindex_finCongr_rfl]
  exact Representation.Equiv.mk (LinearEquiv.refl ℂ A) (fun _ => rfl)

/-- The inverse rank presentation uses the forward matrix reindexing. -/
private def rankCastSymmEquiv {a b : ℕ} (h : a = b)
    (A : letI := T.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier)) :
    letI := T.topology
    Representation.Equiv (A.representation.comp
      (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).toMonoidHom)
      ((generalLinearRankCast T h.symm).obj A).representation := by
  letI := T.topology
  subst b
  rw [GeneralLinear.reindex_finCongr_rfl]
  exact Representation.Equiv.mk (LinearEquiv.refl ℂ A) (fun _ => rfl)

private def secondFactorLineEquiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (e : V ≃ₗ[ℂ] ℂ) :
    (BinaryTensor.secondFactor V σ).Equiv σ :=
  Representation.Equiv.mk
    ((TensorProduct.congr e (LinearEquiv.refl ℂ W)).trans (TensorProduct.lid ℂ W))
    fun g => TensorProduct.ext' fun v w => by
      change (TensorProduct.lid ℂ W) ((TensorProduct.congr e (LinearEquiv.refl ℂ W))
          (v ⊗ₜ σ g w)) = σ g ((TensorProduct.lid ℂ W)
            ((TensorProduct.congr e (LinearEquiv.refl ℂ W)) (v ⊗ₜ w)))
      simp

/-- A one-dimensional rank-zero factor on the left can be omitted. -/
theorem nonempty_iso_omit_left_line {b : ℕ}
    (A : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear 0 F.Carrier))
    (B : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier))
    (hA : letI := T.topology; Module.finrank ℂ A = 1) :
    letI := T.topology
    Nonempty ((T.binaryNormalizedProductFunctor 0 b).obj (A, B) ≅
      (generalLinearRankCast T (Nat.zero_add b).symm).obj B) := by
  let := T.topology
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hA
  exact ⟨SmoothRep.mkIso ((T.binaryLeftZeroTensorEquiv rfl (A, B)).trans
    ((BinaryTensor.compEquiv (secondFactorLineEquiv B.representation e.symm) _).trans
      (rankCastSymmEquiv T (Nat.zero_add b) B)))⟩

theorem nonempty_iso_omit_right_line {a : ℕ}
    (A : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
    (B : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear 0 F.Carrier))
    (hB : letI := T.topology; Module.finrank ℂ B = 1) :
    letI := T.topology
    Nonempty ((T.binaryNormalizedProductFunctor a 0).obj (A, B) ≅ A) := by
  let := T.topology
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hB
  let eB := Langlands.Derivative.OrderedCuspidalProductNondegeneracy.firstFactorLineEquiv
    A.representation B e.symm
  exact ⟨SmoothRep.mkIso ((T.binaryRightZeroTensorEquiv rfl (A, B)).trans
    ((BinaryTensor.compEquiv eB _).trans (rankCastSymmEquiv T (Nat.add_zero a) A)))⟩

variable {T}

/-- Change only the numerical ambient rank of a datum. -/
def rankCast {a b : ℕ} (h : a = b) (d : SegmentProductDatum.{uV, uF} T a) :
    SegmentProductDatum.{uV, uF} T b where
  length := d.length
  segments := d.segments
  degree_sum := d.degree_sum.trans h
  blocks := d.blocks

@[simp] theorem rankCast_segments {a b : ℕ} (h : a = b)
    (d : SegmentProductDatum.{uV, uF} T a) :
    (rankCast h d).segments = d.segments := rfl

theorem rankCast_hasSegmentSocles {a b : ℕ} (h : a = b)
    (d : SegmentProductDatum.{uV, uF} T a) (hd : d.HasSegmentSocles) :
    (rankCast h d).HasSegmentSocles := hd

theorem rankCast_induced {a b : ℕ} (h : a = b)
    (d : SegmentProductDatum.{uV, uF} T a) :
    letI := T.topology
    (rankCast h d).induced = (generalLinearRankCast T h).obj d.induced := by
  subst b
  rfl

/-- The normalized product in rank zero is one-dimensional. -/
theorem finrank_zeroDatum (d : SegmentProductDatum.{uV,uF} T 0) :
    letI := T.topology
    Module.finrank ℂ d.induced = 1 :=
  (zeroDatumLineEquiv d).finrank_eq.trans (Module.finrank_self ℂ)

/-- Prepend one supplied segment and its actual block, preserving the tail order. -/
def cons {n : ℕ} (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (d : SegmentProductDatum.{uV, uF} T n) :
    SegmentProductDatum.{uV, uF} T (Δ.degree + n) where
  length := d.length + 1
  segments := Fin.cons Δ d.segments
  degree_sum := by
    rw [Fin.sum_univ_succ]
    simpa using congrArg (Δ.degree + ·) d.degree_sum
  blocks := Fin.cases A d.blocks

@[simp] theorem cons_segments {n : ℕ} (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (d : SegmentProductDatum.{uV, uF} T n) :
    List.ofFn (cons Δ A d).segments = Δ :: List.ofFn d.segments :=
  List.ofFn_cons _ _

theorem cons_hasSegmentSocles {n : ℕ} (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (d : SegmentProductDatum.{uV, uF} T n)
    (hA : T.IsSegmentSocle Δ A) (hd : d.HasSegmentSocles) :
    (cons Δ A d).HasSegmentSocles := Fin.cases hA hd

variable (T) in
/-- Splitting the first entry and rebuilding by `cons` preserves the datum. -/
theorem datum_cons {q : ℕ}
    (segments : Fin (q + 1) → Segment.{uV, uF} T)
    (blocks : letI := T.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (segments i).degree F.Carrier)) :
    letI := T.topology
    cons (segments 0) (blocks 0)
      (⟨q, Fin.tail segments, rfl, fun i => blocks i.succ⟩ :
        SegmentProductDatum.{uV, uF} T (∑ i : Fin q, (segments i.succ).degree)) =
    (⟨q + 1, segments, Fin.sum_univ_succ _, blocks⟩ :
      SegmentProductDatum.{uV, uF} T ((segments 0).degree +
        ∑ i : Fin q, (segments i.succ).degree)) := by
  let _ := T.topology
  cases segments using Fin.consCases with
  | cons Δ segments =>
    cases blocks using Fin.consCases with
    | cons A blocks => rfl

/-- A one-entry datum is its actual block, along the exact degree equality. -/
def singletonIso {n : ℕ} (d : SegmentProductDatum.{uV, uF} T n)
    (h : d.length = 1) (i : Fin d.length) :
    letI := T.topology
    d.induced ≅ (generalLinearRankCast T (d.shape.singleBlock_size h i)).obj (d.blocks i) := by
  letI := T.topology
  exact SmoothRep.mkIso ((T.singleBlockNormalizedProductEquiv d.shape h
    (fun j => (d.blocks j).representation) (fun j => (d.blocks j).isSmooth) i).trans
      (rankCastEquiv T (d.shape.singleBlock_size h i) (d.blocks i)))

/-- Prepending a block realizes the binary product, including an empty tail. -/
theorem nonempty_cons_iso_binary {n : ℕ} (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (d : SegmentProductDatum.{uV,uF} T n) :
    letI := T.topology
    Nonempty ((cons Δ A d).induced ≅
      (T.binaryNormalizedProductFunctor Δ.degree n).obj (A, d.induced)) := by
  let := T.topology
  rcases d with ⟨r, segments, hsum, blocks⟩
  cases r with
  | zero =>
    have hn : n = 0 := by simpa using hsum.symm
    subst n
    let d : SegmentProductDatum.{uV,uF} T 0 := ⟨0, segments, by simp, blocks⟩
    let eS : (cons Δ A d).induced ≅ A := singletonIso (cons Δ A d) rfl (0 : Fin 1)
    obtain ⟨eB⟩ := nonempty_iso_omit_right_line T A d.induced (finrank_zeroDatum d)
    exact ⟨eS ≪≫ eB.symm⟩
  | succ r =>
    subst n
    let d : SegmentProductDatum.{uV,uF} T _ := ⟨r + 1, segments, rfl, blocks⟩
    let c := cons Δ A d
    let e := headTailBridge T c.shape (rfl : c.shape.length = r + 2) c.blocks
    let eA := (SmoothRep.mkIso (SmoothRep.universeLiftEquiv.{uF} A)).symm
    exact ⟨e ≪≫ (T.binaryNormalizedProductFunctor _ _).mapIso (Iso.prod eA (Iso.refl _))⟩

end Langlands.AllFieldBZ.Classification.SegmentProductOrderedAssembly
