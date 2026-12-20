import Langlands.Endoscopy.SimultaneousTransfer.TransitionOrbit
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.SimultaneousTransfer.RowRestriction
import Langlands.Endoscopy.SimultaneousTransferQuotient

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] {G H K J V : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {N : NormData α θ} {n : NormData α σ}

namespace NormData

/-- Choose the transversal as a function of the source locus alone. -/
private def select (α : G ≅ G) (X : Set (rationalPoints G))
    (h : ∃ s : Finset (Regular α), Weighted.MatchingRepresentatives (rationalTwist α) ⊤ X
      (fun p : ↥s => p.val.val)) := h.choose

def consistent {δ : Regular φ} (R : N.Representatives E δ) : N.Representatives E δ where
  reps := select α (N.locus E δ) ⟨R.reps, R.classes⟩
  classes := Classical.choose_spec (p := fun s : Finset (Regular α) =>
    Weighted.MatchingRepresentatives (rationalTwist α) ⊤ (N.locus E δ)
      (fun p : ↥s => p.val.val)) ⟨R.reps, R.classes⟩

theorem consistent_eq {δ : Regular φ} {ε : Regular ψ}
    (P : N.Representatives E δ) (Q : n.Representatives B ε) (h : N.locus E δ = n.locus B ε) :
    (consistent P).reps = (consistent Q).reps := by
  have same (X Y : Set (rationalPoints G)) (e : X = Y) (a b) : select α X a = select α Y b := by
    subst Y
    rfl
  exact same _ _ h _ _

end NormData

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {D : Source α} {S : Stable E} {T : Stable B}
  (A : Factors N D S) (a : Factors n D T)

/-- A fixed choice of simultaneous matching rows, using the same rational
representatives whenever two source loci coincide. -/
def Factors.rows (d : D.Converges) (s : S.Converges)
    (P : ∀ δ : N.rows E, N.Representatives E δ.val) : Matching (D.tests d) (S.tests s) :=
  A.matching d s fun δ => NormData.consistent (P δ)

namespace Transition
variable (L : Transition S T) (I : ChartIso θ σ)

/-- A paired occurrence of the very same source element. -/
def Linked (x : N.Pairs E) (y : n.Pairs B) : Prop :=
  I.paired E B x.val.1 y.val.1 ∧ x.val.2 = y.val.2

/-- Change of bifactors with one absolute normalization if there are any
corresponding pairs. -/
structure Normalization : Prop where
  det : N.det = n.det
  strong : ∀ p q, I.paired E B p q → q ∈ n.rows B → p ∈ N.rows E
  locus : ∀ p q, I.paired E B p q → q ∈ n.rows B → N.locus E p = n.locus B q
  ratio : ∀ x y, Linked I (N := N) (n := n) (E := E) (B := B) x y →
    ∀ r z, Linked I r z →
      a.relative.relative y z = L.weight x.val.1.val y.val.1.val *
        (L.weight r.val.1.val z.val.1.val)⁻¹ * A.relative.relative x r
  anchor : (∃ x y, Linked I (N := N) (n := n) (E := E) (B := B) x y) →
    ∃ x y, Linked I x y ∧ a.Δ y = L.weight x.val.1.val y.val.1.val * A.Δ x

variable {L I A a}

/-- A single absolute comparison fixes the common scalar in the relative formula. -/
theorem Normalization.factor (h : Normalization A a L I) {x : N.Pairs E} {y : n.Pairs B}
    (xy : Linked I x y) : a.Δ y = L.weight x.val.1.val y.val.1.val * A.Δ x := by
  obtain ⟨r, z, rz, eq⟩ := h.anchor ⟨x, y, xy⟩
  have e := h.ratio x y xy r z rz
  rw [← a.ratio, ← A.ratio, eq, mul_inv] at e
  apply mul_right_cancel (b := (L.weight r.val.1.val z.val.1.val)⁻¹ * (A.Δ r)⁻¹)
  exact e.trans (by ac_rfl)

/-- Empty matching sets are allowed in the pointwise transformation. -/
theorem Normalization.extended (h : Normalization A a L I)
    {p : Regular φ} {q : Regular ψ} (pq : I.paired E B p q) (hq : q ∈ n.rows B)
    (x : rationalPoints G) :
    n.extend B a.Δ q x = (L.weight p.val q.val : ℂ) * N.extend E A.Δ p x := by
  classical
  by_cases hx : x ∈ N.locus E p
  · have hy : x ∈ n.locus B q := h.locus p q pq hq ▸ hx
    simp only [NormData.extend, dite_eq_left hx, dite_eq_left hy]
    exact congrArg Units.val (h.factor (x := ⟨(p, x), hx⟩) (y := ⟨(q, x), hy⟩) ⟨pq, rfl⟩)
  · have hy : x ∉ n.locus B q := h.locus p q pq hq ▸ hx
    simp only [NormData.extend, dite_eq_right hx, dite_eq_right hy, mul_zero]

theorem Normalization.coeff (h : Normalization A a L I) {p : Regular φ} {q : Regular ψ}
    (pq : I.paired E B p q) (hq : q ∈ n.rows B)
    (P : N.Representatives E p) (Q : n.Representatives B q) :
    a.coeff q (NormData.consistent Q) =
      (L.weight p.val q.val : ℂ) • A.coeff p (NormData.consistent P) := by
  have det : n.twistRoot = N.twistRoot := by rw [NormData.twistRoot, NormData.twistRoot, h.det]
  unfold Factors.coeff
  rw [NormData.consistent_eq P Q (h.locus p q pq hq), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, smul_eq_mul, det, h.extended pq hq]
  congr 1
  ring

variable [LocallyOfFiniteType V.X.hom] [LocallyOfFiniteType J.X.hom] [CharZero F]
  (d : D.Converges) (s : S.Converges) (t : T.Converges)
  (P : ∀ δ : N.rows E, N.Representatives E δ.val)
  (Q : ∀ ε : n.rows B, n.Representatives B ε.val)

/-- Row comparison under change of auxiliary data for the same source. -/
theorem Normalization.restricts (h : Normalization A a L I)
    (density : TransitionDensityStatement.{u}) (dense : Dense (n.rows B))
    (lc : ∀ g, IsLocallyConstant (fun q : Regular ψ => (T.tests t).orbital q g))
    (b : (S.tests s).Q ≃ₗ[ℂ] (T.tests t).Q)
    (ev : ∀ p q, I.paired E B p q → ∀ x,
      (T.tests t).eval q (b x) = (L.weight p.val q.val : ℂ) * (S.tests s).eval p x) :
    (A.rows d s P).Restricts (a.rows d t Q) LinearMap.id b.toLinearMap := by
  let U := interior {q | ∃ p, I.paired E B p q}
  have du : Dense U := (density H J K V θ φ σ ψ E B I).2
  refine ⟨{q | q.val ∈ U}, ?_, ?_⟩
  · intro x y he
    obtain ⟨f, rfl⟩ := (T.tests t).kernel.mkQ_surjective x
    obtain ⟨g, rfl⟩ := (T.tests t).kernel.mkQ_surjective y
    have eq : (fun q : Regular ψ => (T.tests t).orbital q f) =
        (fun q : Regular ψ => (T.tests t).orbital q g) :=
      Continuous.ext_on (dense.inter_of_isOpen_right du isOpen_interior)
        (lc f).continuous (lc g).continuous (fun q hq => he ⟨q, hq.1⟩ hq.2)
    exact ((T.tests t).classOf_eq_iff f g).mpr (congrFun eq)
  · intro q hq
    have sub : U ⊆ {z | ∃ p, I.paired E B p z} := interior_subset
    obtain ⟨p, pq⟩ := sub (a := q.val) hq
    let δ : N.rows E := ⟨p, h.strong p q.val pq q.property⟩
    let w : Regular α → Regular α →₀ ℂ := fun i => Finsupp.single i 1
    refine ⟨δ, (L.weight p.val q.val.val : ℂ), w, ev p q.val pq, ?_, ?_⟩
    · intro i _ x
      rw [show w i = Finsupp.single i 1 from rfl, Finsupp.linearCombination_single, one_smul]
      rfl
    · refine (h.coeff pq q.property (P δ) (Q q)).trans ?_
      change _ = _ • Finsupp.linearCombination ℂ w (A.coeff p (NormData.consistent (P δ)))
      simp only [Factors.coeff, map_sum, w, Finsupp.linearCombination_single,
        Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl

/-- Transport of any transfer through a change of auxiliary data. Specializing
both occurrences to the same datum gives invariance of the transfer. -/
theorem Normalization.transfer (h : Normalization A a L I)
    (align : L.Aligned I) (coh : T.Coherent)
    (cov : StableCovarianceStatement.{u}) (classes : TransitionClassStatement.{u})
    (density : TransitionDensityStatement.{u}) (dense : Dense (n.rows B))
    (lc : ∀ f, IsLocallyConstant (fun p : Regular φ => (S.tests s).orbital p f))
    (lc' : ∀ g, IsLocallyConstant (fun q : Regular ψ => (T.tests t).orbital q g))
    (rows : RowRestrictionStatement.{u,u}) :
    ∃! b : (S.tests s).Q ≃ₗ[ℂ] (T.tests t).Q,
      (∀ f, b ((S.tests s).classOf f) = (T.tests t).classOf (L.tests f)) ∧
      (∀ p q, I.paired E B p q → ∀ x,
        (T.tests t).eval q (b x) = (L.weight p.val q.val : ℂ) * (S.tests s).eval p x) ∧
      ∀ U U', (A.rows d s P).IsTransfer U → (a.rows d t Q).IsTransfer U' →
        b.toLinearMap.comp U = U' := by
  obtain ⟨b, ⟨tests, ev⟩, uniq⟩ := align.descent s t coh cov classes density lc lc'
  refine ⟨b, ⟨tests, ev, ?_⟩, fun c hc => uniq c ⟨hc.1, hc.2.1⟩⟩
  intro U U' hu hu'
  exact rows.1 _ _ _ _ _ _ _ _ (h.restricts d s t P Q density dense lc' b ev) U U' hu hu'

end Transition
end Langlands.Endoscopy.SimultaneousTransfer
