import Langlands.Endoscopy.GenericIntertwining.ArchimedeanScalar
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDualProof
import Langlands.Endoscopy.GenericIntertwining.LiftScalarProof
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminantProof

/-! # The scalar identity with archimedean local factors -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open VirtualRepresentation LiftScalar
open scoped Pointwise

universe i r t x

namespace ArchimedeanLift

variable {G : Type} [Group G] [TopologicalSpace G] {w : G}
  {I : Type i} {R : Type r} {T : Type t} {X : Type x}
  [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
  [AddCommGroup T] [AddCommGroup X]

def detAt (w : G) : Virtual G →+ Additive ℂˣ where
  toFun B := Additive.ofMul (ExactGrothendieckGroup.determinantCharacter (predicate G) B w)
  map_zero' := congrArg Additive.ofMul (ExactGrothendieckGroup.determinantCharacter_zero_apply _ _)
  map_add' B C := congrArg Additive.ofMul
    (ExactGrothendieckGroup.determinantCharacter_add_apply _ B C _)

theorem detAt_ofRep (w : G) (V : Continuous G) :
    (detAt w (ofRep V)).toMul = V.val.determinantCharacter w :=
  Units.ext (ExactGrothendieckGroup.determinantCharacter_ofRepresentation_apply _ V w)

private theorem split_one :
    (detAt RealWeil.j (ofRep RealCharacterData.trivial.representation)).toMul = 1 := by
  rw [detAt_ofRep]
  exact (ArchimedeanDual.det_realBlock (.character RealCharacterData.trivial)).trans rfl

private theorem induced_neg_one :
    (detAt RealWeil.j (ofRep ComplexCharacterData.trivial.realInducedRepresentation)).toMul = -1 := by
  rw [detAt_ofRep]
  refine (ArchimedeanDual.det_realBlock (.induced ComplexCharacterData.trivial)).trans ?_
  change realSign (-1) * 1 = -1
  rw [mul_one]
  apply Units.ext
  simp

private theorem complex_laws : complexRank.Laws (detAt (-1 : ComplexWeil)) := by
  rw [complexRank, RankOne.Laws, detAt_ofRep, one_pow]
  apply Units.ext
  change (1 : ℂ) = LinearMap.det ((1 : ℂ) • LinearMap.id (R := ℂ) (M := ℂ))
  rw [one_smul, LinearMap.det_id]

private theorem real_laws (a : ℝˣ) (c : NNReal) (hc : 0 < c) (b : RealRoot) :
    (b.rank a c hc).Laws (detAt RealWeil.j) := by
  cases b with
  | split => rw [RealRoot.rank, RankOne.Laws, split_one, one_pow]
  | restriction => rw [RealRoot.rank, RankOne.Laws, induced_neg_one, complexRealLambda_sq]
  | unitary =>
    simp only [RealRoot.rank, RankOne.Laws, split_one, one_pow, map_sub, toMul_sub,
      induced_neg_one, div_one, (archimedeanProduct.2.2 a c hc).2.2.1]
    simp

variable (A : Action I R T X w)

def Action.comparison : Comparison I T X (Virtual G) where
  embed := A.embed
  inj := A.inj
  x := A.x
  coroots := A.coroots
  restrict := A.restrict
  weight := A.weight
  character := A.torus.comp A.embed
  det := detAt w
  parameter β := ofRep (A.V β)
  pinned β := ofRep (A.pinned β)

private theorem Action.scalar_of_local (eps : I → ℂˣ) (rank : R → RankOne (Virtual G))
    (tate : ∀ β ∈ A.dual.returning, eps β * eps (-β) = (A.V β).val.determinantCharacter w)
    (refines : A.Refines rank) (even : ∀ b ∈ A.reduced.returning, rank (-b) = rank b)
    (laws : ∀ b, (rank b).Laws (detAt w)) : A.Scalar eps rank := by
  let F : Factors I R (Virtual G) := ⟨A.dual, A.reduced, eps, rank⟩
  apply liftScalar F A.comparison
  refine ⟨A.lift, A.maps, A.weights, ?_, ?_, ?_, ?_, fun b _ => laws b⟩
  · intro β hβ
    exact (tate β hβ).trans (detAt_ofRep _ _).symm
  · intro β hβ
    apply Additive.toMul.injective
    change (detAt w (ofRep (A.V β))).toMul =
      (A.torus (A.embed (A.weight β)) + detAt w (ofRep (A.pinned β))).toMul
    rw [toMul_add, detAt_ofRep, detAt_ofRep, A.weights β hβ]
    apply Units.ext
    rw [Units.val_mul]
    exact leviDeterminant _ _ _ _ (A.levi β hβ)
  · obtain ⟨piece, rows, cols⟩ := refines
    calc
      _ = ∑ β ∈ A.dual.returning, ∑ b ∈ A.reduced.returning, piece β b :=
        Finset.sum_congr rfl rows
      _ = ∑ b ∈ A.reduced.returning, ∑ β ∈ A.dual.returning, piece β b := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b hb => (cols b hb).symm
  · intro b hb
    exact congrArg RankOne.factor (even b hb)

private theorem keep_positive (D : Path I) {Y : I → Type*} (P Q : ∀ β, Y β)
    (fix : ∀ β, -β ∉ D.returning → Q β = P β) (β : I) (h : β ∈ D.returning) : Q β = P β := by
  apply fix
  intro hn
  have hp := (Finset.mem_filter.mp h).2.1
  have hm := (Finset.mem_filter.mp hn).2.1
  exact Finset.disjoint_left.mp D.disj₁ hp (Finset.mem_neg.mpr ⟨-β, hm, neg_neg β⟩)

private theorem complete_negatives (D : Path I) {Y : I → Type*} (P : ∀ β, Y β)
    (ok : ∀ β, Y (-β) → Prop) (exists_neg : ∀ β ∈ D.returning, ∃ q, ok β q) :
    ∃ Q : ∀ β, Y β, (∀ β, -β ∉ D.returning → Q β = P β) ∧
      ∀ β ∈ D.returning, ok β (Q (-β)) := by
  classical
  have exists_at (β : I) : ∃ q : Y β, (-β ∉ D.returning → q = P β) ∧
      ∀ γ ∈ D.returning, ∀ e : β = -γ, ok γ (e ▸ q) := by
    by_cases h : ∃ γ ∈ D.returning, β = -γ
    · obtain ⟨γ, hγ, rfl⟩ := h
      obtain ⟨q, hq⟩ := exists_neg γ hγ
      refine ⟨q, fun hn => False.elim (hn (by simpa using hγ)), fun δ _ e => ?_⟩
      have : γ = δ := neg_injective e
      subst δ
      exact hq
    · exact ⟨P β, fun _ => rfl, fun γ hγ e => False.elim (h ⟨γ, hγ, e⟩)⟩
  choose Q hQ using exists_at
  exact ⟨Q, fun β => (hQ β).1, fun β h => (hQ (-β)).2 β h rfl⟩

end ArchimedeanLift

open ArchimedeanLift

/-- Complete the opposite presentations once and for all, then apply the
common comparison at every self-dual scale. -/
theorem archimedeanScalar : ArchimedeanScalarStatement.{i,r,t,x} := by
  intro I R T X _ _ _ _ _ _
  constructor
  · intro A P href
    let ok (β : I) (q : ComplexPresentation (A.V (-β))) : Prop :=
      q.blocks = (P β).blocks.map ComplexCharacterData.inverse ∧
      ∀ (a : ℂˣ) (c : NNReal) (hc : 0 < c), (c : ℝ) = ‖(a : ℂ)‖ → ∀ s : ℂ,
        (P β).epsilon a c hc s * q.epsilon a c hc (1 - s) =
          (A.V β).val.determinantCharacter (-1)
    obtain ⟨Q, fix, hQ⟩ := complete_negatives A.dual P ok
      (fun β h => archimedeanDual.1 (P β) (A.opposite β h).some)
    refine ⟨Q, fix, fun β h => (hQ β h).1, fun a c hc hs => ?_⟩
    apply A.scalar_of_local _ _ _ href (fun _ _ => rfl) (fun _ => complex_laws)
    intro β h
    have he := (hQ β h).2 a c hc hs (1/2)
    rw [show (1 : ℂ) - 1/2 = 1/2 by ring, ← keep_positive A.dual P Q fix β h] at he
    exact he
  · intro A P root even href
    let ok (β : I) (q : RealPresentation (A.V (-β))) : Prop :=
      q.blocks = (P β).blocks.map dualRealBlock ∧
      ∀ (a : ℝˣ) (c : NNReal) (hc : 0 < c), (c : ℝ) ^ 2 = |(a : ℝ)| → ∀ s : ℂ,
        (P β).epsilon a c hc s * q.epsilon a c hc (1 - s) =
          (A.V β).val.determinantCharacter RealWeil.j
    obtain ⟨Q, fix, hQ⟩ := complete_negatives A.dual P ok
      (fun β h => archimedeanDual.2 (P β) (A.opposite β h).some)
    refine ⟨Q, fix, fun β h => (hQ β h).1, fun a c hc hs => ?_⟩
    refine A.scalar_of_local _ _ ?_ ?_ ?_ (fun b => real_laws a c hc (root b))
    · intro β h
      have he := (hQ β h).2 a c hc hs (1/2)
      rw [show (1 : ℂ) - 1/2 = 1/2 by ring, ← keep_positive A.dual P Q fix β h] at he
      exact he
    · obtain ⟨piece, rows, cols⟩ := href
      refine ⟨piece, rows, fun b h => ?_⟩
      rw [← cols b h]
      dsimp only
      cases root b <;> rfl
    · intro b h
      rw [even b h]

end Langlands.Endoscopy.GenericIntertwining
