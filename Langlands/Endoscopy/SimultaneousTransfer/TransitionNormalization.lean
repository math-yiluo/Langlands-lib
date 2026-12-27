import Langlands.Endoscopy.SimultaneousTransfer.TransitionPairing
import Langlands.Endoscopy.SimultaneousTransfer.TransitionCharacter
import Langlands.Endoscopy.SimultaneousTransfer.NormAuxiliaryRegular

/-! # Normalization of changes of auxiliary data from comparison of cycles -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F]
  {G H J K V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {N : NormData α θ} {n : NormData α σ}
  {I : ChartIso θ σ}

namespace TransitionCharacter

/-- Correspondence of matching pairs with a specified permutation of the source. -/
def Carries (I : ChartIso θ σ) (k : Equiv.Perm (rationalPoints G))
    (x : N.Pairs E) (y : n.Pairs B) : Prop :=
  I.paired E B x.val.1 y.val.1 ∧ k x.val.2 = y.val.2

variable {k : Equiv.Perm (rationalPoints G)}

theorem Carries.lift {x : N.Pairs E} {y : n.Pairs B} (h : Carries I k x y) :
    (x.val.1.val, y.val.1.val) ∈ I.fiber E B := h.1.1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]
  {D : Source α} {S : Stable E} {T : Stable B}

/-- Comparison data for the character of the simultaneous translation group.
The displacement is determined by the two pairs of lifts. -/
structure Compares (U : TransitionCharacter S T I) (A : Factors N D S) (a : Factors n D T)
    (k : Equiv.Perm (rationalPoints G)) : Prop where
  roots : ∀ x y, Carries I k x y → (A.relative.roots x).Identified (a.relative.roots y)
  cycles : ∀ x y (h : Carries I k x y) r z (h' : Carries I k r z),
    Nonempty (TransitionPairing.Comparison (A.relative.cycles x r) (a.relative.cycles y z)
      U.χ (ChartIso.displacement h.lift h'.lift))

variable {U : TransitionCharacter S T I} {A : Factors N D S} {a : Factors n D T}

theorem Compares.ratio (h : U.Compares A a k) (o : I.fiber E B) (c : ℂˣ)
    (x y) (xy : Carries I k x y) (r z) (rz : Carries I k r z) :
    a.relative.relative y z = (U.transition o c).weight x.val.1.val y.val.1.val *
      ((U.transition o c).weight r.val.1.val z.val.1.val)⁻¹ * A.relative.relative x r := by
  obtain ⟨M⟩ := h.cycles x y xy r z rz
  rw [U.ratio o c xy.lift rz.lift]
  exact TransitionPairing.relative (h.roots x y xy) (h.roots r z rz) M

omit [CharZero F] in
/-- Choose the value of the multiplier on one simultaneous lift. A scalar
on the source side accommodates the normalizer action. -/
theorem exists_anchor (U : TransitionCharacter S T I) (A : Factors N D S) (a : Factors n D T)
    (k : Equiv.Perm (rationalPoints G)) (t : ℂˣ) :
    ∃ (o : I.fiber E B) (c : ℂˣ),
      (∃ x y, Carries (N := N) (n := n) (E := E) (B := B) I k x y) →
      ∃ x y, Carries I k x y ∧
        a.Δ y = (U.transition o c).weight x.val.1.val y.val.1.val * t * A.Δ x := by
  by_cases h : ∃ x y, Carries (N := N) (n := n) (E := E) (B := B) I k x y
  · obtain ⟨x, y, xy⟩ := h
    let o : I.fiber E B := ⟨_, xy.lift⟩
    let c := a.Δ y * (t * A.Δ x)⁻¹
    refine ⟨o, c, fun _ => ⟨x, y, xy, ?_⟩⟩
    change a.Δ y = U.weight o c o.val.1 o.val.2 * t * A.Δ x
    rw [U.weight_origin, mul_assoc]
    exact (inv_mul_cancel_right _ _).symm
  · obtain ⟨p, hp⟩ := I.fiber_nonempty E B
    exact ⟨⟨p, hp⟩, 1, fun e => False.elim (h e)⟩

omit [CharZero F] in
/-- Agreement with the same factor formula on one pair determines the
multiplier on the entire space of simultaneous lifts. -/
theorem unique_of_factor {o o' : I.fiber E B} {c c' t : ℂˣ}
    {x : N.Pairs E} {y : n.Pairs B} (xy : Carries I k x y)
    (h : a.Δ y = (U.transition o c).weight x.val.1.val y.val.1.val * t * A.Δ x)
    (h' : a.Δ y = (U.transition o' c').weight x.val.1.val y.val.1.val * t * A.Δ x)
    {p : rationalPoints J} {q : rationalPoints V} (hp : (p, q) ∈ I.fiber E B) :
    (U.transition o c).weight p q = (U.transition o' c').weight p q := by
  have he : U.weight o c x.val.1.val y.val.1.val = U.weight o' c' x.val.1.val y.val.1.val :=
    mul_right_cancel (mul_right_cancel (h.symm.trans h'))
  change U.weight o c p q = U.weight o' c' p q
  rw [U.weight_mul o c hp xy.lift, U.weight_mul o' c' hp xy.lift, he]

/-- Change of auxiliary data at fixed source. -/
theorem Compares.normalization (h : U.Compares A a 1)
    (align : (ChartIso.refl α).Aligns I N n) :
    ∃ (o : I.fiber E B) (c : ℂˣ), Transition.Normalization A a (U.transition o c) I := by
  obtain ⟨o, c, anchor⟩ := U.exists_anchor A a 1 1
  refine ⟨o, c, Transition.normalization_of_aligned align (h.ratio o c) ?_⟩
  intro e
  obtain ⟨x, y, xy, eq⟩ := anchor e
  exact ⟨x, y, xy, by rwa [mul_one] at eq⟩

section Normalizer
variable {X M : SourceSpace F} {L : SourceLevi X M} {g : L.rationalNormalizer}
  {N₀ : NormData X.α θ} {n₀ : NormData M.α σ} {W : AuxiliaryLevi E B}
  {I₀ : ChartIso σ σ} {U₀ : TransitionCharacter T T I₀} {a₀ : Factors n₀ M.D T}

local notation "perm" => ChartIso.mapEquiv (L.normalizerIso g)

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] in
/-- Normalizer action, with the inverse character for left conjugation. -/
theorem Compares.pairAction (h : U₀.Compares a₀ a₀ perm)
    (f : LeviMatching.Forward L.L W.down N₀ n₀) (align : (L.normalizerIso g).Aligns I₀ n₀ n₀) :
    ∃ (o : I₀.fiber B B) (c : ℂˣ), LeviMatching.PairAction L.L W (N := N₀) (D := X.D)
      a₀ (U₀.transition o c) I₀ g.val perm := by
  obtain ⟨o, c, anchor⟩ := U₀.exists_anchor a₀ a₀ perm (X.D.ω g.val)⁻¹
  exact ⟨o, c, LeviMatching.pairAction_of_aligned_normalizer f align (h.ratio o c) anchor⟩

end Normalizer
end TransitionCharacter
end Langlands.Endoscopy.SimultaneousTransfer
