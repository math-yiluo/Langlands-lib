import Langlands.Representation.Homological.SupportedDualRay
import Langlands.Representation.Aubert.General.FiniteLengthAction
import Langlands.Representation.Smooth.RenardCentralCharacterProof
import Langlands.Cohomology.RightDerivedFunctorShift

/-! # A degree shift for supported smooth duals along a central direction -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Cohomology
universe u v

namespace Langlands.SmoothRep.SupportCondition

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]

private theorem kills_simple (z : Subgroup.center G) (X : SmoothRep.{0,u,v} ℂ G)
    (h : X.IsIrreducible) : ∃ c : ℂ, c ≠ 0 ∧ (centralDiff z c).app X = 0 := by
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u,v,v} G (Subgroup.center G) le_rfl).1
    X X.representation X.isSmooth h
  refine ⟨(χ z : ℂ)⁻¹, inv_ne_zero (χ z).ne_zero, ?_⟩
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun (x : X) => ?_)
  change hom ((centralDiff z (χ z : ℂ)⁻¹).app X) x = 0
  rw [diff_apply, hχ, smul_smul, inv_mul_cancel₀ (χ z).ne_zero, one_smul, sub_self]

variable {S T : SupportCondition G} {z : Subgroup.center G}
  (hs : S.Ray z) (ht : T.Ray ((z⁻¹ : Subgroup.center G) : G))

include hs ht in
/-- On each finite-length input, a natural endomorphism of the identity
kills the input and becomes invertible under the middle functor. -/
theorem Ray.annihilator (X : SmoothRep.{0,u,v} ℂ G) (hX : X.HasFiniteLength) :
    ∃ a : 𝟭 (SmoothRep.{0,u,v} ℂ G) ⟶ 𝟭 _, a.app X = 0 ∧
      ∀ Y, IsIso ((Cover.middle S T).map (a.app Y).op) := by
  let R (a : 𝟭 (SmoothRep.{0,u,v} ℂ G) ⟶ 𝟭 _) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule X.representation X.representation
      (hom (a.app X))).range
  let F := Cover.middle.{u,v} S T
  let P (a : 𝟭 (SmoothRep.{0,u,v} ℂ G) ⟶ 𝟭 _) := ∀ Y, IsIso (F.map (a.app Y).op)
  let L := {M | ∃ a, P a ∧ R a = M}
  have hL : L.Nonempty := by
    refine ⟨_, 𝟙 _, fun Y => ?_, rfl⟩
    simp
    infer_instance
  have : IsArtinian (MonoidAlgebra ℂ G) X.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hX).2
  obtain ⟨_, ⟨a, ha, rfl⟩, hmin⟩ := wellFounded_lt.has_min L hL
  refine ⟨a, ?_, ha⟩
  let f : X ⟶ X := a.app X
  let A := SmoothRep.image f
  rcases subsingleton_or_nontrivial A with hA | hA
  · apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun (x : X) => ?_)
    exact congrArg (hom (imageι f)) (hA.elim (⟨hom f x, x, rfl⟩ : A) 0)
  have hlen : A.HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (imageι f)
      (subtype_injective X (hom f).range) hX
  obtain ⟨C, hC, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hlen
  obtain ⟨c, hc, he⟩ := kills_simple z C hC
  let b := centralDiff.{u,v} z c
  have hb : P (a ≫ b) := by
    intro Y
    have := ha Y
    have hby : IsIso (F.map (b.app Y).op) := hs.middle_isIso c ht hc Y
    rw [NatTrans.comp_app, op_comp, F.map_comp]
    infer_instance
  let i : A ⟶ X := imageι f
  let lift (x : X) : A := ⟨hom f x, x, rfl⟩
  have hcomp (x : X) : hom ((a ≫ b).app X) x = hom i (hom (b.app A) (lift x)) :=
    congrArg (fun t : A ⟶ X => hom t (lift x)) (b.naturality i)
  have hle : R (a ≫ b) ≤ R a := by
    rintro _ ⟨x, rfl⟩
    change hom ((a ≫ b).app X) x ∈ (hom f).range
    rw [hcomp]
    exact (hom (b.app A) (lift x)).property
  have hr : R a ≤ R (a ≫ b) := by
    by_contra hn
    exact hmin _ ⟨_, hb, rfl⟩ (lt_of_le_not_ge hle hn)
  have hsur : Function.Surjective (hom (b.app A)) := by
    intro y
    have hy : y.val ∈ R a := y.property
    obtain ⟨x, hx⟩ := hr hy
    exact ⟨lift x, Subtype.ext ((hcomp x).symm.trans hx)⟩
  have hkill : b.app A ≫ q = 0 := by
    refine (b.naturality q).symm.trans ?_
    rw [show b.app C = 0 from he, comp_zero]
  have hc0 (y : C) : y = 0 := by
    obtain ⟨p, rfl⟩ := hq y
    obtain ⟨w, rfl⟩ := hsur p
    exact congrArg (fun t : A ⟶ C => hom t w) hkill
  let := hC
  have : Nontrivial C := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) C.representation.asModule
  obtain ⟨y, hy⟩ := exists_ne (0 : C)
  exact (hy (hc0 y)).elim

include hs ht in
/-- Every right derived functor of the two one-sided terms vanishes on
finite length. This uses projective resolutions in the full smooth category. -/
theorem Ray.middle_isZero (X : SmoothRep.{0,u,max u v} ℂ G) (hX : X.HasFiniteLength) (n : ℕ) :
    IsZero (((Cover.middle S T).rightDerived n).obj (op X)) := by
  obtain ⟨a, ha, h⟩ := hs.annihilator ht X hX
  refine isZero_rightDerived_of_annihilator (Cover.middle S T) (NatTrans.op a)
    (fun I _ => h I.unop) (op X) ?_ n
  change (a.app X).op = 0
  rw [ha, op_zero]

variable {W U : SupportCondition G}
  (H : ∀ s, W.Small s ↔ S.Small s ∧ T.Small s)

include hs ht H in
/-- In degree zero, imposing both bounds gives zero on finite length. -/
theorem Ray.isZero_zero (X : SmoothRep.{0,u,max u v} ℂ G) (hX : X.HasFiniteLength) :
    IsZero ((W.dual.rightDerived 0).obj (op X)) :=
  RightDerivedShift.isZero_zero (Cover.diagonal H) (op X) (hs.middle_isZero ht X hX 0)
    (fun I _ => Cover.diagonal_mono H I)

/-- Relaxing a two-sided support bound to the whole covered direction
lowers the degree by one, naturally on finite length. -/
def Cover.shiftIso (D : Cover S T U) (H : ∀ s, W.Small s ↔ S.Small s ∧ T.Small s)
    (hs : S.Ray z) (ht : T.Ray ((z⁻¹ : Subgroup.center G) : G)) (n : ℕ) :
    (finiteLengthProperty.{u,max u v} G).ι.op ⋙ W.dual.rightDerived (n + 1) ≅
      (finiteLengthProperty.{u,max u v} G).ι.op ⋙ U.dual.rightDerived n :=
  (RightDerivedShift.iso (Cover.diagonal H) D.difference (D.zero H)
    (fun I _ => D.shortExact I.unop H) (finiteLengthProperty.{u,max u v} G).ι.op n
    (fun X => hs.middle_isZero ht X.unop.obj X.unop.property n)
    (fun X => hs.middle_isZero ht X.unop.obj X.unop.property (n+1))).symm

end Langlands.SmoothRep.SupportCondition
