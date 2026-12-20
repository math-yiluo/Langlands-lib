import Langlands.Endoscopy.CoTempered.MixedSequence
import Langlands.Representation.Classification.SpehPairHeadCount
import Langlands.Representation.Classification.SegmentHeadProductFiniteness
import Langlands.Representation.Classification.OrderedMultisegmentHeadExistenceProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Scalar endomorphisms of quotients of standard modules for GL -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedTransition
open _root_.CategoryTheory Langlands.Classification Langlands.Classification.SpehPair
universe u v
set_option maxHeartbeats 1200000

section Head
variable {G : Type u} [Group G] [TopologicalSpace G]
    {M L I P : SmoothRep.{0,u,v} ℂ G}

/-- The head of a cover with multiplicity one detects endomorphisms of each
finite-length quotient of that cover. -/
private theorem zero_of_head (head : IsIrreducibleHead M.representation L.representation)
    (one : ∀ S : SmoothRep.{0,u,v} ℂ G, S.IsIrreducible → ∀ r : M ⟶ S,
      Function.Surjective (SmoothRep.hom r) → ¬ SmoothRep.IsSubquotient S (SmoothRep.kernel r))
    (p : M ⟶ I) (hp : Function.Surjective (SmoothRep.hom p)) (hI : I.HasFiniteLength)
    (q : I ⟶ P) (hq : Function.Surjective (SmoothRep.hom q)) (hP : P.IsIrreducible)
    (f : I.representation.IntertwiningMap I.representation)
    (hk : ∀ x, SmoothRep.hom q (f x) = 0) : f = 0 := by
  by_contra h
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h0
    exact h (Representation.IntertwiningMap.ext (LinearMap.ext h0))
  let J := SmoothRep.subrepresentation I f.range
  let j : J ⟶ I := SmoothRep.subtype I f.range
  have hj : Function.Injective (SmoothRep.hom j) := SmoothRep.subtype_injective _ _
  have : Nontrivial J := ⟨⟨⟨f x, ⟨x,rfl⟩⟩,0, fun e => hx (congrArg Subtype.val e)⟩⟩
  have hJ := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective j hj hI
  obtain ⟨S,hS,r,hr⟩ := SegmentHeadSupport.exists_irreducible_quotient hJ
  let t : I ⟶ J := SmoothRep.ofHom {
    toLinearMap := f.toLinearMap.rangeRestrict
    isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext (f.isIntertwining _ _ g x) }
  have ht : Function.Surjective (SmoothRep.hom t) := LinearMap.surjective_rangeRestrict _
  obtain ⟨eP⟩ := head.nonempty_equiv_of_quotient_of_surjective (SmoothRep.hom p) hp hP
    (SmoothRep.hom q) hq
  obtain ⟨eS⟩ := head.nonempty_equiv_of_quotient_of_surjective (SmoothRep.hom p) hp hS
    (SmoothRep.hom (t ≫ r)) (hr.comp ht)
  apply one P hP (p ≫ q) (hq.comp hp)
  apply SmoothRep.IsSubquotient.of_iso_left (SmoothRep.mkIso (eS.trans eP.symm))
  apply SegmentHeadSupport.isSubquotient_trans (B := J)
  · exact SmoothRep.isSubquotient_iff_exists.mpr ⟨J, 𝟙 J, r, Function.injective_id,hr⟩
  apply isSubquotient_kernel_comp p hp q j hj
  rintro ⟨_,x,rfl⟩
  exact hk x

private theorem scalar_on_head (head : IsIrreducibleHead M.representation L.representation)
    (p : M ⟶ I) (hp : Function.Surjective (SmoothRep.hom p))
    (q : I ⟶ P) (hq : Function.Surjective (SmoothRep.hom q)) (hP : P.IsIrreducible)
    (had : IsAdmissible P.representation) (f : I.representation.IntertwiningMap I.representation) :
    ∃ c : ℂ, ∀ x, SmoothRep.hom q (f x) = c • SmoothRep.hom q x := by
  let r := SmoothRep.hom q
  let t := r.comp f
  let : P.representation.IsIrreducible := hP
  rcases Representation.IsIrreducible.surjective_or_eq_zero t with ht|ht
  case inr =>
    refine ⟨0, fun x => ?_⟩
    rw [zero_smul]
    exact congrArg (fun u : I.representation.IntertwiningMap P.representation => u x) ht
  obtain ⟨_,_,_,hh⟩ := head
  have he : (r.comp (SmoothRep.hom p)).toLinearMap.ker =
      (t.comp (SmoothRep.hom p)).toLinearMap.ker :=
    (hh _ P.representation hP _ (hq.comp hp)).trans (hh _ P.representation hP _ (ht.comp hp)).symm
  have factor (x y : I) (h : r x = r y) : t x = t y := by
    obtain ⟨v,hv⟩ := hp (x-y)
    have hk : v ∈ (r.comp (SmoothRep.hom p)).toLinearMap.ker := by
      change r (SmoothRep.hom p v) = 0
      rw [hv, map_sub, h, sub_self]
    rw [he] at hk
    change t (SmoothRep.hom p v) = 0 at hk
    rwa [hv, map_sub, sub_eq_zero] at hk
  obtain ⟨s,hs⟩ := r.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hs' (x : P) : r (s x) = x := LinearMap.congr_fun hs x
  let a : P.representation.IntertwiningMap P.representation :=
    ⟨t.toLinearMap.comp s, fun g => LinearMap.ext fun x => by
      change t (s (P.representation g x)) = P.representation g (t (s x))
      rw [← t.isIntertwining _ _]
      apply factor
      rw [r.isIntertwining _ _,hs',hs']⟩
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism P.representation had hP a
  refine ⟨c, fun x => (factor x (s (r x)) (hs' _).symm).trans ?_⟩
  exact congrArg (fun u : P.representation.IntertwiningMap P.representation => u (r x)) hc

/-- A finite-length quotient of a cover with a simple head of multiplicity one
has scalar endomorphisms when irreducibles are admissible. -/
theorem scalarEnd_of_cover (head : IsIrreducibleHead M.representation L.representation)
    (one : ∀ S : SmoothRep.{0,u,v} ℂ G, S.IsIrreducible → ∀ r : M ⟶ S,
      Function.Surjective (SmoothRep.hom r) → ¬ SmoothRep.IsSubquotient S (SmoothRep.kernel r))
    (p : M ⟶ I) (hp : Function.Surjective (SmoothRep.hom p)) (hI : I.HasFiniteLength)
    (ad : ∀ P : SmoothRep.{0,u,v} ℂ G, P.IsIrreducible → IsAdmissible P.representation) :
    ScalarEnd I.representation := by
  intro f
  cases subsingleton_or_nontrivial I with
  | inl h =>
    exact ⟨0, Representation.IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  | inr h =>
    obtain ⟨P,hP,q,hq⟩ := SegmentHeadSupport.exists_irreducible_quotient hI
    obtain ⟨c,hc⟩ := scalar_on_head head p hp q hq hP (ad P hP) f
    refine ⟨c,sub_eq_zero.mp (zero_of_head head one p hp hI q hq hP _ ?_)⟩
    intro x
    change SmoothRep.hom q (f x - c • x) = 0
    rw [map_sub,map_smul,hc,sub_self]
end Head

/-- All smooth quotients of a GL standard module of positive rank have only
scalar endomorphisms. The quotient may be reducible. -/
theorem scalarEnd_of_standardQuotient {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {T : F.TopologicalData} {n : ℕ} (hn : 0 < n) {a : T.Multisegment.{max u v,u}}
    {I : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)}
    (h : IsStandardQuotient a I) : letI := T.topology; ScalarEnd I.representation := by
  let := T.topology
  obtain ⟨D,hDo,hDh,_,q,hq⟩ := h
  obtain ⟨E,hEo,hEh,hEm,hE1⟩ := exists_merged_headOccursOnce hn D hDh
  obtain ⟨iso⟩ := orderedSegmentHeadProductIndependence.{u,v} F T n E D hEo hDo hEh hDh hEm
  obtain ⟨L,-,-,hL⟩ := orderedMultisegmentHeadExistence.{u,v} F T n E hEo hEh
  have hI : I.HasFiniteLength := IsFiniteLength.of_surjective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom q))
    (hDh.hasFiniteLength hn) hq
  refine scalarEnd_of_cover hL hE1 (iso.hom ≫ q) (hq.comp (SmoothRep.equivOfIso iso).surjective)
    hI (fun P hP => ?_)
  exact glFiniteLengthAdmissibility F T n P (SmoothRep.hasFiniteLength_of_isIrreducible hP)

/-- The extension attached to any short exact sequence with simple ends whose
middle representation is a quotient of a GL standard module. -/
def standardExtension {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {T : F.TopologicalData} {n : ℕ} (hn : 0 < n) {a : T.Multisegment.{max u v,u}}
    {X I Z : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)}
    (h : IsStandardQuotient a I) : letI := T.topology
    ∀ (i : X.representation.IntertwiningMap I.representation)
      (q : I.representation.IntertwiningMap Z.representation),
      Function.Injective i → i.toLinearMap.range = q.toLinearMap.ker → Function.Surjective q →
      X.IsIrreducible → Z.IsIrreducible →
      Extension X.representation I.representation Z.representation :=
  letI := T.topology
  fun i q hi he hq hX hZ =>
    extensionOfScalarEnd i q ⟨hi,he,hq⟩ hX hZ (scalarEnd_of_standardQuotient hn h)

end Langlands.Endoscopy.CoTempered.MixedTransition
