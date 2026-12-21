import Langlands.Endoscopy.Global.PlaceTests
import Langlands.Endoscopy.Global.JointMatching
import Langlands.Endoscopy.Global.MatchingTensor

/-! # Assembly of finite and archimedean transfer rows -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer Langlands.RestrictedTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {A B : PlaceTests F}

/-- All the local matching data on fixed source and target tests. -/
structure PlaceMatching (a : A.Source) (b : B.Target) where
  locus : ∀ v, LocalLocus (A v) (B v)
  factors : ∀ v, (locus v).Factors
  classes : ∀ v q, (locus v).Classes q

namespace PlaceMatching

variable {a : A.Source} {b : B.Target} (M : PlaceMatching a b)

abbrev localMatrix (v : Place F) :=
  LocalLocus.matching (M.factors v) (a.atPlace v) (b.atPlace v) (M.classes v)

abbrev jointMatrix := InfiniteData.matching (A := A.infinite) (B := B.infinite)
  (L := fun w => M.locus (.inl w)) (a := fun w => a.atPlace (.inl w))
  (fun w => M.factors (.inl w)) a.joint (fun w => b.atPlace (.inl w)) b.joint
  (fun w => M.classes (.inl w))

/-- One matrix for the whole product at infinity, and the ordinary matrices elsewhere. -/
def family : MatchingFamily a.family b.family where
  atPlace
    | none => M.jointMatrix
    | some p => M.localMatrix (.inr p)

/-- Classical orbital matching at a single place. -/
abbrev LocalMatch (v : Place F) :=
  LocalLocus.ClassicalMatch (M.factors v) (a.atPlace v) (b.atPlace v) (M.classes v)

/-- Classical orbital matching on the joint archimedean space. -/
abbrev JointMatch := InfiniteData.ClassicalMatch (A := A.infinite) (B := B.infinite)
  (L := fun w => M.locus (.inl w)) (a := fun w => a.atPlace (.inl w))
  (fun w => M.factors (.inl w)) a.joint (fun w => b.atPlace (.inl w)) b.joint
  (fun w => M.classes (.inl w))

theorem localMatch_iff (v : Place F) (f : (A v).Test) (g : (B v).Test) :
    M.LocalMatch v f g ↔ ∀ q : (M.locus v).regular,
      (b.atPlace v).orbital q.val g = (M.localMatrix v).row q f :=
  LocalLocus.classicalMatch_iff _ _ _ _ _ _

theorem jointMatch_iff (f : A.infinite.Test) (g : B.infinite.Test) :
    M.JointMatch f g ↔ M.family.MatchesLocal none f g :=
  InfiniteData.classicalMatch_iff (A := A.infinite) (B := B.infinite)
    (L := fun w => M.locus (.inl w)) (a := fun w => a.atPlace (.inl w))
    (fun w => M.factors (.inl w)) a.joint (fun w => b.atPlace (.inl w)) b.joint
    (fun w => M.classes (.inl w)) f g

theorem finiteMatch_iff (p : FinitePlace F) (f : (A (.inr p)).Test) (g : (B (.inr p)).Test) :
    M.LocalMatch (.inr p) f g ↔ M.family.MatchesLocal (some p) f g :=
  M.localMatch_iff (.inr p) f g

/-- Local equations on an archimedean product of individual tests. -/
theorem jointMatch_pure {f : ∀ v, (A v).Test} {g : ∀ v, (B v).Test}
    (e : ∀ w, M.LocalMatch (.inl w) (f (.inl w)) (g (.inl w))) :
    M.family.MatchesLocal none (PlaceTests.pure f none) (PlaceTests.pure g none) :=
  InfiniteData.matches_pure (A := A.infinite) (B := B.infinite)
    (L := fun w => M.locus (.inl w)) (a := fun w => a.atPlace (.inl w))
    (fun w => M.factors (.inl w)) a.joint (fun w => b.atPlace (.inl w)) b.joint
    (fun w => M.classes (.inl w)) (f := fun w => f (.inl w)) (g := fun w => g (.inl w))
    (fun w => (M.localMatch_iff _ _ _).mp (e w))

/-- Matching at every place in the finite set gives matching of the product tests. -/
theorem matchesAt_pure {V : Finset (Place F)} (hV : ∀ w, Sum.inl w ∈ V)
    {f : ∀ v, (A v).Test} {g : ∀ v, (B v).Test}
    (e : ∀ v ∈ V, M.LocalMatch v (f v) (g v)) :
    M.family.MatchesAt (blocks V) (PlaceTests.pureAt V f) (PlaceTests.pureAt V g) := by
  refine M.family.matchesAt_tprod (x := fun i => PlaceTests.pure f i.val)
    (y := fun i => PlaceTests.pure g i.val) ?_
  rintro ⟨_ | p, hp⟩
  · exact M.jointMatch_pure (f := f) (g := g) fun w => e _ (hV w)
  · exact (M.finiteMatch_iff p _ _).mp (e _ ((some_mem_blocks V p).mp hp))

/-- The local transfer and determination inputs. The archimedean input concerns all
joint smooth tests, including tests beyond the algebraic tensor product. -/
structure LocalTransfer : Prop where
  finite : ∀ (p : FinitePlace F) (f : (A (.inr p)).Test), ∃ g, M.LocalMatch (.inr p) f g
  joint : ∀ f, ∃ g, M.JointMatch f g
  finiteDetermines : ∀ p : FinitePlace F, (M.localMatrix (.inr p)).Determines
  jointDetermines : M.jointMatrix.Determines

/-- Unit transfer in the classical normalization, at the chosen hyperspecial levels. -/
def FundamentalLemma (M : PlaceMatching a b) (E : Finset (Place F)) : Prop :=
  ∀ p, Sum.inr p ∉ E → ∀ f g, (A (.inr p)).IsUnitTest f → (B (.inr p)).IsUnitTest g →
    M.LocalMatch (.inr p) f g

/-- Assembly into transfer on orbital quotients. The unit test used for each transition
is constructed from the specified central character and hyperspecial level. -/
theorem inputs {E : Finset (Place F)} (ha : a.GoodOutside E) (hb : b.GoodOutside E)
    (t : M.LocalTransfer) (u : M.FundamentalLemma E) : M.family.Inputs (blocks E) where
  existsMatches := by
    rintro (_ | p) f
    · obtain ⟨g, hg⟩ := t.joint f
      exact ⟨g, (M.jointMatch_iff _ _).mp hg⟩
    · obtain ⟨g, hg⟩ := t.finite p f
      exact ⟨g, (M.finiteMatch_iff p _ _).mp hg⟩
  determines := by
    rintro (_ | p)
    · exact t.jointDetermines
    · exact t.finiteDetermines p
  unit := by
    rintro (_ | p) hp
    · exact (hp (none_mem_blocks E)).elim
    · have he := mt (some_mem_blocks E p).mpr hp
      exact (M.finiteMatch_iff p _ _).mp
        (u p he _ _ (A.unit_spec (ha p he).1) (B.unit_spec (hb p he).1))

end PlaceMatching
end Langlands.Endoscopy.Global
