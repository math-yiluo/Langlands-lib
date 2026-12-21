import Langlands.Endoscopy.SimultaneousTransfer.RegularLifting

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T) (laws : DescentLaws.{u})

/-- Local source domain and regular part with continuous representatives
through each class in the chosen set of parameters. -/
structure RegularRegion where
  domain : Set (rationalPoints Z.X.G)
  regular : Set (rationalPoints Z.X.G)
  inside : regular ⊆ domain
  isOpen : IsOpen regular
  avoids : ∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
    (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ∉ regular
  parameters : Set T
  sections : ∀ a ∈ parameters, Nonempty (RegularSections laws C a regular)

namespace RegularRegion
variable {C laws} (P : RegularRegion C laws)

def source : Submodule ℂ Z.X.tests.Q :=
  (Z.diagram laws).cuspidal ⊓ (SchwartzBruhat.supportedIn P.domain).map Z.X.tests.classOf

theorem cusp : P.source ≤ (Z.diagram laws).cuspidal := inf_le_left

theorem of_regular (f : SchwartzBruhat (rationalPoints Z.X.G))
    (hf : Function.support f ⊆ P.regular) : Z.X.tests.classOf f ∈ P.source := by
  refine ⟨?_, f, fun x hx => P.inside (hf hx), rfl⟩
  apply (Z.cuspidal_iff laws _).mpr
  intro p q
  let i := (Z.sourceLevi p).L.ambient q
  have hz : weightedOrbit (rationalTwist Z.X.α) i.val (Z.X.D.le i) Z.X.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext t
      induction t using Quotient.inductionOn with
      | _ g =>
        rw [descend_mk]
        have he : f ((rationalTwist Z.X.α).conj g i.val) = 0 :=
          not_ne_iff.mp fun h => P.avoids p q g (hf h)
        rw [he, mul_zero]
        rfl
    · rfl
  change sqrtDiscriminant Z.X.α i.val •
    (∫ t, weightedOrbit (rationalTwist Z.X.α) i.val (Z.X.D.le i) Z.X.D.ω f t ∂(Z.X.D.neutral i).ν) = 0
  simp [hz]

/-- Compact support in the regular parameters, imposed on the auxiliary
functions themselves before taking stable quotients. -/
def tests (e : Z.Ell) : Submodule ℂ (Z.upper e).tests.Test where
  carrier := {f : (Z.upper e).E.testSpace (Z.upper e).S.χ | ∃ K : Set T,
    IsCompact K ∧ K ⊆ P.parameters ∧ ∀ x, f.val x ≠ 0 → C.target e ((Z.upper e).E.project x) ∈ K}
  zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, fun _ h => absurd rfl h⟩
  add_mem' := by
    rintro f g ⟨K, hK, sK, hf⟩ ⟨L, hL, sL, hg⟩
    refine ⟨K ∪ L, hK.union hL, Set.union_subset sK sL, fun x hx => ?_⟩
    by_cases h : f.val x = 0
    · right
      apply hg
      intro h'
      exact hx (show f.val x + g.val x = 0 by rw [h, h', add_zero])
    · exact Or.inl (hf x h)
  smul_mem' := by
    rintro a f ⟨K, hK, sK, hf⟩
    exact ⟨K, hK, sK, fun x hx => hf x (right_ne_zero_of_mul hx)⟩

def elliptic : Submodule ℂ (Z.diagram laws).Elliptic :=
  Submodule.pi Set.univ fun e => (Z.diagram laws).fixed (Z.top e) ⊓
    (P.tests e).map (Z.upper e).tests.classOf

theorem fixed (y : (Z.diagram laws).Elliptic) (hy : y ∈ P.elliptic) : Z.topFixed laws y :=
  fun e => (hy e (Set.mem_univ _)).1

theorem support (y : (Z.diagram laws).Elliptic) (hy : y ∈ P.elliptic) :
    C.regularSupport P.regular laws y := by
  have localSupport (e : Z.Ell) : ∃ K : Set T, IsCompact K ∧ K ⊆ P.parameters ∧
      ∀ p : Regular (Z.upper e).φ, (Z.upper e).tests.eval p (y e) ≠ 0 →
        C.target e ((Z.upper e).E.project p.val) ∈ K := by
    let Y := Z.upper e
    obtain ⟨f, ⟨K, hk, hs, hf⟩, eq⟩ := (hy e (Set.mem_univ _)).2
    change Y.E.testSpace Y.S.χ at f
    refine ⟨K, hk, hs, fun p ne => ?_⟩
    by_contra hn
    apply ne
    rw [← eq]
    change (∑ q ∈ (Y.S.representatives p).reps, Y.S.normalized Y.s q) f = 0
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro q hq
    have hz : Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) f = 0 := by
      funext t
      induction t using Quotient.inductionOn with
      | _ g =>
        change f.val (Y.S.action.act g q.val) = 0
        by_contra h
        apply hn
        rw [← C.stable e p q ((Y.S.representatives p).stable q hq) g, ← Y.S.action.projects]
        exact hf _ h
    change sqrtDiscriminant Y.θ (Y.E.project q.val) •
      (∫ t, Y.E.restriction Y.S.χ Y.S.action q (Y.S.projection q) f t ∂(Y.S.measures q).ν) = 0
    simp [hz]
  choose K hc hs hn using localSupport
  refine ⟨⋃ e, K e, isCompact_iUnion hc, ?_, ?_⟩
  · exact fun j h => Set.mem_iUnion.mpr ⟨j.1, hn j.1 j.2.val h⟩
  · exact fun a ha => P.sections a (Set.iUnion_subset hs ha)

theorem regularTransfer [T2Space T] [ZeroDimensionalSpace T] {R : RowLaws.{u}}
    (P : RegularRegion C R.toDescentLaws) (I : RegularLaws.{u}) (compat : Z.Compatible)
    (top : Z.TopExists) : ∀ y ∈ P.elliptic, ∃ x : P.source, Z.transfer R.toDescentLaws top x.val = y := by
  exact C.regularTransfer P.regular R I compat top P.isOpen P.source P.of_regular
    P.elliptic P.fixed P.support

end RegularRegion
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
