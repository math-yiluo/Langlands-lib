import Langlands.Stabilization.Geometric.UnipotentIdentityFamily
import Langlands.Global.GlobalPlaceTopologyFacts

/-! Simultaneous coefficient comparison using only the identity return. -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {V : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

/-- A single added place for several original cases, with a further
finite list of places to avoid. -/
structure CommonReturn (B : Finset (CoefficientCase.{u,v,w,r} F)) (bad : Finset (FinitePlace F)) where
  q : FinitePlace F
  outside : q ∉ bad
  data : ∀ A ∈ B, A.IdentityReturn q

variable {H : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{u,v,w,r,u}}
    {hf : UnipotentFactorizationStatement.{u,v,w,r,u}}
    {hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}}
    {hi : UnipotentInductionStatement.{u,v,w,r}}
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (ht : TransferRowsStatement.{u}) (hc : ConjugacyMeasureStatement.{u})
    (hb : UnipotentBoundedStatement.{u}) (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hlb : UnipotentLabelEquivalenceStatement.{u}) (hcl : UnipotentClassStatement.{u})
    (hz : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hj : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})
    (hcoord : UnipotentMeasureCoordinatesStatement.{u,v,w,r,u})

section

variable {D : H.IdentityFamily hl hf hr V} (U : D.HasClasses hi)

include U hrec ht hc hb hm hlb hcl hz hj hint hcoord in
theorem HasClasses.commonReturn (B : Finset (CoefficientCase.{u,v,w,r} F))
    (members : ∀ A ∈ B, A ∈ X.cases ∧ A.V = V) (bad : Finset (FinitePlace F)) :
    Nonempty (CommonReturn B bad) := by
  have hall : ∀ᶠ v : FinitePlace F in cofinite, ∀ A ∈ B, Nonempty (A.IdentityReturn v) := by
    refine (eventually_all_finset B).mpr fun A hA => ?_
    exact U.returns hrec (members A hA).1 (members A hA).2 ht hc hb hm hlb hcl hz hj hint hcoord
  let := numberField_finitePlaces_infinite F
  obtain ⟨q,hq,hd⟩ := (bad.eventually_cofinite_notMem.and hall).exists
  exact ⟨⟨q,hq,fun A hA => (hd A hA).some⟩⟩

end

/-- The unique possible original set in the absence of a finite place. -/
def archSet (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)] : Finset (Place F) :=
  Finset.univ.image Sum.inl

theorem archSet_eq (hn : ¬∃ q : FinitePlace F, Sum.inr q ∈ A.V) : A.V = archSet F := by
  ext w
  rcases w with w | q
  · exact iff_of_true (A.T.arch w) (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)
  · exact iff_of_false (fun h => hn ⟨q,h⟩) (by simp [archSet])

variable {D : H.IdentityFamily hl hf hr (archSet F)} (U : D.HasClasses hi)
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u})
    (hgeom : ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
      (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
      (Q : GlobalCentre G) (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S),
      RegularOrbitTranslationStatement F G Z ζ S Q z δ)

include U hrec ht hc hb hm hlb hcl hz hj hint hcoord hrange hvan hhecke hraw htest hweyl hsingle hgeom

/-- Use the identity family only for the archimedean case. Descend at
the original set of places after returning the unipotent coefficients. -/
theorem HasClasses.comparison (ha : A ∈ X.cases)
    (harch : A.V = archSet F → (D.hecke.H ha).C.InvariantDescent (D.hecke.H ha).J ∧
      ∀ h, (D.hecke.H ha).C.StableDescent (D.hecke.H ha).J h) :
    A.C.UnipotentComparison ∧ A.C.EllipticComparison := by
  let M := D.hecke.H ha
  have hcase : M.toCase ∈ X.cases := by rw [show M.toCase = A from D.hecke.eq ha]; exact ha
  have h : M.toCase.C.UnipotentComparison ∧ M.toCase.C.EllipticComparison := by
    by_cases hfin : ∃ q : FinitePlace F, Sum.inr q ∈ A.V
    · obtain ⟨q,hq⟩ := hfin
      exact M.comparison hrec hrange hvan hhecke q hq (D.hecke.trace ha q hq).some
    have hv := archSet_eq (A := A) hfin
    obtain ⟨hI,hS⟩ := harch hv
    have hgood := U.returns hrec hcase hv ht hc hb hm hlb hcl hz hj hint hcoord
    let := numberField_finitePlaces_infinite F
    obtain ⟨q,⟨P⟩⟩ := hgood.exists
    have hu : M.C.UnipotentComparison :=
      P.unipotentComparison hrec hrange hvan hhecke hraw htest hweyl hsingle
        (fun h => (M.normalization h).stableSpan (M.basis h))
    refine ⟨hu,hu.ellipticComparison (X.elliptic hcase) hI hS ?_⟩
    intro h
    exact M.D.classTranslate_mem_stablyNull (M.normalization h).kernel M.Q _
      ((M.normalization h).compatible M.Q _ (hgeom F M.G M.Z M.ζ A.V M.Q))
  rwa [show M.toCase = A from D.hecke.eq ha] at h

/-- The comparisons hold for the coefficients of every solution of the
same recursion, even if another solution was used to supply the intervals. -/
theorem HasClasses.simultaneous (hind : CoefficientInductionStatement.{u,v,w,r}) (hs : C.Inputs)
    (harch : ∀ {B} (ha : B ∈ X.cases), B.V = archSet F →
      (D.hecke.H ha).C.InvariantDescent (D.hecke.H ha).J ∧
      ∀ h, (D.hecke.H ha).C.StableDescent (D.hecke.H ha).J h)
    (b : ∀ i, C.Lower i) (hsol : C.IsSolution b) (i : ↥C.settings) :
    (C.families i (b i)).UnipotentComparison ∧ (C.families i (b i)).EllipticComparison := by
  have he := ((hind C).2 hs).1.unique hsol X.solves
  subst b
  have ha : C.problem i (X.b i) ∈ X.cases := ⟨i,rfl⟩
  exact U.comparison hrec ht hc hb hm hlb hcl hz hj hint hcoord hrange hvan hhecke hraw htest
    hweyl hsingle hgeom ha (harch ha)

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
