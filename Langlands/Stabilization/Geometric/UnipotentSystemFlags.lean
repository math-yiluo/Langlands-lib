import Langlands.Stabilization.Geometric.UnipotentSystemLevels
import Langlands.Stabilization.Geometric.StableLeviTests
import Langlands.Stabilization.Geometric.UnipotentPlaceRows
import Langlands.Stabilization.Geometric.UnipotentConstantTerms
import Langlands.Stabilization.Geometric.UnipotentFibreCounts
import Langlands.Stabilization.Geometric.GeometricGlobalTheoremOne

/-! # A common good place from the orbit data of a coefficient system -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace StableLeviLabel

/-- Forget coefficients and keep only the setting and the enlarged index. -/
def coordinate (D : StableLeviLabel.{u,v,w,r} F S) : Σ B : GeometricSetting F, B.D.ΔE :=
  ⟨D.B.setting,D.δ.val⟩

/-- With a common choice of auxiliary presentations only the coordinates
need to be compared. Distinct choices can instead be compared on tests. -/
def Corresponds (X : C.Resolved) (D E : StableLeviLabel.{u,v,w,r} F S) : Prop :=
  D.coordinate = E.coordinate ∨ Related X D E

omit [DecidableEq (Place F)] in
theorem Corresponds.related {D E : StableLeviLabel.{u,v,w,r} F S} (h : Corresponds X D E)
    (hd : D.B ∈ X.cases) (he : E.B ∈ X.cases) : Related X D E := by
  rcases h with h | h
  · obtain ⟨hs,hδ⟩ := Sigma.mk.inj h
    exact related_of_setting X hd he hs hδ
  · exact h

end StableLeviLabel

open CoefficientCase

namespace CoefficientCase.IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {q : FinitePlace F}
    {T : H.TestLaws R K} {L : H.Sources R K}

/-- Occurrence data before taking the sums at either set of places. -/
structure OrbitData (X : C.Resolved) (T : H.TestLaws R K) (L : H.Sources R K)
    (q : FinitePlace F) where
  P : FlagOrbits R.Q.Term (H.Flag R K)
  counts : ∀ b g, FibreCounts P b g
  added : ∀ b, P.LocalExtensions q R.boundedRow (H.flagIntegral R K) b
    (fun g => (counts b g).labels)
  rows : ∀ x b, P.orbit x = some b → (R.boundedRow x).Reindex (R.boundedRow (P.rep b))
  original : ∀ f, Nonempty (CommonTransfers (T.matched f) q P)
  product : ∀ (h : ∀ x, R.Q.StableSource x) x b, P.orbit x = some b →
    StableLeviLabel.Corresponds X (L.base.label h x) (L.base.label h (P.rep b))
  flag : ∀ (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x) y z,
    P.flag y = some z →
    StableLeviLabel.Corresponds X (L.flagLabel h hk y) (L.base.label h (P.rep z.1))

/-- The three comparisons at the enlarged, original and added places
supply the transport data for the flag expansion. -/
def OrbitData.comparison (O : OrbitData X T L q)
    (hm : ∀ h x, (L.base.label h x).B ∈ X.cases)
    (hm' : ∀ h hk y, (L.flagLabel h hk y).B ∈ X.cases) : H.Comparison R K q where
  P := O.P
  labels b g := (O.counts b g).labels
  extra b := (O.added b).atPlace (R.value_eq (O.P.rep b))
  rows x b hx := R.rows_eq (O.rows x b hx)
  stable _y z hy := (O.added z.1).stable_eq (g := z.2) hy
  L := L
  M := StableLeviLabel.changes X
  aligned h hk := ⟨fun x b hx => (O.product h x b hx).related (hm h x) (hm h _),
    fun y z hy => (O.flag h hk y z hy).related (hm' h hk y) (hm h _)⟩
  tests := T
  localTransfer := T.matchesTerms O.original

end CoefficientCase.IdentityAuxiliaries

namespace CoefficientSystem.Resolved.PlaceData

open CoefficientCase.IdentityAuxiliaries

variable (D : X.PlaceData V) (hi : UnipotentInductionStatement.{u,v,w,r})
    (hr : TransferRowsStatement.{u}) (hJ : JordanLocalizationStatement.{u})

/-- Only the current group and its immediate auxiliaries need to be
outside their exceptional sets for the occurrence comparison. -/
def HasOrbits : Prop :=
  ∀ {B a} (b : X.AtIdentity V B a) q (h : q ∉ (D.exceptions b.member b.places).bad)
    (k : ∀ e, q ∉ ((D.family hi hr hJ).exceptions ((D.family hi hr hJ).down b e)).bad),
    Nonempty (OrbitData X (D.testLaws hi hr hJ b q h k) (D.sources hi hr hJ b q h k) q)

variable {D hi hr hJ}

theorem HasOrbits.compatible (O : D.HasOrbits hi hr hJ) : (D.family hi hr hJ).Compatible hi := by
  refine ⟨fun b q h => D.ordinary hi hr hJ b q h, ?_⟩
  intro B a b q h k
  obtain ⟨E⟩ := O b q h k
  exact ⟨E.comparison (D.label_mem hi hr hJ b q h k) (D.flagLabel_mem hi hr hJ b q h k)⟩

theorem HasOrbits.exceptionalSet (O : D.HasOrbits hi hr hJ)
    (hrec : CoefficientRecursionStatement.{u,v,w,r}) (ha : A ∈ X.cases) (hv : A.V = V) :
    ∃ bad : Finset (FinitePlace F), ∀ q ∉ bad, Nonempty (A.GoodPlaceData q) := by
  by_cases h : ∃ p, A.ζ.IsUnipotentPart A.V p
  · obtain ⟨p,hp⟩ := h
    exact O.compatible.exceptionalSet hrec (p := p) ⟨ha,hv,hp⟩
  · refine ⟨(D.exceptions ha hv).bad, fun q hq => ⟨?_⟩⟩
    exact {
      newPlace := (((D.exceptions ha hv).outside q).mp hq).1
      contains := fun _ => False
      covers := fun p hp => (h ⟨p,hp⟩).elim
      inputs := fun _ hf => hf.elim
      closed := fun _ hf => hf.elim
    }

end CoefficientSystem.Resolved.PlaceData

namespace CoefficientSystem.Resolved

/-- For each case of the system use its own trace data when there is a finite
place. Otherwise the ordinary and stable descent inputs refer to the original
places and the comparison of flags supplies a common enlargement. -/
theorem HeckeRealization.comparison (M : X.HeckeRealization) (ha : A ∈ X.cases)
    (hi : UnipotentInductionStatement.{u,v,w,r})
    (hr : TransferRowsStatement.{u}) (hJ : JordanLocalizationStatement.{u})
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (hgen : InvariantGenerationStatement.{u,v,w,r})
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u})
    (hgeom : ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
      (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
      (Q : GlobalCentre G) (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S),
      RegularOrbitTranslationStatement F G Z ζ S Q z δ)
    (harch : (∀ q : FinitePlace F, Sum.inr q ∉ A.V) →
      (M.H ha).C.InvariantDescent (M.H ha).J ∧ (∀ h, (M.H ha).C.StableDescent (M.H ha).J h) ∧
      ∃ D : X.PlaceData A.V, D.HasOrbits hi hr hJ) :
    A.C.UnipotentComparison ∧ A.C.EllipticComparison := by
  have hg := geometricGlobalTheoremOne_of hrec hrange hvan hhecke hgen hraw htest hweyl
    hsingle hgeom (M.H ha)
  have hcase : (M.H ha).toCase ∈ X.cases := by rw [M.eq ha]; exact ha
  have hc : (M.H ha).toCase.C.UnipotentComparison ∧ (M.H ha).toCase.C.EllipticComparison := by
    refine hg ?_ ?_
    · rintro ⟨q,hq⟩
      exact M.trace ha q hq
    · intro hn
      obtain ⟨hI,hS,D,hD⟩ := harch hn
      exact ⟨X.elliptic hcase, hI, hS, hD.exceptionalSet hrec hcase rfl⟩
  rwa [M.eq ha] at hc

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
