import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.IsobaricData

/-!
# Local constituent multisets of isobaric data

An irreducible cuspidal class has a well-defined smooth local isomorphism class
at each finite place. Mapping this operation over the constituents of an
isobaric datum gives a multiset of local classes with ranks and multiplicities.
-/

noncomputable section

set_option autoImplicit false

universe uF uV uW

namespace Langlands.Automorphic

open Langlands.Global

variable {F : Type uF} [Field F] [NumberField F]

/-- Local smooth isomorphism classes at a finite place in all positive ranks. -/
abbrev FiniteLocalConstituentClass (v : FinitePlace F) :=
  Σ r : ℕ, SmoothRep.IsoClass.{0, uF, uF} ℂ (FiniteLocalGL F (r + 1) v)

local instance finiteConstituentRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance finiteConstituentContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance finiteConstituentSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance finiteConstituentFormAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance finiteConstituentLocalAddCommGroup {n : ℕ} {v : FinitePlace F}
    (A : LocalRealization F n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}

namespace CuspidalOperatorRealization

private theorem IsoClass.exists_local_class (c : IsoClass F r) (v : FinitePlace F) :
    ∃ d : SmoothRep.IsoClass.{0, uF, uF} ℂ (FiniteLocalGL F (r + 1) v),
      ∃ (S : CuspidalOperatorRealization F r) (P : CuspidalSpectralPresentation.{uF, uF} S),
        S.isoClass = c ∧ (P.localComponent v).IsIrreducible ∧ (P.localComponent v).isoClass = d := by
  obtain ⟨S, hS⟩ := c.exists_representative
  obtain ⟨A, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice A hI hA
  exact ⟨_, S, P, hS, (hP v).1, rfl⟩

/-- The local smooth class of a cuspidal class, taken from an irreducible presentation. -/
def IsoClass.finiteLocalClass (c : IsoClass F r) (v : FinitePlace F) :
    SmoothRep.IsoClass.{0, uF, uF} ℂ (FiniteLocalGL F (r + 1) v) :=
  (c.exists_local_class v).choose

set_option maxHeartbeats 800000 in
private theorem localComponent_isoClass_eq_of_global_eq
    {S T : CuspidalOperatorRealization F r} (h : S.isoClass = T.isoClass)
    (P : CuspidalSpectralPresentation.{uF, uV} S)
    (Q : CuspidalSpectralPresentation.{uF, uW} T) (v : FinitePlace F)
    (hP : (P.localComponent v).IsIrreducible) (hQ : (Q.localComponent v).IsIrreducible) :
    (P.localComponent v).isoClass = (Q.localComponent v).isoClass := by
  obtain ⟨e⟩ := (S.isoClass_eq_iff T).mp h
  have he := P.transport_localComponent_isoClass e v
  have hP' : ((P.transport e).localComponent v).IsIrreducible := by
    obtain ⟨f⟩ := (((P.transport e).localComponent v).isoClass_eq_iff _).mp he
    exact (Langlands.isIrreducible_iff_of_equiv f).mpr hP
  exact he.symm.trans ((P.transport e).localComponent_isoClass_eq Q v hP' hQ)

/-- Every presentation with an irreducible component at `v` gives the same local class. -/
theorem finiteLocalClass_isoClass (S : CuspidalOperatorRealization F r)
    (P : CuspidalSpectralPresentation.{uF, uV} S) (v : FinitePlace F)
    (hP : (P.localComponent v).IsIrreducible) :
    S.isoClass.finiteLocalClass v = (P.localComponent v).isoClass := by
  obtain ⟨T, Q, hT, hQ, hClass⟩ := (S.isoClass.exists_local_class v).choose_spec
  exact hClass.symm.trans (localComponent_isoClass_eq_of_global_eq hT Q P v hQ hP)

end CuspidalOperatorRealization

/-- The multiset of smooth local classes of all cuspidal constituents at `v`. -/
def IsobaricData.localConstituentsAt (D : IsobaricData F) (v : FinitePlace F) :
    Multiset (FiniteLocalConstituentClass v) :=
  D.map fun c => ⟨c.1, c.2.finiteLocalClass v⟩

end Langlands.Automorphic
