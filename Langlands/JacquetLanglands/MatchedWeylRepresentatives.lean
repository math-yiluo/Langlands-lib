import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof
import Langlands.JacquetLanglands.DivisionWeylMeasure
import Langlands.JacquetLanglands.MatchedWeylTori

/-! # Matching representatives of elliptic Weyl tori -/

noncomputable section

namespace Langlands.BaseChange.WeylTorus

open Langlands.JacquetLanglands MeasureTheory Set

universe u

variable {F : Type u} [Field F] {n : ℕ}

/-- A split Weyl torus is elliptic when it is the centralizer of a regular elliptic element. -/
def IsElliptic (T : WeylTorus F n) : Prop :=
  ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val

/-- A torus whose Weyl image contains a regular elliptic element is elliptic. -/
theorem isElliptic_of_mem_range (T : WeylTorus F n)
    {g : GeneralLinear n F} (hg : IsRegularElliptic g) (hr : g ∈ range T.ordinaryOrbitMap) :
    T.IsElliptic := by
  obtain ⟨⟨q, t⟩, rfl⟩ := hr
  refine ⟨t.val.val, ?_, T.glCentralizer_eq_of_regularPoint t⟩
  induction q using Quotient.inductionOn with
  | h x => exact (isRegularElliptic_conj_iff x t.val.val).mp hg

/-- The split elliptic Weyl measure receives zero contribution from a nonelliptic torus. -/
theorem ellipticOrbitMeasure_eq_zero_of_not_isElliptic
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (T : WeylTorus F n) (μT : Measure T.val) (hT : ¬ T.IsElliptic) :
    T.ellipticOrbitMeasure μT = 0 := by
  have he : T.ellipticWindowPoints = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
    hT ⟨t.val.val, ht.1, T.glCentralizer_eq_of_regularPoint t⟩
  rw [ellipticOrbitMeasure, he]
  simp

end Langlands.BaseChange.WeylTorus

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.CentralSimple Langlands.QuotientIntegration Set

universe u

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ}

/-- The elliptic members of a split representative set match a representative set for the
    division tori, with a distinct division torus for each elliptic member. -/
theorem exists_matchedWeylRepresentatives (hd : Module.finrank F D = n ^ 2)
    (S : Set (WeylTorus F n)) (hS : WeylTorus.IsRepresentativeSet S) :
    ∃ P : {T : S // T.val.IsElliptic} → MatchedWeylTori F D n,
      (∀ T, (P T).splitTorus = T.val.val) ∧
        Function.Injective (fun T => (P T).divisionTorus) ∧
        DivisionWeylTorus.IsRepresentativeSet (range (fun T => (P T).divisionTorus)) := by
  classical
  let E := {T : S // T.val.IsElliptic}
  have hp (T : E) : ∃ P : MatchedWeylTori F D n, P.splitTorus = T.val.val := by
    obtain ⟨g, hg, hT⟩ := T.property
    obtain ⟨g', h⟩ := regularEllipticCorrespondence F D n hd g hg
    exact ⟨⟨g, g', h⟩, Subtype.ext hT⟩
  choose P hP using hp
  have hclass (T : E) {g : GeneralLinear n F} {g' : Dˣ} (h : Corresponds F D g g') :
      g' ∈ range (P T).divisionTorus.orbitMap ↔ g ∈ range T.val.val.ordinaryOrbitMap := by
    rw [← (P T).mem_range_orbitMap_iff h, hP T]
  have huniq (g : GeneralLinear n F) (hg : IsRegularElliptic g) :
      ∃! T : E, g ∈ range T.val.val.ordinaryOrbitMap := by
    obtain ⟨T, hT, huniq⟩ := ((ordinaryWeylOrbitDecomposition F n S hS).1 g).mp hg.1
    refine ⟨⟨⟨T, hT.1⟩, T.isElliptic_of_mem_range hg hT.2⟩, hT.2, ?_⟩
    intro U hU
    exact Subtype.ext (Subtype.ext (huniq U.val.val ⟨U.val.property, hU⟩))
  refine ⟨P, hP, ?_, ?_⟩
  · intro T U hTU
    change (P T).divisionTorus = (P U).divisionTorus at hTU
    let A := P T
    let t : A.divisionTorus.regularPoints :=
      ⟨⟨A.divisionPoint, self_mem_divisionCentralizer _⟩, A.correspondence.2.1⟩
    have hdiv : A.divisionPoint ∈ range A.divisionTorus.orbitMap := by
      refine ⟨(leftQuotientMap A.divisionTorus.val 1, t), ?_⟩
      rw [DivisionWeylTorus.orbitMap_mk]
      simp [t]
    have hdivU : A.divisionPoint ∈ range (P U).divisionTorus.orbitMap := by
      rw [← hTU]
      exact hdiv
    obtain ⟨Z, _, hz⟩ := huniq A.splitPoint A.correspondence.1
    exact (hz T ((hclass T A.correspondence).mp hdiv)).trans
      (hz U ((hclass U A.correspondence).mp hdivU)).symm
  · intro V
    obtain ⟨g', hg', hV⟩ := V.property
    have hdeg : reducedDegree F D = n := by
      have h := (reducedNorm_degree_spec F D).2
      rw [hd, ← pow_two] at h
      exact (Nat.pow_left_injective two_ne_zero h).symm
    have hp' : ∃ g : GeneralLinear n F, Corresponds F D g g' := by
      rw [← hdeg]
      exact exists_corresponds F D g' hg'
    obtain ⟨g, h⟩ := hp'
    obtain ⟨T, hT, hu⟩ := huniq g h.1
    have hc (U : E) : V.IsConjugate (P U).divisionTorus ↔ g ∈ range U.val.val.ordinaryOrbitMap := by
      rw [← hclass U h, DivisionWeylTorus.mem_range_orbitMap_iff _ hg', hV]
      rfl
    refine ⟨(P T).divisionTorus, ⟨⟨T, rfl⟩, (hc T).mpr hT⟩, ?_⟩
    rintro _ ⟨⟨U, rfl⟩, hU⟩
    exact congrArg (fun U => (P U).divisionTorus) (hu U ((hc U).mp hU))

end Langlands.JacquetLanglands
