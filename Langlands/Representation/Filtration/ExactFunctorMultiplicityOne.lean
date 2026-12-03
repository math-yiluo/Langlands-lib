import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Exponents.WeylBranchMultiplicityExtraction
import Langlands.Representation.Smooth.ConstituentSupport

/-! # Unique constituents detected by a multiplicity-one exact image -/

noncomputable section

namespace Langlands.SmoothRep

open CategoryTheory
open IrreducibleGrothendieckProof (compositionMultiplicity compositionMultiplicity_witness)

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

/-- If a simple test object occurs once in `J A` for an exact functor `J`, any simple
constituent `D` of `A` whose image contains the test object occurs once in `A`. Every
simple constituent detected by the same test is isomorphic to `D`. -/
theorem multiplicity_one_of_exactImage
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    {A D : SmoothRep.{0, uG, uV} ℂ G} (hA : A.HasFiniteLength)
    (hD : D.IsIrreducible) (hDA : IsSubquotient D A)
    {T : SmoothRep.{0, uH, uV} ℂ H} (hT : T.IsIrreducible)
    (hTD : IsSubquotient T (J.obj D))
    (hJT : HasJordanHolderMultiplicity (J.obj A).obj T.obj 1) :
    HasJordanHolderMultiplicity A.obj D.obj 1 ∧
      ∀ E : SmoothRep.{0, uG, uV} ℂ G, E.IsIrreducible → IsSubquotient E A →
        IsSubquotient T (J.obj E) → Nonempty (D ≅ E) := by
  let : J.PreservesZeroMorphisms :=
    Aubert.General.RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners J hJ
  obtain ⟨r, s, hs⟩ := MultiplicityAdditivityProof.exists_series hA
  let t := s.exactSmoothImage J
  obtain ⟨m, hm, hsum⟩ := WeylBranchPieces.grade_multiplicities t hJT
  have hocc (E : SmoothRep.{0, uG, uV} ℂ G) (hE : E.IsIrreducible)
      (hEA : IsSubquotient E A) :
      ∃ i : Fin r, Nonempty ((s.gradedRepresentation i).ρ.Equiv E.representation) := by
    obtain ⟨S, U, ⟨f⟩⟩ := hEA
    obtain ⟨i, ⟨g⟩⟩ := simpleSubquotientFactor ℂ G A r s hs E S U hE ⟨equivOfIso f⟩
    exact ⟨i, ⟨g.symm⟩⟩
  have hpos (E : SmoothRep.{0, uG, uV} ℂ G) (hTE : IsSubquotient T (J.obj E))
      (i : Fin r) (e : (s.gradedRepresentation i).ρ.Equiv E.representation) : 0 < m i := by
    let e' := s.exactSmoothImageGradedIso J hJ i ≪≫ J.mapIso
      (mkIso (A := s.smoothGradedObject i) e)
    have hsub : IsSubquotient T (t.smoothGradedObject i) := hTE.of_iso_right e'.symm
    have hlen : (t.smoothGradedObject i).HasFiniteLength := by
      obtain ⟨k, u, hu, _⟩ := hm i
      exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨u, hu⟩
    let M : FiniteLengthObject ℂ H := ⟨t.smoothGradedObject i, hlen⟩
    have heq : m i = compositionMultiplicity M T :=
      (hm i).unique (compositionMultiplicity_witness M T)
    rw [heq]
    exact (compositionMultiplicity_pos_iff_isSubquotient M T hT).mpr hsub
  have hunique (i j : Fin r) (hi : 0 < m i) (hj : 0 < m j) : i = j := by
    by_contra hij
    have hle : m i + m j ≤ ∑ a, m a := by
      calc
        m i + m j = ∑ a ∈ ({i, j} : Finset (Fin r)), m a := (Finset.sum_pair hij).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  obtain ⟨i, ⟨d⟩⟩ := hocc D hD hDA
  have hdpos := hpos D hTD i d
  let : Unique {j : Fin r // Nonempty ((s.gradedRepresentation j).ρ.Equiv D.representation)} :=
    { default := ⟨i, ⟨d⟩⟩
      uniq := fun j => Subtype.ext (hunique j.val i
        (hpos D hTD j.val (Classical.choice j.property)) hdpos) }
  refine ⟨⟨r, s, hs, Nat.card_unique⟩, fun E hE hEA hTE => ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := hocc E hE hEA
  have hij := hunique i j hdpos (hpos E hTE j e)
  subst j
  exact ⟨mkIso (d.symm.trans e)⟩

end Langlands.SmoothRep
