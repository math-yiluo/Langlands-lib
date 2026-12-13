import Langlands.BaseChange.Unitary.UnramifiedPolynomialReduction
import Langlands.BaseChange.Unitary.UnramifiedOperatorComposition
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellIntegralProof
import Langlands.BaseChange.Unitary.SimilitudeRootSigns

/-! # Polynomial continuation by induction on the inversion set -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}

namespace PolynomialComposition

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem induction (hc : UnramifiedHyperspecialChamber R M D) (hb : UnramifiedSimpleRootBalls R M D)
    (hm : UnramifiedRootModuli R M D) (hd : UnramifiedRadicalDecomposition R M D) :
    UnramifiedPolynomialIntertwining R M D := by
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  have hp := D.regularPositive_of_borel ν hν hP
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono
  have : Finite (relativeWeylGroup D.splitInclusion) := (relativeWeylCoxeter k M.group
    M.reductive D.split D.splitInclusion D.isMaximalSplitTorus_splitInclusion ν hν).1
  have : Finite B.W := Finite.of_surjective D.relativeWeylEquiv D.relativeWeylEquiv.surjective
  have hr := unramifiedRelativeWeylReflections R M D
  have hs := unramifiedSimpleReflections R M D
  have hI := unramifiedBorelIwasawaDecomposition M
  have hB := CompactSections.isIwasawa hI hc
  intro w
  induction w using WellFounded.induction (measure (fun w : B.W => (R.inversions w).card)).wf with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      refine ⟨_, identity hd hm hI ?_⟩
      apply Finset.eq_empty_of_forall_notMem
      intro i
      rw [(R.inversion_sign hp _ _).2, inv_one, R.actLattice_one]
      exact hp i
    obtain ⟨i, hi, hi'⟩ := hs.2.1 w⁻¹ (inv_ne_one.mpr hw)
    obtain ⟨l, hl⟩ := R.exists_inverse_inversion hi'
    have hlw := (R.mem_inversions w l).mpr ⟨i, hl⟩
    let t := R.reflection i * w
    have ht : R.inversions t = (R.inversions w).erase l := R.inversions_mul_simple hp (hs.1 i hi) hl
    have hlt : (R.inversions t).card < (R.inversions w).card := by
      rw [ht]; exact Finset.card_erase_lt_of_mem hlw
    obtain ⟨A, hA⟩ := ih t hlt
    have htw : R.reflection i * t = w := by
      rw [show t = R.reflection i * w from rfl, ← mul_assoc, RootData.reflection_square i hr.1, one_mul]
    have hroot (x) : R.root i (R.actLattice t x) = R.root l x := by
      have he := hl (R.actLattice w x)
      rw [R.actLattice_inv] at he
      rw [show t = R.reflection i * w from rfl, R.actLattice_mul, he]
      exact R.root_reflection i _
    have hi'' : i ∉ R.inversions t⁻¹ := by
      rw [(R.inversion_sign hp _ _).2, inv_inv, hroot]
      exact hp l
    have hlt' : l ∉ R.inversions t := by simp [ht]
    have hinv : R.inversions (R.reflection i * t) = insert l (R.inversions t) := by
      rw [htw, ht, Finset.insert_erase hlw]
    obtain ⟨s, hs'⟩ := hc.2.1 (R.reflection i)
    obtain ⟨v, hv⟩ := hc.2.1 t
    have H : SimpleStep M D i s :=
      ⟨hB, hI, hb, hm, hd, unramifiedSimpleCellIntegral R M D, hi, hs'⟩
    have hcor := (R.transport_coroot hr.1 hroot).1
    have hk := hr.2.2 t i l (.inl hroot)
    rw [← htw]
    exact ⟨_, step H hv hA (hs.1 i hi) hi'' hlt' hinv (congrArg Multiplicative.ofAdd hcor) hk⟩

end PolynomialComposition

/-- Polynomial continuation from the four geometric inputs. -/
theorem unramifiedPolynomialReduction (R : RootData T) [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) : UnramifiedPolynomialReduction R M D :=
  PolynomialComposition.induction

end Langlands.BaseChange.Unitary.PrincipalSeries
