import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceConstants

/-! # Every semistandard index is standard for a perturbed generic cocharacter -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

variable {F : Type u} [Field F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

/-- Perturbing `N • ζ` by a generic `ν`, for `N` larger than every `|⟨α, ν⟩|`, gives a
generic cocharacter for which `ζ` is a standard cocharacter. -/
theorem exists_generic_isStandardCocharacter (hT : IsSplitTorus S.toGrp)
    {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν) (ζ : cocharacterLattice S) :
    ∃ ξ : cocharacterLattice S, IsGenericCocharacter i ξ ∧
      ∃ I : Finset (RationalPointFamily.SimpleRoot i ξ),
        IsStandardCocharacter i ξ (RationalPointFamily.rootSet i ξ I) ζ := by
  classical
  have hR := hT.finite_relativeRoots i
  set N : ℤ := ((∑ α ∈ hR.toFinset, (latticePairing S α ν).natAbs : ℕ) : ℤ) + 1 with hN
  have hbound : ∀ α ∈ relativeRoots i, |latticePairing S α ν| < N := by
    intro α hα
    have hle : (latticePairing S α ν).natAbs ≤
        ∑ β ∈ hR.toFinset, (latticePairing S β ν).natAbs :=
      Finset.single_le_sum (f := fun β => (latticePairing S β ν).natAbs)
        (fun _ _ => Nat.zero_le _) (hR.mem_toFinset.mpr hα)
    rw [hN, Int.abs_eq_natAbs]
    omega
  set ξ : cocharacterLattice S := N • ζ + ν with hξdef
  have hpair : ∀ α, latticePairing S α ξ = N * latticePairing S α ζ + latticePairing S α ν := by
    intro α
    rw [hξdef, map_add, map_zsmul, smul_eq_mul]
  -- the sign of `⟨α, ξ⟩` is that of `⟨α, ζ⟩` when the latter is nonzero
  have hpos : ∀ α ∈ relativeRoots i, 0 < latticePairing S α ξ → 0 ≤ latticePairing S α ζ := by
    intro α hα h
    by_contra hneg0
    have hneg : latticePairing S α ζ < 0 := lt_of_not_ge hneg0
    have hb := hbound α hα
    rw [hpair] at h
    have h1 : N * latticePairing S α ζ ≤ -N := by nlinarith
    have h2 : latticePairing S α ν ≤ |latticePairing S α ν| := le_abs_self _
    linarith
  have hgen : IsGenericCocharacter i ξ := by
    intro α hα hzero
    have hb := hbound α hα
    rw [hpair] at hzero
    rcases lt_trichotomy (latticePairing S α ζ) 0 with h | h | h
    · have h1 : N * latticePairing S α ζ ≤ -N := by nlinarith
      have h2 : latticePairing S α ν ≤ |latticePairing S α ν| := le_abs_self _
      linarith
    · rw [h, mul_zero, zero_add] at hzero
      exact hν α hα hzero
    · have h1 : N ≤ N * latticePairing S α ζ := by nlinarith
      have h2 : -|latticePairing S α ν| ≤ latticePairing S α ν := neg_abs_le _
      linarith
  have hfin : Finite (RationalPointFamily.SimpleRoot i ξ) :=
    (hT.finite_simpleRelativeRoots i ξ).to_subtype
  let I : Finset (RationalPointFamily.SimpleRoot i ξ) :=
    (Set.toFinite {a : RationalPointFamily.SimpleRoot i ξ |
      latticePairing S (a : characterLattice S) ζ = 0}).toFinset
  refine ⟨ξ, hgen, I, RationalPointFamily.rootSet_subset i ξ I, ?_, ?_⟩
  · rintro α ⟨a, ha, rfl⟩
    simpa [I] using ha
  · intro α hα hnot
    have hroot : α ∈ relativeRoots i := hα.1.1
    have hge := hpos α hroot hα.1.2
    rcases hge.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hnot
      exact ⟨⟨α, hα⟩, by simpa [I] using h.symm, rfl⟩

/-- Every cocharacter presentation of a semistandard index exhibits it as the standard
index of a generic cocharacter of the same torus, with the presenting cocharacter standard. -/
theorem exists_standardIndex_eq (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {p : SemistandardSpectralIndex i} (r : CocharacterPresentation hG p) :
    ∃ (ξ : cocharacterLattice S) (hξ : IsGenericCocharacter i ξ)
      (I : Finset (RationalPointFamily.SimpleRoot i ξ)),
      IsStandardCocharacter i ξ (RationalPointFamily.rootSet i ξ I) r.cocharacter ∧
        standardIndex hG hi hξ I = p := by
  obtain ⟨ξ, hξ, I, hζ⟩ :=
    exists_generic_isStandardCocharacter hi.isSplitSubtorus.1 hν r.cocharacter
  exact ⟨ξ, hξ, I, hζ,
    (SemistandardSpectralIndex.ofStandard_eq_ofCocharacter hG hi ξ hξ _
      (RationalPointFamily.rootSet_subset i ξ I) r.cocharacter hζ).trans r.index_eq⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard
