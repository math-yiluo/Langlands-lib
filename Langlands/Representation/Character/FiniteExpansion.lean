import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Character.SeparationProof
import Langlands.Representation.RealReductive.HarishChandraTraceCompression
import Langlands.Representation.Smooth.FixedVectors.DetectionConsequencesProof

/-! # Recognizing finite length from a finite sum of distribution characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Character
open MeasureTheory Hecke CharacterSeparation SmoothRep
open private exists_smul_eq_on_finsets_of_not_equiv from Langlands.Representation.Character.CompressedTrace

universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {A B D : SmoothRep.{0,g,r} ℂ G} {K : OpenSubgroup G} {hK : IsCompact (K : Set G)}

private abbrev act (A : SmoothRep.{0,g,r} ℂ G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :=
  cornerAction μ A.representation A.isSmooth K hK

/-- Separate one fixed vector from the whole fixed space of an inequivalent
simple representation. Only the latter has to be finite dimensional. -/
private theorem separate (hD : D.IsIrreducible) (hB : B.IsIrreducible) (hb : B.IsAdmissible)
    (hne : ¬ Nonempty (D.representation.Equiv B.representation))
    {v : fixedVectors D.representation K.toSubgroup} (hv : v.val ≠ 0) (hc : IsCompact (K : Set G)) :
    ∃ a : HeckeAlgebra.Corner μ K hc, act μ D K hc a v = v ∧ act μ B K hc a = 0 := by
  classical
  by_cases h : fixedVectors B.representation K.toSubgroup = ⊥
  · have := Submodule.subsingleton_iff_eq_bot.mpr h
    exact ⟨1, by rw [map_one]; rfl, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  let _ := cornerModule μ D.representation D.isSmooth K hc
  let _ := cornerModule μ B.representation B.isSmooth K hc
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ D.representation D.isSmooth K hc hD
    ((Submodule.ne_bot_iff _).mpr ⟨v.val, v.property, hv⟩)
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ B.representation B.isSmooth K hc hB h
  have := hb.2 K
  have hdiff : ¬ Nonempty (fixedVectors D.representation K.toSubgroup ≃ₗ[HeckeAlgebra.Corner μ K hc]
      fixedVectors B.representation K.toSubgroup) := by
    rintro ⟨φ⟩
    apply hne
    have hw : (φ v).val ≠ 0 := fun he => hv (congrArg Subtype.val
      (φ.map_eq_zero_iff.mp (Subtype.ext he)))
    refine nonempty_equiv_of_cornerAction_eq_zero_iff μ K hc D.isSmooth hD B.isSmooth hB
      v (φ v) hv hw fun a => ?_
    have he : φ (act μ D K hc a v) = act μ B K hc a (φ v) := φ.map_smul a v
    exact φ.map_eq_zero_iff.symm.trans (by rw [he])
  let b := Module.finBasis ℂ (fixedVectors B.representation K.toSubgroup)
  obtain ⟨a, ha, hb'⟩ := exists_smul_eq_on_finsets_of_not_equiv hdiff {v} (Finset.univ.image b)
  exact ⟨a, ha v (Finset.mem_singleton_self _), b.ext fun i => hb' _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- A nilpotent corner operator cannot fix a nonzero vector on a subquotient. -/
private theorem no_fixed (hDA : IsSubquotient D A) (a : HeckeAlgebra.Corner μ K hK)
    (hn : IsNilpotent (act μ A K hK a)) (v : fixedVectors D.representation K.toSubgroup)
    (hv : act μ D K hK a v = v) : v = 0 := by
  obtain ⟨C, i, q, hi, hq⟩ := isSubquotient_iff_exists.mp hDA
  obtain ⟨u, hu⟩ := Compact.fixedVectorSurjectivity G C D C.representation D.representation
    C.isSmooth D.isSmooth K hK (hom q) hq v
  obtain ⟨n, hn⟩ := hn
  have hz : act μ C K hK (a ^ n) u = 0 := by
    apply fixedVectorsMap_injective (hom i) hi K.toSubgroup
    rw [map_zero]
    refine (cornerAction_intertwiner μ C.representation C.isSmooth K hK A.isSmooth (hom i)
      (a ^ n) u).trans ?_
    rw [map_pow, show cornerAction μ A.representation A.isSmooth K hK a ^ n = 0 from hn]
    rfl
  have hw := cornerAction_intertwiner μ C.representation C.isSmooth K hK D.isSmooth (hom q) (a ^ n) u
  change fixedVectorsMap (hom q) K.toSubgroup (act μ C K hK (a ^ n) u) =
    act μ D K hK (a ^ n) (fixedVectorsMap (hom q) K.toSubgroup u) at hw
  change fixedVectorsMap (hom q) K.toSubgroup u = v at hu
  rw [hz, map_zero, hu, map_pow] at hw
  refine Eq.trans ?_ hw.symm
  clear hw hn hz
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, ← ih]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A finite character identity with no prior relation between the summands
and the subquotients of `A`. Summands can repeat. -/
def FiniteExpansion (A : SmoothRep.{0,g,r} ℂ G) (ha : A.IsAdmissible) : Prop :=
  ∃ (n : ℕ) (X : Fin n → SmoothRep.{0,g,r} ℂ G) (hX : ∀ i, (X i).IsAdmissible),
    (∀ i, (X i).IsIrreducible) ∧ distribution μ A.representation ha =
      ∑ i, distribution μ (X i).representation (hX i)

/-- Every irreducible subquotient occurs in any finite expansion of the
character, even without assuming finite length of the ambient object. -/
theorem subquotient_of_distribution_sum (ha : A.IsAdmissible) {n : ℕ}
    {X : Fin n → SmoothRep.{0,g,r} ℂ G} (hX : ∀ i, (X i).IsAdmissible)
    (hi : ∀ i, (X i).IsIrreducible)
    (eq : distribution μ A.representation ha = ∑ i, distribution μ (X i).representation (hX i))
    (hD : D.IsIrreducible) (hDA : IsSubquotient D A) :
    ∃ i, Nonempty (D.representation.Equiv (X i).representation) := by
  classical
  by_contra hn
  have := nontrivial_of_isIrreducible hD
  obtain ⟨w, hw⟩ := exists_ne (0 : D)
  obtain ⟨J, hJ, hwJ, _⟩ := exists_compactOpen_fixed D.isSmooth D.isSmooth w w
  let v : fixedVectors D.representation J.toSubgroup := ⟨w,hwJ⟩
  have hsep (s : Finset (Fin n)) : ∃ a : HeckeAlgebra.Corner μ J hJ,
      act μ D J hJ a v = v ∧ ∀ i ∈ s, act μ (X i) J hJ a = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by rw [map_one]; rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, hs⟩ := ih
      obtain ⟨b, hb, he⟩ := separate μ hD (hi i) (hX i) (fun h => hn ⟨i,h⟩) (v := v) hw hJ
      refine ⟨b * a, by rw [map_mul, Module.End.mul_apply, ha, hb], ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [map_mul, he, zero_mul]
      · rw [map_mul, hs j hj, mul_zero]
  obtain ⟨a, hav, haz⟩ := hsep Finset.univ
  have := ha.2 J
  have hnil : IsNilpotent (act μ A J hJ a) := by
    apply RealReductive.isNilpotent_of_complex_power_traces
    intro m
    rw [← map_pow]
    have he := LinearMap.congr_fun eq (HeckeAlgebra.toTestFunction μ
      (HeckeAlgebra.Corner.toHeckeAlgebra μ J hJ (a ^ (m + 1))))
    simp only [LinearMap.sum_apply] at he
    refine (distribution_corner μ A.representation ha J hJ _).symm.trans
      (he.trans (Finset.sum_eq_zero fun i _ => ?_))
    refine (distribution_corner μ (X i).representation (hX i) J hJ _).trans ?_
    change LinearMap.trace ℂ _ (act μ (X i) J hJ (a ^ (m + 1))) = 0
    rw [map_pow, haz i (Finset.mem_univ i), zero_pow (Nat.succ_ne_zero _), map_zero]
  exact hw (congrArg Subtype.val (no_fixed μ hDA a hnil v hav))

theorem finiteExpansion_iff (ha : A.IsAdmissible) :
    FiniteExpansion μ A ha ↔ A.HasFiniteLength := by
  classical
  constructor
  · rintro ⟨n, X, hX, hi, eq⟩
    have hvex : ∀ i, ∃ v : X i, v ≠ 0 := fun i => by
      have := nontrivial_of_isIrreducible (hi i)
      exact exists_ne 0
    choose v hv using hvex
    choose U hU using fun i => (X i).isSmooth (v i)
    obtain ⟨J, hJU, hJ, _⟩ := TestFunction.commonCompactOpenBiInvariance G ∅ (Finset.univ.inf U)
    have hdet (D : SmoothRep.{0,g,r} ℂ G) (hD : D.IsIrreducible) (hDA : IsSubquotient D A) :
        ∃ w : D, w ∈ fixedVectors D.representation J.toSubgroup ∧ w ≠ 0 := by
      obtain ⟨i, ⟨e⟩⟩ := subquotient_of_distribution_sum μ ha hX hi eq hD hDA
      have hJi : J ≤ U i := hJU.trans (Finset.inf_le (Finset.mem_univ i))
      have hj : v i ∈ fixedVectors (X i).representation J.toSubgroup :=
        fun k => hU i ⟨k, hJi k.property⟩
      exact ⟨e.symm (v i), map_mem_fixedVectors e.symm.toIntertwiningMap hj,
        fun h => hv i (e.symm.toLinearEquiv.map_eq_zero_iff.mp h)⟩
    have := ha.2 J
    exact (compactOpenDetectionConsequences G A J hJ hdet).2.2.2
  · intro hf
    obtain ⟨n, X, hX, hi, _, he⟩ := exists_irreducible_subquotients_distribution_sum A ha hf
    exact ⟨n, X, hX, hi, he μ⟩

/-- Finite length is invariant under equality of admissible characters. -/
theorem finiteLength_of_distribution_eq (ha : A.IsAdmissible) (hb : B.IsAdmissible)
    (hf : A.HasFiniteLength) (he : distribution μ A.representation ha = distribution μ B.representation hb) :
    B.HasFiniteLength := by
  obtain ⟨n, X, hX, hi, hs⟩ := (finiteExpansion_iff μ ha).mpr hf
  exact (finiteExpansion_iff μ hb).mp ⟨n, X, hX, hi, he.symm.trans hs⟩

end Langlands.Character
