import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.GroupScheme.Rational.StandardLeviTwistedRootSupport
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-! # Strict signs of Weyl-transported source root coefficients -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme Langlands.Group.RelativeWeylIndexing
  Langlands.Aubert.General.RationalPointFamily

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)

local notation "Root" => SimpleRoot fam.i fam.ν
local notation "W" => schemeWeylCharacterAction fam.i

/-- The simple roots of the inducing Levi that are omitted by the source intersection. -/
abbrev ProperSourceRoot (w : b.Index) : Type u :=
  {α : Root // α.val ∈ I.val ∧ α.val ∉ (b.sourceIndex w).val}

omit [NumberField F] in
/-- Each omitted source simple root is sent to a positive root with a nonzero coefficient
at some simple root outside the target Levi. -/
theorem exists_nonnegative_weylRoot_coefficients [Fintype Root] (w : b.Index)
    (α : b.ProperSourceRoot w) :
    ∃ n : Root → ℕ, W w.val α.val.val = ∑ β : Root, n β • β.val ∧
      ∃ β : Root, β.val ∉ J.val ∧ 0 < n β := by
  classical
  let P := fam.simpleRootsOfIndex I
  let Q := fam.simpleRootsOfIndex J
  have hP : rootSet fam.i fam.ν P = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hQ : rootSet fam.i fam.ν Q = J.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)
  have hα : α.val ∈ P := by
    apply (val_mem_rootSet fam.i fam.ν P α.val).mp
    rw [hP]
    exact α.property.1
  have hwα : W w.val α.val.val ∈ positiveRelativeRoots fam.i fam.ν :=
    (b.realizes.2.2.1 w.val α.val).mp
      (((minimalityLengthCriterion_proof b.system) Q P w.val).mp w.property |>.2 α.val hα)
  obtain ⟨n, hn⟩ := (AddSubmonoid.mem_closure_iff_of_fintype).mp
    (positiveRelativeRoots_subset_closure_simpleRelativeRoots fam.i fam.ν hwα)
  refine ⟨n, hn, ?_⟩
  obtain ⟨ζ, hζ, _, _⟩ := (fam.isCompatible J).realization
  have hζ' : IsStandardCocharacter fam.i fam.ν (rootSet fam.i fam.ν Q) ζ := hQ ▸ hζ
  by_contra! h
  let ev := (latticePairing fam.T).flip ζ
  have hzero : latticePairing fam.T (W w.val α.val.val) ζ = 0 := by
    change ev (W w.val α.val.val) = 0
    rw [hn, map_sum]
    apply Finset.sum_eq_zero
    intro β _
    rw [map_nsmul]
    by_cases hβ : β.val ∈ J.val
    · change n β • latticePairing fam.T β.val ζ = 0
      rw [hζ.2.1 β.val hβ, smul_zero]
    · rw [Nat.eq_zero_of_le_zero (h β hβ), zero_smul]
  have hm := (b.realizes.mem_intersectionSubset_iff_pairing_eq_zero fam.generic hζ' w.val α.val).mpr
    ⟨hα, hzero⟩
  exact α.property.2 ((val_mem_rootSet fam.i fam.ν _ α.val).mpr hm)

/-- The Weyl transport of a strictly negative combination of omitted source roots has
nonpositive simple-root coefficients and a strictly negative one outside the target Levi. -/
def BruhatStrictRootCoefficientStatement [Fintype Root] (w : b.Index)
    [Fintype (b.ProperSourceRoot w)] : Prop :=
  b.sourceIndex w ≠ I →
  ∀ d : b.ProperSourceRoot w → ℝ, (∀ α, d α < 0) →
  ∃ c : Root → ℝ, (∀ β, c β ≤ 0) ∧ (∃ β : Root, β.val ∉ J.val ∧ c β < 0) ∧
    ∀ H : characterLattice fam.T →+ ℝ,
      (∑ α : b.ProperSourceRoot w, d α * H (W w.val α.val.val)) = ∑ β : Root, c β * H β.val

omit [NumberField F] in
/-- Choose nonnegative simple-root coefficients for the images of the omitted roots and
sum them with the source weights. A single image outside the target Levi gives strictness. -/
theorem bruhatStrictRootCoefficient [Fintype Root] (w : b.Index)
    [Fintype (b.ProperSourceRoot w)] :
    b.BruhatStrictRootCoefficientStatement w := by
  classical
  intro hw d hd
  choose n hsum hstrict using b.exists_nonnegative_weylRoot_coefficients w
  have hproper : ¬ I.val ⊆ (b.sourceIndex w).val :=
    fun hle => hw (le_antisymm (b.sourceIndex_le w) hle)
  obtain ⟨a, ha, has⟩ := Set.not_subset.mp hproper
  let α₀ : b.ProperSourceRoot w := ⟨⟨a, I.property ha⟩, ha, has⟩
  obtain ⟨β₀, hβ₀, hn₀⟩ := hstrict α₀
  let c (β : Root) := ∑ α : b.ProperSourceRoot w, d α * (n α β : ℝ)
  have hnonpos (β : Root) (α : b.ProperSourceRoot w) : d α * (n α β : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hd α).le (Nat.cast_nonneg _)
  refine ⟨c, fun β => Finset.sum_nonpos (fun α _ => hnonpos β α), ⟨β₀, hβ₀, ?_⟩, ?_⟩
  · have h := Finset.sum_lt_sum (s := Finset.univ) (f := fun α => d α * (n α β₀ : ℝ))
      (g := fun _ => 0) (fun α _ => hnonpos β₀ α)
      ⟨α₀, Finset.mem_univ _, mul_neg_of_neg_of_pos (hd α₀) (Nat.cast_pos.mpr hn₀)⟩
    simpa only [c, Finset.sum_const_zero] using h
  · intro H
    calc
      _ = ∑ α : b.ProperSourceRoot w, ∑ β : Root, d α * ((n α β : ℝ) * H β.val) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hsum α, map_sum, Finset.mul_sum]
        simp only [map_nsmul, nsmul_eq_mul]
      _ = _ := by
        simp only [c, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
