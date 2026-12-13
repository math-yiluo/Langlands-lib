import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Finite bounds for central translates of distributions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis

variable {ι : Type*}

/-- A uniformly bounded family in finite dimension has a finite subset controlling
all linear observations, with the same constant for every observation. -/
theorem exists_finite_linear_bound {r : ℕ} (u : ι → Fin r → ℂ)
    (hu : ∀ i j, ‖u i j‖ ≤ 1) :
    ∃ (s : Set ι) (C : ℝ), s.Finite ∧ 0 ≤ C ∧
      ∀ (L : (Fin r → ℂ) →ₗ[ℂ] ℂ) (A : ℝ), 0 ≤ A → (∀ i ∈ s, ‖L (u i)‖ ≤ A) →
        ∀ i, ‖L (u i)‖ ≤ C * A := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range u)
  have : Finite b := hli.finite
  let : Fintype b := Fintype.ofFinite b
  choose a ha using fun i : b => (show ∃ j, u j = i.val from hb i.property)
  let W := Submodule.span ℂ (Set.range (fun i : b => i.val))
  let B : Module.Basis b ℂ W := Module.Basis.span hli
  let T (i : b) := (B.coord i).toContinuousLinearMap
  refine ⟨Set.range a, ∑ i, ‖T i‖, Set.finite_range a,
    Finset.sum_nonneg (fun i _ => (T i).opNorm_nonneg), ?_⟩
  intro L A _ hL j
  have hw : u j ∈ W := by
    change u j ∈ Submodule.span ℂ (Set.range ((↑) : b → Fin r → ℂ))
    rw [Subtype.range_coe, hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  let w : W := ⟨u j, hw⟩
  have hw1 : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hu j)
  have he : L (u j) = ∑ i, B.repr w i * L (u (a i)) := by
    have h := congrArg (L.comp W.subtype) (B.sum_repr w).symm
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul, ha]
    exact congrArg (fun t => B.repr w i * L t) (Module.Basis.coe_span_apply hli i)
  rw [he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  have hc : ‖B.repr w i‖ ≤ ‖T i‖ := (T i).unit_le_opNorm w hw1
  exact mul_le_mul hc (hL _ (Set.mem_range_self i)) (norm_nonneg _) (T i).opNorm_nonneg

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A scalar central action on an irreducible subquotient is an eigenvalue on
the ambient admissible representation, by restriction to a fixed-vector space. -/
theorem hasEigenvalue_of_subquotient_scalar (J S : SmoothRep.{0, 0, 0} ℂ G)
    (hJ : J.IsAdmissible) (hS : S.IsIrreducible) (hsub : SmoothRep.IsSubquotient S J)
    (z : Subgroup.center G) (a : ℂ) (ha : ∀ v, S.representation z.val v = a • v) :
    Module.End.HasEigenvalue (J.representation z.val) a := by
  obtain ⟨P, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hsub
  have hP := isAdmissible_of_injective (SmoothRep.hom i) hi hJ
  have : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) S.representation.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : S)
  obtain ⟨v, rfl⟩ := hq w
  obtain ⟨K, hK⟩ := P.isSmooth v
  let W := fixedVectors P.representation K.toSubgroup
  have : Module.Finite ℂ W := hP.2 K
  have hpres : ∀ x ∈ W, P.representation z.val x ∈ W := by
    intro x hx k
    change P.representation (k : G) (P.representation z.val x) = _
    rw [← Module.End.mul_apply, ← map_mul, (Subgroup.mem_center_iff.mp z.property (k : G)),
      map_mul, Module.End.mul_apply, show P.representation (k : G) x = x from hx k]
  let A : Module.End ℂ W := (P.representation z.val).restrict hpres - a • LinearMap.id
  have hns : ¬ Function.Surjective A := by
    intro hs
    obtain ⟨x, hx⟩ := hs ⟨v, hK⟩
    have he : P.representation z.val x.val - a • x.val = v := congrArg Subtype.val hx
    apply hw
    rw [← he, map_sub, map_smul, (SmoothRep.hom q).isIntertwining, ha, sub_self]
  have hker : LinearMap.ker A ≠ ⊥ := fun he =>
    hns (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp he))
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
  have he : P.representation z.val x.val = a • x.val :=
    sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := SmoothRep.hom i x.val)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [← (SmoothRep.hom i).isIntertwining, he, map_smul]
  · intro hx'
    exact hx0 (Subtype.ext (hi (hx'.trans (map_zero _).symm)))

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A fixed finite subfamily bounds every central translate of the character
distribution, with a constant independent of the test function and Haar measure. -/
def HasFiniteCentralTraceBound (J : SmoothRep.{0, 0, 0} ℂ G) (hJ : J.IsAdmissible)
    (z : ι → Subgroup.center G) : Prop :=
  ∃ (s : Set ι) (C : ℝ), s.Finite ∧ 0 ≤ C ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (f : SchwartzBruhat G) (b : ℂ) (A : ℝ), 0 ≤ A →
      (∀ i ∈ s, ‖b * Character.distribution μ J.representation hJ
        (Hecke.TestFunction.leftTranslate (z i).val f)‖ ≤ A) →
      ∀ i, ‖b * Character.distribution μ J.representation hJ
        (Hecke.TestFunction.leftTranslate (z i).val f)‖ ≤ C * A

/-- The uniform estimate uses the unit disc only for eigenvalues. Nilpotent parts
do not contribute to the sum of character distributions. -/
theorem hasFiniteCentralTraceBound_of_eigenvalues (J : SmoothRep.{0, 0, 0} ℂ G)
    (hJ : J.IsAdmissible) (hfl : J.HasFiniteLength) (z : ι → Subgroup.center G)
    (hz : ∀ i a, Module.End.HasEigenvalue (J.representation (z i).val) a → ‖a‖ ≤ 1) :
    HasFiniteCentralTraceBound J hJ z := by
  classical
  obtain ⟨r, S, hS, hir, hsub, hsum⟩ :=
    Character.exists_irreducible_subquotients_distribution_sum J hJ hfl
  choose χ hχ using fun j =>
    (admissibleSchur_centralCharacter (S j).representation (hS j) (hir j)).exists
  let u : ι → Fin r → ℂ := fun i j => (χ j (z i) : ℂ)
  have hu : ∀ i j, ‖u i j‖ ≤ 1 := fun i j => hz i _
    (hasEigenvalue_of_subquotient_scalar J (S j) hJ (hir j) (hsub j) (z i) _ ((hχ j).2 _))
  obtain ⟨s, C, hs, hC, hbound⟩ := exists_finite_linear_bound u hu
  refine ⟨s, C, hs, hC, ?_⟩
  intro μ _ f b A hA
  let L : (Fin r → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => b * ∑ j, x j * Character.distribution μ (S j).representation (hS j) f
      map_add' := by intro x y; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        exact mul_left_comm _ _ _ }
  have he (i : ι) : b * Character.distribution μ J.representation hJ
      (Hecke.TestFunction.leftTranslate (z i).val f) = L (u i) := by
    rw [hsum μ, LinearMap.sum_apply]
    refine congrArg (b * ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact BaseChange.distribution_leftTranslate_of_scalar μ (S j).representation (hS j)
      (z i).val _ ((hχ j).2 _) f
  simp_rw [he]
  exact hbound L A hA

end Langlands.KazhdanPatterson
