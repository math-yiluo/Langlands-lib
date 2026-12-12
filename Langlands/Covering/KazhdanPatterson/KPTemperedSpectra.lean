import Langlands.Automorphic.CuspidalAdmissible.PolynomialRayleigh
import Langlands.Covering.KazhdanPatterson.KPTemperedMaximal
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Representation.Smooth.Admissibility.FiniteLengthReduction
import Langlands.Representation.Geometric.CentralScalarQuotient

/-! # Eigenvalues on finite-length Jacquet modules and their quotients -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open CategoryTheory Module.End

attribute [local instance] trivialCoefficientAction

section Smooth

variable {G : Type} [Group G] [TopologicalSpace G]
  {A B : SmoothRep.{0, 0, 0} ℂ G} (z : Subgroup.center G)

/-- For an admissible representation the central eigenvalue test implies the
local strict polynomial test. -/
theorem strict_of_eigenvalues (ha : A.IsAdmissible)
    (h : ∀ t, HasEigenvalue (A.representation z.val) t → ‖t‖ < 1) :
    HasStrictLocalSpectrum (A.representation z.val) := by
  intro x
  obtain ⟨K, hK⟩ := A.isSmooth x
  let W := fixedVectors A.representation K.toSubgroup
  have : FiniteDimensional ℂ W := ha.2 K
  have hL : ∀ w ∈ W, A.representation z.val w ∈ W := by
    intro w hw
    have hmem : ∀ v, v ∈ W ↔ ∀ k : K.toSubgroup, A.representation k v = v := fun v =>
      Representation.mem_invariants _ v
    rw [hmem] at hw ⊢
    intro k
    rw [← Module.End.mul_apply, ← map_mul, Subgroup.mem_center_iff.mp z.property,
      map_mul, Module.End.mul_apply, hw k]
  let L := (A.representation z.val).restrict hL
  refine ⟨L.charpoly, L.charpoly_monic, ?_,
    Automorphic.CuspidalAdmissible.aeval_charpoly_restrict_apply _ hL hK⟩
  intro t ht
  obtain ⟨v, hv⟩ := ((hasEigenvalue_iff_isRoot_charpoly L t).mpr ht).exists_hasEigenvector
  exact h t (hasEigenvalue_of_hasEigenvector (x := v.val)
    ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul), fun he => hv.2 (Subtype.ext he)⟩)

/-- An eigenvalue of a central element survives on an irreducible quotient. -/
theorem quotient_of_eigenvalue (hfin : A.HasFiniteLength) (t : ℂ)
    (ht : HasEigenvalue (A.representation z.val) t) :
    ∃ B : SmoothRep.{0, 0, 0} ℂ G, B.IsIrreducible ∧ B.IsQuotient A ∧
      ∀ b : B, B.representation z.val b = t • b := by
  let f : A ⟶ A := SmoothRep.ofHom (ScalarSubReduction.centralDefect A.representation z t)
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  have hmem : v ∈ (SmoothRep.hom f).ker := sub_eq_zero.mpr hv.apply_eq_smul
  let W := SmoothRep.kernel f
  let : Nontrivial W := ⟨⟨⟨v, hmem⟩, 0, fun he => hv.2 (congrArg Subtype.val he)⟩⟩
  have hs : W.IsSubquotient A := SmoothRep.isSubquotient_iff_exists.mpr
    ⟨W, SmoothRep.kernelι f, 𝟙 W, SmoothRep.subtype_injective _ _, fun w => ⟨w, rfl⟩⟩
  apply SmoothRep.exists_irreducible_quotient_of_scalar_subquotient z t hfin hs
  intro w
  exact Subtype.ext (sub_eq_zero.mp (show A.representation z.val w.val - t • w.val = 0 from w.property))

/-- A central scalar on an irreducible quotient already occurs as an eigenvalue. -/
theorem eigenvalue_of_quotient (hfin : A.HasFiniteLength) (hi : B.IsIrreducible)
    (hq : B.IsQuotient A) (t : ℂ) (ht : ∀ b : B, B.representation z.val b = t • b) :
    HasEigenvalue (A.representation z.val) t := by
  obtain ⟨q, hq⟩ := hq
  have h := ScalarSubReduction.centralDefect_not_injective (ρ := A.representation)
    (σ := B.representation) hfin hi z t ht (SmoothRep.hom q) hq
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨v, hv, hn⟩ := h
  exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (sub_eq_zero.mp hv), hn⟩

/-- Scalar actions descend through surjective maps. -/
theorem acts_of_quotient (hq : B.IsQuotient A) (x : G) (t : ℂ)
    (h : ∀ a : A, A.representation x a = t • a) : ∀ b : B, B.representation x b = t • b := by
  obtain ⟨f, hf⟩ := hq
  intro b
  obtain ⟨a, rfl⟩ := hf b
  rw [← Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f), h, map_smul]

end Smooth

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (π : KPGenuineSmoothRep.{0, 0} σ D.topology ε)

/-- A failure of strictness gives a genuine eigenvalue at a maximal cut. -/
theorem exists_bad_cut (hi : letI := D.topology; π.obj.IsIrreducible)
    (h : ¬ HasStrictKPMaximalJacquetSpectra σ D hn ε π) :
    letI := D.topology
    ∃ (i : Fin (r - 1)) (t : ℂ), 1 ≤ ‖t‖ ∧
      HasEigenvalue (((kpNormalizedJacquet σ D hn ε (kpMaximalJacquetShape r i)).obj π).obj.representation
        (kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape r i) 1)) t := by
  let := D.topology
  by_contra he
  apply h
  intro i
  let B := kpMaximalJacquetShape r i
  have hf := kpNormalizedJacquet_hasFiniteLength_of_isIrreducible σ D hn ε B π hi
  have ha := SmoothRep.isAdmissible_of_finiteLength_of_irreducible
    (leviPreimage_isAdmissible_of_isIrreducible σ D hn B) _ hf
  exact strict_of_eigenvalues ⟨_, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩ ha
    (fun t ht => lt_of_not_ge fun hge => he ⟨i, t, hge, ht⟩)

end Langlands.KazhdanPatterson.TemperedSummand
