import Langlands.Covering.KazhdanPatterson.CoverTwoBlockStrictConstituent
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.KPLeviDoubleCosets
import Langlands.Representation.Exponents.DependentFamilyLengthTwoMatching
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero

/-! # Length two of a reducible two-block induction on a cover

Let `π` be a smooth representation and `J` a finite family of exact functors that detect the
irreducible subquotients of `π`. If the total length of the Jacquet modules `J i π` is finite,
it is strictly monotone on the subrepresentations of `π`. If that total length is at most two,
every proper nonzero subrepresentation of `π` and the quotient by it are irreducible.

Let `ρ` be an irreducible cuspidal representation of a two-block covered Levi `M̃_I`,
`I = univ.erase a`, of a cover of `GL_{s+1}(F)`. Then the Jacquet modules of the induction
`i(ρ)` along the maximal standard parabolics detect its irreducible subquotients. Suppose
moreover the hypotheses of `maximalJacquetLength_le_two`: `ρ` has a central character, its twist
by a real block determinant character `χ_α` has a unitary central character, `ϖ ^ n ≠ 1`, and
the two numbers `E_A = (|ϖ^n|^{a+1})^{α_1}` and `E_B = (|ϖ^n|^{s-a})^{α_2}` differ. Then these
Jacquet modules have total length at most two.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.RepresentedParabolic

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {ι : Type*} [Fintype ι]
  {H : ι → Type uH} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  {J : ∀ i, SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ (H i)}

/-- An atom of the lattice of invariant subspaces gives an irreducible actual
subrepresentation. -/
theorem subrepresentation_isIrreducible_of_isAtom (A : SmoothRep.{0, uG, uV} ℂ G)
    (S : Subrepresentation A.representation) (hS : IsAtom S) :
    (SmoothRep.subrepresentation A S).IsIrreducible := by
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := A.representation)
  let N := e S
  let j : (SmoothRep.subrepresentation A S).representation.asModule →ₗ[MonoidAlgebra ℂ G] N :=
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom (SmoothRep.subtype A S))).codRestrict N (fun v => v.property)
  have hj : Function.Bijective j :=
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h),
      fun v => ⟨⟨v.val, v.property⟩, rfl⟩⟩
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact (j.isSimpleModule_iff_of_bijective hj).mpr
    (isSimpleModule_iff_isAtom.mpr ((e.isAtom_iff S).mpr hS))

/-- **Length two.** Let a finite family of exact functors detect every irreducible
subquotient of `π`, and let the total length of `π` be at most two. Then for every invariant
subspace `S ≠ 0, π`, both `S` and `π / S` are irreducible. -/
theorem isIrreducible_subrepresentation_quotient_of_dependentFamilyLength_le_two
    (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    (π : SmoothRep.{0, uG, uV} ℂ G)
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible →
      SmoothRep.IsSubquotient X π → ∃ i, Nontrivial ((J i).obj X))
    (hπ : dependentFamilyLength J π ≤ 2) (S : Subrepresentation π.representation)
    (hS0 : S ≠ ⊥) (hS1 : S ≠ ⊤) :
    (SmoothRep.subrepresentation π S).IsIrreducible ∧
      (SmoothRep.quotient π S).IsIrreducible := by
  have hfin : dependentFamilyLength J π ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hπ
  let μ : Subrepresentation π.representation → ℕ := fun S =>
    (dependentFamilyLength J (SmoothRep.subrepresentation π S)).toNat
  have hμc : ∀ S, (μ S : ℕ∞) = dependentFamilyLength J (SmoothRep.subrepresentation π S) :=
    fun S => ENat.natCast_toNat
      (ne_top_of_le_ne_top hfin (dependentFamilyLength_subrepresentation_le hJ π S))
  have hmono : StrictMono μ := fun S T hST => by
    have := dependentFamilyLength_subrepresentation_lt hJ π hdet hfin hST
    rw [← hμc, ← hμc] at this
    exact_mod_cast this
  have hbot : μ ⊥ = 0 := by
    have h := hμc ⊥
    rw [dependentFamilyLength_subrepresentation_bot hJ π] at h
    exact_mod_cast h
  have htop : μ ⊤ ≤ 2 := by
    have h := hμc ⊤
    rw [dependentFamilyLength_subrepresentation_top π] at h
    have : (μ ⊤ : ℕ∞) ≤ 2 := h ▸ hπ
    exact_mod_cast this
  have h1 : μ ⊥ < μ S := hmono (bot_lt_iff_ne_bot.mpr hS0)
  have h2 : μ S < μ ⊤ := hmono (lt_top_iff_ne_top.mpr hS1)
  refine ⟨subrepresentation_isIrreducible_of_isAtom π S ⟨hS0, fun T hT => ?_⟩,
    SmoothRep.RenardIrreducibleExistence.quotient_isIrreducible_of_isCoatom π S
      ⟨hS1, fun T hT => ?_⟩⟩
  · by_contra hT0
    have h3 : μ ⊥ < μ T := hmono (bot_lt_iff_ne_bot.mpr hT0)
    have h4 : μ T < μ S := hmono hT
    omega
  · by_contra hT1
    have h3 : μ S < μ T := hmono hT
    have h4 : μ T < μ ⊤ := hmono (lt_top_iff_ne_top.mpr hT1)
    omega

end Langlands.Aubert.General.RepresentedParabolic

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General.RepresentedParabolic (dependentFamilyLength)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ϖ : Fˣ)

/-- Normalized induction between covered standard Levis is nonzero on nonzero
representations. -/
theorem nontrivial_kpLeviInduction {I K : Finset (Fin (s + 1 - 1))} (hIK : I ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    [Nontrivial ρ] :
    letI : TopologicalSpace σ.Extension := D.topology
    Nontrivial ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨h1, h2, -, -⟩ := kpStandardLevi_topology σ D hn K
  have : Nontrivial ((SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
      (kpStandardLevi_mono σ hIK))).obj ρ) := by
    change Nontrivial ρ
    infer_instance
  exact Aubert.General.nontrivial_normalizedInduction
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
    (kpStandard_projection_continuous σ D hn hIK) _

/-- **Detection by the maximal Jacquet modules.** An irreducible subquotient `Z` of the
induction `i ρ` from the covered Levi `M̃_I`, `I = univ.erase a`, has a nonzero Jacquet module
along some maximal standard parabolic. Otherwise all proper Jacquet modules of `Z` vanish by
transitivity, so `Z` is cuspidal, and cuspidal irreducible representations do not occur in
proper inductions. -/
theorem exists_nontrivial_maximalJacquet_of_isSubquotient (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a : Finset (Fin (s + 1 - 1)))))
    (Z : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ : Finset (Fin (s + 1 - 1)))))
    (hZ : letI : TopologicalSpace σ.Extension := D.topology
      Z.IsIrreducible)
    (hsub : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.IsSubquotient Z ((kpLeviInduction.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ b : Fin s, Nontrivial ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Z) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  by_contra hcon
  push Not at hcon
  have hcusp : IsKPStandardCuspidal σ D hn Finset.univ Z := by
    intro J hJ
    obtain ⟨b, -, hb⟩ := Finset.exists_of_ssubset hJ
    have hJb : J ⊆ Finset.univ.erase b := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hb (h ▸ hx), Finset.mem_univ _⟩
    obtain ⟨e⟩ := (kpLeviParabolicStages F (s + 1) n σ D hn).1 J (Finset.univ.erase b)
      Finset.univ hJb (Finset.subset_univ _)
    have h1 : Subsingleton ((kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Z) := hcon b
    have h2 : Subsingleton ((kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1)))) ⋙
          kpLeviJacquet.{u, u} σ D hn hJb).obj Z) :=
      Aubert.General.RepresentedParabolic.subsingleton_obj_of_subsingleton
      (kpLeviJacquet_mapsShortExactIntertwiners σ D hn hJb
        (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn _ _))
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase b))).obj Z)
    exact (SmoothRep.hom_hom_surjective (e.app Z)).subsingleton
  exact not_isSubquotient_kpLeviInduction σ D hn Finset.univ (Finset.univ.erase a)
    (Finset.erase_ssubset (Finset.mem_univ a)) ρ Z hZ hcusp hsub

set_option maxHeartbeats 1000000 in
/-- **The total maximal Jacquet length is at most two.** Under the hypotheses of
`exists_jacquet_piece_values`, the lengths of the Jacquet modules `r_b (i ρ)` along the maximal
standard parabolics add up to at most two: the nonzero pieces are irreducible, and there is at
most one piece of each of the two norms. -/
theorem maximalJacquetLength_le_two (hϖ : ϖ ^ n ≠ 1) (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (z : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a))) (v : ρ),
        ρ.representation (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (EA EB : ℝ)
    (hEA : (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (a.val + 1)) ^
        α (maximalShapeFirst a) = EA)
    (hEB : (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (s - a.val)) ^
        α (maximalShapeSecond a) = EB)
    (hE : EA ≠ EB) :
    letI : TopologicalSpace σ.Extension := D.topology
    dependentFamilyLength
      (H := fun b : Fin s => kpStandardLevi σ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))
      (fun b : Fin s => kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1)))))
      ((kpLeviInduction.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ) ≤ 2 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  classical
  choose m fs d hgr hval huniq hzero using fun b : Fin s =>
    exists_jacquet_piece_values σ D hn ϖ hϖ a b ρ hρ hc ω hω α c EA EB hEA hEB hE
  have hlen : ∀ b : Fin s, repLength ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj
        ((kpLeviInduction.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj
            ρ)).representation =
      ((Finset.univ.filter fun j => d b j ≠ 0).card : ℕ∞) := by
    intro b
    rw [repLength_eq_sum_of_filtration (fs b), Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : d b j = 0
    · rw [ite_eq_right_iff.mpr fun h => absurd hj h]
      have := hzero b j hj
      exact repLength_eq_zero_iff.mpr this
    · rw [ite_eq_left_iff.mpr fun h => absurd hj h]
      exact repLength_eq_one_iff.mpr (hval b j hj).1
  have htype : ∀ b j, d b j ≠ 0 → (‖d b j‖ * EA = 1 → b = a) ∧
      (¬ ‖d b j‖ * EA = 1 → b.val + 1 = s - a.val ∧ ‖d b j‖ * EB = 1) := by
    intro b j hj
    have hnorm : ‖d b j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
    rcases (hval b j hj).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · refine ⟨fun h => absurd (mul_left_cancel₀ hnorm (h.trans h2.symm)) hE, fun _ => ⟨h1, h2⟩⟩
  unfold dependentFamilyLength
  rw [Finset.sum_congr rfl fun b _ => hlen b, ← Nat.cast_sum, ← Finset.card_sigma]
  have hcard : (Finset.univ.sigma fun b : Fin s =>
      Finset.univ.filter fun j => d b j ≠ 0).card ≤ (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn (fun x => decide (‖d x.1 x.2‖ * EA = 1))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    rintro ⟨b, j⟩ hx ⟨b', j'⟩ hy hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ,
      Finset.coe_filter, Set.mem_ofPred_eq, true_and] at hx hy
    simp only [decide_eq_decide] at hxy
    by_cases hA : ‖d b j‖ * EA = 1
    · have hA' := hxy.mp hA
      have hb := (htype b j hx.2).1 hA
      have hb' := (htype b' j' hy.2).1 hA'
      subst hb hb'
      have hEA0 : EA ≠ 0 := fun h => by rw [h, mul_zero] at hA; exact zero_ne_one hA
      obtain rfl := huniq _ j j' hx.2 hy.2 (mul_right_cancel₀ hEA0 (hA.trans hA'.symm))
      rfl
    · have hA' : ¬ ‖d b' j'‖ * EA = 1 := fun h => hA (hxy.mpr h)
      obtain ⟨hb, hB⟩ := (htype b j hx.2).2 hA
      obtain ⟨hb', hB'⟩ := (htype b' j' hy.2).2 hA'
      have hbb : b = b' := Fin.ext (by omega)
      subst hbb
      have hEB0 : EB ≠ 0 := fun h => by rw [h, mul_zero] at hB; exact zero_ne_one hB
      obtain rfl := huniq _ j j' hx.2 hy.2 (mul_right_cancel₀ hEB0 (hB.trans hB'.symm))
      rfl
  have h2 : (Finset.univ : Finset Bool).card = 2 := rfl
  rw [h2] at hcard
  exact_mod_cast hcard

/-- **Both constituents of a reducible two-block induction are irreducible.** Under the
hypotheses of `exists_jacquet_piece_values`, every invariant subspace `S ≠ 0, i ρ` of the
induction `i ρ` and the quotient by it are irreducible. -/
theorem isIrreducible_subrepresentation_quotient_kpTwoBlock (hϖ : ϖ ^ n ≠ 1) (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (z : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a))) (v : ρ),
        ρ.representation (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (EA EB : ℝ)
    (hEA : (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (a.val + 1)) ^
        α (maximalShapeFirst a) = EA)
    (hEB : (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (s - a.val)) ^
        α (maximalShapeSecond a) = EB)
    (hE : EA ≠ EB)
    (S : letI : TopologicalSpace σ.Extension := D.topology
      Subrepresentation ((kpLeviInduction.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj
          ρ).representation)
    (hS0 : S ≠ ⊥) (hS1 : S ≠ ⊤) :
    letI : TopologicalSpace σ.Extension := D.topology
    (SmoothRep.subrepresentation _ S).IsIrreducible ∧ (SmoothRep.quotient _ S).IsIrreducible := by
  let _ : TopologicalSpace σ.Extension := D.topology
  exact Aubert.General.RepresentedParabolic.isIrreducible_subrepresentation_quotient_of_dependentFamilyLength_le_two
    (H := fun b : Fin s => kpStandardLevi σ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))
    (J := fun b : Fin s => kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1)))))
    (fun b => kpLeviJacquet_mapsShortExactIntertwiners σ D hn _
      (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn _ _))
    _ (fun X hX hXπ => exists_nontrivial_maximalJacquet_of_isSubquotient σ D hn a ρ X hX hXπ)
    (maximalJacquetLength_le_two σ D hn ϖ hϖ a ρ hρ hc ω hω α c EA EB hEA hEB hE) S hS0 hS1

end Langlands.KazhdanPatterson
