import Langlands.Covering.KazhdanPatterson.CoverExponentHeight
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.KPBalancedTwistGrowth
import Langlands.Representation.Aubert.General.NormalizedInductionContinuation
import Langlands.Representation.Induction.Equivalences

/-! # Unitarity continuation and reducibility in the covered balanced family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Shahidi Aubert.General ClosedSemidirect CategoryTheory Representation Induction
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r)
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => twoBlocks r r hr hr
local notation "Q" ε:max s:max => coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr s)
local notation "χ" s:max => coveredLeviBlockRealPowerCharacter B σ (kpBalancedExponents hr s)

/-- The balanced twist at zero has the original underlying smooth action. -/
def kpBalancedZeroIso :
    letI := D.topology
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B),
      ((Q ε 0).obj A).obj ≅ A.obj := by
  letI := D.topology
  intro ε A
  apply SmoothRep.mkIso
  apply equivOfRepresentationEq
  have h : kpBalancedExponents hr 0 = fun _ => 0 := by
    funext i
    fin_cases i <;> simp [kpBalancedExponents]
  change twist (χ 0) A.obj.representation = A.obj.representation
  rw [h, coveredLeviBlockRealPowerCharacter_const, kpRealPowerCharacter, realPowerCharacter_zero,
    MonoidHom.one_comp, MonoidHom.one_comp, twist_one]

set_option maxHeartbeats 40000000 in
set_option linter.style.haveILetI false in
/-- If the square is irreducible and every positive balanced member has a
nonzero intertwiner to the opposite member, some positive member is reducible. -/
theorem exists_pos_reducible_kpBalanced_of_opposite_map :
    letI := D.topology
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B), A.obj.IsIrreducible → A.obj.IsAdmissible →
      InvariantPositiveForm A.obj.representation →
      let I := kpNormalizedInduction σ D hn ε B
      let X := fun s => (I.obj ((Q ε s).obj A)).obj
      (I.obj A).obj.IsIrreducible →
      (∀ s : ℝ, 0 < s → ∃ (f : (X s).representation.IntertwiningMap (X (-s)).representation)
        (v : X s), f v ≠ 0) →
      ∃ s : ℝ, 0 < s ∧ ¬ (X s).IsIrreducible := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : T2Space (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_t2Space F _
  letI : LocallyCompactSpace (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  letI : NonarchimedeanGroup (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  letI : T2Space σ.Extension := D.t2Space
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : MeasurableSpace σ.Extension := borel σ.Extension
  letI : BorelSpace σ.Extension := ⟨rfl⟩
  intro ε A hi ha b I X h0 hmap
  by_contra! hall
  obtain ⟨s, hs, hsu⟩ := exists_pos_not_isUnitarizable_kpBalancedTwist hr σ D hn ε A hi ha
  apply hsu
  let T := kpParabolicTriple σ D hn B
  let d := T.isSemidirectDecomposition
  let θ := trivialRadicalCharacter T
  letI : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  letI : CompactSpace (Induction.LeftQuotient T.P) := kpParabolic_compactSpace σ D hn B
  let H := kpExponentHeight σ D hn B (Nat.add_pos_left hr r) (kpBalancedExponents hr 1)
  have hU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (isLimitOfCompactSubgroups_kpRadical σ D hn B)
  let τ := inducingRepresentation d T.closed_U A.obj
  let π := fun t => smoothInduced T.P (realPowerTwist H.modulus t τ)
  let E (t : ℝ) : (π t).Equiv (X t).representation := by
    let Aₜ := ((Q ε t).obj A).obj
    have he : (fun i => t * kpBalancedExponents hr 1 i) = kpBalancedExponents hr t := by
      funext i
      fin_cases i <;> simp only [kpBalancedExponents, Fin.zero_eta, Fin.mk_one, Fin.cons_zero,
        Fin.cons_one] <;> ring
    have hχ : realPowerCharacter H.modulus t = (χ t).comp d.projection := by
      change realPowerCharacter (kpParabolicExponentModulus σ D hn B (kpBalancedExponents hr 1)) t = _
      rw [realPowerCharacter_kpParabolicExponentModulus σ D hn B, he,
        T.isSemidirectDecomposition_projection d]
    have hρ : realPowerTwist H.modulus t τ = inducingRepresentation d T.closed_U Aₜ := by
      apply MonoidHom.ext
      intro p
      apply LinearMap.ext
      intro v
      change (realPowerCharacter H.modulus t p : ℂ) •
        ((HaarModulus.closedHalfCharacter T.U T.closed_U T.P d.le_normalizer p : ℂ) •
          A.obj.representation (d.projection p) v) =
        (HaarModulus.closedHalfCharacter T.U T.closed_U T.P d.le_normalizer p : ℂ) •
          (((χ t) (d.projection p) : ℂ) • A.obj.representation (d.projection p) v)
      rw [hχ]
      exact smul_comm _ _ _
    exact (smoothInducedEquiv T.P (equivOfRepresentationEq hρ)).trans
      (SmoothRep.equivOfIso (θ.normalizedInductionIso d rfl hU Aₜ).symm)
  have haπ (t : ℝ) : IsAdmissible (π t) := by
    have hAₜ := (isAdmissible_twist_iff (χ t) A.obj.representation
      (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D (kpBalancedExponents hr t))).mpr ha
    exact isAdmissible_of_equiv (E t).symm
      (isAdmissible_kpNormalizedInduction σ D hn B ε ((Q ε t).obj A) hAₜ)
  have hi₀ : (X 0).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso
      (θ.normalizedInductionFunctor.mapIso (kpBalancedZeroIso hr σ D ε A)).symm h0
  have hiX (t : ℝ) (ht : t ∈ Set.Ici 0) : (X t).IsIrreducible := by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with h | h
    · subst h
      exact hi₀
    · exact hall t h
  have hiπ (t : ℝ) (ht : t ∈ Set.Ici 0) : (π t).IsIrreducible :=
    (isIrreducible_iff_of_equiv (E t)).mpr (hiX t ht)
  have hmaps (t : ℝ) (ht : t ∈ Set.Ici 0) : ∃ (f : (π t).IntertwiningMap (π (-t)))
      (v : SmoothFunctions T.P (realPowerTwist H.modulus t τ)), f v ≠ 0 := by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with h | h
    · subst h
      have hnt : Nontrivial (SmoothFunctions T.P (realPowerTwist H.modulus 0 τ)) := by
        have : IsSimpleModule (MonoidAlgebra ℂ σ.Extension) (π 0).asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule (π 0)).mp
            (hiπ 0 (Set.mem_Ici.mpr le_rfl))
        exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) (π 0).asModule
      obtain ⟨v, hv⟩ := exists_ne (0 : SmoothFunctions T.P (realPowerTwist H.modulus 0 τ))
      rw [neg_zero]
      exact ⟨IntertwiningMap.id _, v, hv⟩
    · obtain ⟨f, v, hv⟩ := hmap t h
      refine ⟨(E (-t)).symm.toIntertwiningMap.comp (f.comp (E t).toIntertwiningMap), (E t).symm v, ?_⟩
      change (E (-t)).symm (f ((E t) ((E t).symm v))) ≠ 0
      rw [Representation.Equiv.apply_symm_apply]
      exact fun he => hv ((E (-t)).symm.toLinearEquiv.injective (he.trans (map_zero _).symm))
  have hu := normalizedInduction_unitarizable_of_opposite_power_map d T.closed_U T.closed_P
    (kpCover_modularCharacter σ D hn) (kpParabolic_modularCharacter_eq σ D hn B) A.obj b H
    (Set.Ici 0) isPreconnected_Ici (Set.mem_Ici.mpr le_rfl) (fun t _ => haπ t) hiπ hmaps s hs.le
  exact (isUnitarizable_iff_of_equiv (E s)).mp hu

end Langlands.KazhdanPatterson
