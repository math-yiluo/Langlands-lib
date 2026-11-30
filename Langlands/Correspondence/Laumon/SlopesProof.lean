import Langlands.Correspondence.Laumon.Slopes
import Langlands.Representation.FiniteImageSplitting
import Langlands.LinearAlgebra.InternalDecompositionExact
import Langlands.LocalFactor.Ramification.Herbrand.IntegerUpperGroups
import Langlands.Correspondence.Laumon.SlopesFiniteLevel
import Langlands.Correspondence.Laumon.WildImageFiniteProof

/-!
# Properties of the ℓ-adic slope decomposition

This module proves `SlopesExactStatement` (`slopesExact`). It derives the properties of
Laumon's slope summands `V_μ` listed there from two inputs about a single representation `V`:
the summands form an internal direct sum with finitely many nonzero members, and wild inertia
acts on `V` with finite image. Stability under the acting group, the positive-slope condition
`V_μ^{G^μ} = 0`, the tameness criterion, functoriality and exactness along short exact
sequences then follow from the definitions, from averaging over finite images, and from linear
algebra of compatible internal decompositions. The two inputs come from
`WildImageFiniteStatement`, proved by `wildImageFinite`, and from the finite-level analysis of
`Langlands.Correspondence.Laumon.SlopesFiniteLevel`.
-/

noncomputable section

universe uK uΩ uH uV

open ValuativeRel
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia
  absoluteFiniteRestriction localAbsoluteUpperRamificationGroup_le_localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.FiniteImageSplitting

namespace Langlands.Henniart.Laumon

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- `G^{μ+}` is normal: it is the closure of a supremum of normal subgroups. -/
instance upperPlusRamificationGroup_normal (μ : ℝ) :
    (upperPlusRamificationGroup K Ω μ).Normal := by
  have : (⨆ (v : ℝ) (_ : μ < v), localAbsoluteUpperRamificationGroup K Ω v).Normal :=
    Subgroup.iSup_normal _
  exact Subgroup.is_normal_topologicalClosure _

variable {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

theorem mem_slopeSupport {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H} {μ : ℝ} :
    μ ∈ slopeSupport f A ↔ slopeSummand f A μ ≠ ⊥ :=
  Iff.rfl

/-- Intertwiners carry slope summands into slope summands. -/
theorem slopeSummand_map_le {A B : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (φ : A.representation.IntertwiningMap B.representation) (μ : ℝ) :
    (slopeSummand f A μ).map φ.toLinearMap ≤ slopeSummand f B μ := by
  unfold slopeSummand
  split_ifs with h0 hpos
  · exact map_fixedVectors_le φ _
  · exact (Submodule.map_inf_le _).trans
      (inf_le_inf (map_fixedVectors_le φ _) (map_coinvariantsKer_le φ _))
  · rw [Submodule.map_bot]

/-- Every slope summand is stable under the acting group. -/
theorem apply_mem_slopeSummand (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    (μ : ℝ) (h : H) {v : A} (hv : v ∈ slopeSummand f A μ) :
    A.representation h v ∈ slopeSummand f A μ := by
  unfold slopeSummand at hv ⊢
  split_ifs at hv ⊢ with h0 hpos
  · exact apply_mem_fixedVectors h hv
  · exact ⟨apply_mem_fixedVectors h hv.1, apply_mem_coinvariantsKer h hv.2⟩
  · rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]

/-- If wild inertia acts with finite image, a positive-slope summand has no nonzero vector
fixed by `G^μ`: `V_μ ⊆ I(G^μ)`, and `I(G^μ)` is a complement of `V^{G^μ}`. -/
theorem slopeSummand_inf_fixedVectors_eq_bot
    {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (hfin : (A.representation '' ((localWildInertia K Ω).comap f : Set H)).Finite)
    {μ : ℝ} (hμ : 0 < μ) :
    slopeSummand f A μ ⊓
      fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω μ).comap f) = ⊥ := by
  have hsub : (((localAbsoluteUpperRamificationGroup K Ω μ).comap f : Subgroup H) : Set H) ⊆
      ((localWildInertia K Ω).comap f : Subgroup H) := fun h hh =>
    localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hμ hh
  have hc := isCompl_fixedVectors_coinvariantsKer (hfin.subset (Set.image_mono hsub))
  rw [slopeSummand, ite_eq_right hμ.ne', ite_eq_left hμ]
  exact le_bot_iff.1 ((inf_le_inf_right _ inf_le_right).trans hc.disjoint.symm.le_bot)

/-- Tameness criterion: wild inertia acts trivially exactly when every slope is `0`. -/
theorem forall_wild_trivial_iff_slopeSupport_subset
    {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (hint : DirectSum.IsInternal (slopeSummand f A)) :
    (∀ h : H, f h ∈ localWildInertia K Ω → A.representation h = 1) ↔
      slopeSupport f A ⊆ {0} := by
  constructor
  · intro htame μ hμ
    rw [mem_slopeSupport] at hμ
    rw [Set.mem_singleton_iff]
    by_contra hne
    apply hμ
    unfold slopeSummand
    rw [ite_eq_right hne]
    split_ifs with hpos
    · have hbot : Representation.Coinvariants.ker (A.representation.comp
          ((localAbsoluteUpperRamificationGroup K Ω μ).comap f).subtype) = ⊥ :=
        coinvariantsKer_eq_bot_iff.2 fun g hg =>
          htame g (localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hpos hg)
      rw [hbot, inf_bot_eq]
    · rfl
  · intro hsupp h hh
    have hall : ∀ μ : ℝ, μ ≠ 0 → slopeSummand f A μ = ⊥ := fun μ hμ => by
      by_contra hne
      exact hμ (hsupp ((mem_slopeSupport f).2 hne))
    have h0 : slopeSummand f A 0 = ⊤ := by
      rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
      refine iSup_le fun μ => ?_
      by_cases hμ : μ = 0
      · rw [hμ]
      · rw [hall μ hμ]
        exact bot_le
    rw [slopeSummand, ite_eq_left rfl] at h0
    exact fixedVectors_eq_top_iff.1 h0 h hh

/-- Along a short exact sequence `0 → A → B → C → 0` of representations whose slope summands
form internal direct sums, the sequences of slope summands are exact and their dimensions
add. -/
theorem slopeSummand_exact {A B C : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (i : A.representation.IntertwiningMap B.representation)
    (q : B.representation.IntertwiningMap C.representation)
    (hA : DirectSum.IsInternal (slopeSummand f A)) (hB : DirectSum.IsInternal (slopeSummand f B))
    (hC : DirectSum.IsInternal (slopeSummand f C))
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap) (μ : ℝ) :
    (slopeSummand f A μ).map i.toLinearMap =
        slopeSummand f B μ ⊓ LinearMap.range i.toLinearMap ∧
      (slopeSummand f B μ).map q.toLinearMap = slopeSummand f C μ ∧
      Module.finrank (PadicAlgCl ℓ) (slopeSummand f B μ) =
        Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) +
          Module.finrank (PadicAlgCl ℓ) (slopeSummand f C μ) :=
  ⟨InternalDecompositionExact.map_eq_inf_range i.toLinearMap (slopeSummand_map_le f i)
      hA.submodule_iSup_eq_top hB.submodule_iSupIndep μ,
    InternalDecompositionExact.map_eq_of_surjective q.toLinearMap (slopeSummand_map_le f q) hq
      hB.submodule_iSup_eq_top hC.submodule_iSupIndep μ,
    InternalDecompositionExact.finrank_eq_add i.toLinearMap q.toLinearMap hi hq hexact
      (slopeSummand_map_le f i) (slopeSummand_map_le f q) hA.submodule_iSup_eq_top
      hB.submodule_iSupIndep hB.submodule_iSup_eq_top hC.submodule_iSupIndep μ⟩

/-- The Swan conductor `s` is additive along a short exact sequence `0 → A → B → C → 0` of
representations whose slope summands form internal direct sums, when `A` and `C` have
finitely many slopes. -/
theorem ladicSwan_eq_add {A B C : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    (i : A.representation.IntertwiningMap B.representation)
    (q : B.representation.IntertwiningMap C.representation)
    (hA : DirectSum.IsInternal (slopeSummand f A)) (hB : DirectSum.IsInternal (slopeSummand f B))
    (hC : DirectSum.IsInternal (slopeSummand f C))
    (hfinA : (slopeSupport f A).Finite) (hfinC : (slopeSupport f C).Finite)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap) :
    ladicSwan f B = ladicSwan f A + ladicSwan f C :=
  InternalDecompositionExact.finsum_mul_finrank_eq_add (fun μ : ℝ => μ) hfinA hfinC
    fun μ => (slopeSummand_exact f i q hA hB hC hi hq hexact μ).2.2

/-- The conclusion of `SlopesExactStatement` for fixed `K`, `Ω`, `ℓ`, `H` and `f`, from four
facts about each continuous representation with a finite model: it has finitely many slopes,
its slope summands form an internal direct sum, wild inertia acts on it with finite image, and
its summands can be computed at every finite level through which wild inertia acts. -/
theorem slopesExact_of_forall [TopologicalSpace H]
    (hrep : ∀ A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H,
      IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
        (slopeSupport f A).Finite ∧ DirectSum.IsInternal (slopeSummand f A) ∧
        (A.representation '' ((localWildInertia K Ω).comap f : Set H)).Finite ∧
        ∀ L : FiniteGaloisIntermediateField K Ω,
          (∀ h : H, f h ∈ localWildInertia K Ω →
            absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1) →
          ∀ μ : ℝ, finiteSlopeSummand f L A μ = slopeSummand f A μ) :
    (∀ A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H,
        IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
          (slopeSupport f A).Finite ∧
          DirectSum.IsInternal (slopeSummand f A) ∧
          (∀ (μ : ℝ) (h : H), ∀ v ∈ slopeSummand f A μ,
            A.representation h v ∈ slopeSummand f A μ) ∧
          (∀ μ : ℝ, 0 < μ → slopeSummand f A μ ⊓
            fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω μ).comap f) =
              ⊥) ∧
          (∀ L : FiniteGaloisIntermediateField K Ω,
            (∀ h : H, f h ∈ localWildInertia K Ω →
              absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1) →
            ∀ μ : ℝ, finiteSlopeSummand f L A μ = slopeSummand f A μ) ∧
          ((∀ h : H, f h ∈ localWildInertia K Ω → A.representation h = 1) ↔
            slopeSupport f A ⊆ {0})) ∧
      (∀ (A B : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
        (φ : A.representation.IntertwiningMap B.representation),
        IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
        IsLadicContinuous ℓ B → IsLadicDefinedOverFiniteExtension ℓ B →
          ∀ μ : ℝ, (slopeSummand f A μ).map φ.toLinearMap ≤ slopeSummand f B μ) ∧
      (∀ (A B C : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
        (i : A.representation.IntertwiningMap B.representation)
        (q : B.representation.IntertwiningMap C.representation),
        IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
        IsLadicContinuous ℓ B → IsLadicDefinedOverFiniteExtension ℓ B →
        IsLadicContinuous ℓ C → IsLadicDefinedOverFiniteExtension ℓ C →
        Function.Injective i → Function.Surjective q →
        LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap →
          (∀ μ : ℝ, (slopeSummand f A μ).map i.toLinearMap =
              slopeSummand f B μ ⊓ LinearMap.range i.toLinearMap ∧
            (slopeSummand f B μ).map q.toLinearMap = slopeSummand f C μ ∧
            Module.finrank (PadicAlgCl ℓ) (slopeSummand f B μ) =
              Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) +
                Module.finrank (PadicAlgCl ℓ) (slopeSummand f C μ)) ∧
          ladicSwan f B = ladicSwan f A + ladicSwan f C) := by
  refine ⟨fun A hc hd => ?_, fun A B φ _ _ _ _ μ => slopeSummand_map_le f φ μ,
    fun A B C i q hcA hdA hcB hdB hcC hdC hi hq hexact => ?_⟩
  · obtain ⟨hfinS, hint, hfin, hcomp⟩ := hrep A hc hd
    exact ⟨hfinS, hint, fun μ h v hv => apply_mem_slopeSummand f A μ h hv,
      fun μ hμ => slopeSummand_inf_fixedVectors_eq_bot f hfin hμ, hcomp,
      forall_wild_trivial_iff_slopeSupport_subset f hint⟩
  · obtain ⟨hfinA, hA, -, -⟩ := hrep A hcA hdA
    obtain ⟨-, hB, -, -⟩ := hrep B hcB hdB
    obtain ⟨hfinC, hC, -, -⟩ := hrep C hcC hdC
    exact ⟨slopeSummand_exact f i q hA hB hC hi hq hexact,
      ladicSwan_eq_add f i q hA hB hC hfinA hfinC hi hq hexact⟩

universe u₁ u₂ u₃ u₄

/-- `WildImageFiniteStatement` implies `SlopesExactStatement`. -/
theorem slopesExactStatement_of_wildImageFinite
    (h : WildImageFiniteStatement.{u₁, u₂, u₃, u₄}) : SlopesExactStatement.{u₁, u₂, u₃, u₄} := by
  intro K _ _ _ _ Ω _ _ _ ℓ _ hℓ H _ _ f hf hP
  refine slopesExact_of_forall f fun A hc hd => ?_
  obtain ⟨⟨L, hL⟩, hfin, -⟩ := h K Ω ℓ hℓ H f hf hP A hc hd
  exact ⟨slopeSupport_finite hP hL, isInternal_slopeSummand hP hL, hfin,
    fun L' hL' μ => finiteSlopeSummand_eq_slopeSummand hP hL' μ⟩

/-- The slope summands of a continuous ℓ-adic representation with a finite model form a finite
internal direct sum of stable subspaces, compatible with finite levels, intertwiners and short
exact sequences (Laumon 1987, (2.1.2.3)–(2.1.2.5)). -/
theorem slopesExact : SlopesExactStatement.{u₁, u₂, u₃, u₄} :=
  slopesExactStatement_of_wildImageFinite wildImageFinite

end Langlands.Henniart.Laumon
