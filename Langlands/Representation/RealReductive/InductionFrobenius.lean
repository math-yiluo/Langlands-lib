import Langlands.Analysis.Local.CompactFrobeniusTransform
import Langlands.Representation.Archimedean.IntertwinerMultiplicity
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.GlobalCharacterStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityStatement
import Langlands.Representation.RealReductive.InductionKTypeTransferStatement

/-!
# Frobenius reciprocity bound for normalized parabolic induction

For a parabolic pair `P` with `M = P.zeroLeviSubgroup`, `K = R.maximalCompact` and a continuous
matrix representation `τ` of `K`, a `K`-intertwiner `T` from `τ` to `Ind_P(σ ⊗ e^ν)` gives the
family `fⱼ = T(eⱼ)` in the compact picture `L²(K, σ.Space)`, and its Frobenius transform
`x ↦ ∫_K ∑ⱼ (τ(k) x)ⱼ fⱼ(k) dk` is a `K ∩ M`-intertwiner from `τ|_{K ∩ M}` to `σ`. The transform
is injective, so `dim Hom_K(τ, Ind σ) ≤ dim Hom_{K ∩ M}(τ|_{K ∩ M}, σ)` (Knapp 1986, proof of
Proposition 8.4, printed p. 207). Consequences: admissibility of `σ` for `K ∩ M` gives
admissibility of every `Ind_P(σ ⊗ e^ν)`, and a multiplicity bound `C dim` for `σ` gives the same
bound for every `Ind_P(σ ⊗ e^ν)`.
-/

set_option autoImplicit false

open MeasureTheory Module Langlands.Archimedean
open scoped Matrix

universe u v w

namespace Langlands.RealReductive

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The inclusion `K ∩ M → K` of the maximal compact subgroup of `M = P.zeroLeviSubgroup`
(`zeroLevi_maximalCompact`). -/
def zeroLeviCompactInclusion : P.zeroLevi.maximalCompact →* R.maximalCompact where
  toFun m := ⟨((m : P.zeroLeviSubgroup) : G), Subgroup.mem_subgroupOf.mp (by
    rw [← zeroLevi_maximalCompact]
    exact m.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_zeroLeviCompactInclusion (m : P.zeroLevi.maximalCompact) :
    ((P.zeroLeviCompactInclusion m : R.maximalCompact) : G) = ((m : P.zeroLeviSubgroup) : G) :=
  rfl

theorem continuous_zeroLeviCompactInclusion : Continuous P.zeroLeviCompactInclusion :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable {P} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

theorem coeFn_sum_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ} (c : Fin d → ℂ) (f : Fin d → Lp E 2 μ) :
    ⇑(∑ j, c j • f j) =ᵐ[μ] fun y => ∑ j, c j • f j y := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => c j • f j,
    ae_all_iff.mpr fun j => Lp.coeFn_smul (c j) (f j)] with y h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h2 j

/-- **`K` acts on the induced space by left translation** in `L²(K, σ.Space)`, at every
exponent `ν`. -/
theorem coeFn_normalizedInductionRep_maximalCompact (k : R.maximalCompact)
    (f : P.normalizedInductionSpace σ ν) :
    ((P.normalizedInductionRep σ ν (k : G) f : P.normalizedInductionSpace σ ν) :
        Lp σ.Space 2 R.maximalCompactHaar) =ᵐ[R.maximalCompactHaar]
      fun y => (f : Lp σ.Space 2 R.maximalCompactHaar) (k⁻¹ * y) := by
  set L : Lp σ.Space 2 R.maximalCompactHaar →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
    (Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (k⁻¹ * ·)
      (measurePreserving_mul_left R.maximalCompactHaar k⁻¹)).toContinuousLinearMap with hL
  have hop : (fun f : P.normalizedInductionSpace σ ν =>
      ((P.normalizedInductionRep σ ν (k : G) f : P.normalizedInductionSpace σ ν) :
        Lp σ.Space 2 R.maximalCompactHaar)) =
      fun f : P.normalizedInductionSpace σ ν => L (f : Lp σ.Space 2 R.maximalCompactHaar) := by
    refine (P.denseRange_normalizedInductionEmbed σ ν).equalizer
      (continuous_subtype_val.comp (P.normalizedInductionRep σ ν (k : G)).continuous)
      (L.continuous.comp continuous_subtype_val) ?_
    funext F
    simp only [Function.comp_apply]
    rw [normalizedInductionRep_embed, coe_normalizedInductionEmbed,
      coe_normalizedInductionEmbed]
    rw [Lp.ext_iff]
    have h1 := coeFn_normalizedInductionRestrict P σ ν (P.normalizedInductionTranslation σ ν k F)
    have h2 : (L (P.normalizedInductionRestrict σ ν F) : R.maximalCompact → σ.Space)
        =ᵐ[R.maximalCompactHaar] fun y => P.normalizedInductionRestrict σ ν F (k⁻¹ * y) :=
      Lp.coeFn_compMeasurePreserving _ _
    have h3 := (measurePreserving_mul_left R.maximalCompactHaar k⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_normalizedInductionRestrict P σ ν F)
    refine h1.trans (Filter.EventuallyEq.trans ?_ (h2.trans h3).symm)
    refine Filter.Eventually.of_forall fun y => ?_
    simp [normalizedInductionTranslation_apply]
  have h := congrFun hop f
  rw [h]
  exact Lp.coeFn_compMeasurePreserving _ _

variable {d : ℕ}

/-- The family `fⱼ = T(eⱼ)` in `L²(K, σ.Space)` of a linear map `T` into the induced space. -/
def intertwinerFamily (T : (Fin d → ℂ) →ₗ[ℂ] P.normalizedInductionSpace σ ν) (j : Fin d) :
    Lp σ.Space 2 R.maximalCompactHaar :=
  (T fun i => if j = i then 1 else 0 : Lp σ.Space 2 R.maximalCompactHaar)

theorem coe_apply_eq_sum_intertwinerFamily
    (T : (Fin d → ℂ) →ₗ[ℂ] P.normalizedInductionSpace σ ν) (x : Fin d → ℂ) :
    (T x : Lp σ.Space 2 R.maximalCompactHaar) =
      ∑ j, x j • intertwinerFamily T j := by
  rw [LinearMap.pi_apply_eq_sum_univ T x]
  simp [intertwinerFamily]

theorem intertwinerFamily_mem_compact
    (T : (Fin d → ℂ) →ₗ[ℂ] P.normalizedInductionSpace σ ν) (j : Fin d) :
    intertwinerFamily T j ∈ P.normalizedInductionCompact σ :=
  P.normalizedInductionSpace_le_compact σ ν (T fun i => if j = i then 1 else 0).2

theorem intertwinerFamily_equivariant {τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ}
    {T : (Fin d → ℂ) →ₗ[ℂ] P.normalizedInductionSpace σ ν}
    (hT : T ∈ intertwiners (P.normalizedInduction σ ν).action R.maximalCompact d τ)
    (k : R.maximalCompact) (x : Fin d → ℂ) :
    (fun y => ∑ j, (τ k *ᵥ x) j • intertwinerFamily T j y) =ᵐ[R.maximalCompactHaar]
      fun y => ∑ j, x j • intertwinerFamily T j (k⁻¹ * y) := by
  have h1 := coeFn_sum_smul (τ k *ᵥ x) (intertwinerFamily T)
  have hTk : T (τ k *ᵥ x) = P.normalizedInductionRep σ ν k (T x) := hT k x
  rw [← coe_apply_eq_sum_intertwinerFamily, hTk] at h1
  have h2 := coeFn_normalizedInductionRep_maximalCompact k (T x)
  have h3 := coeFn_sum_smul x (intertwinerFamily T)
  rw [← coe_apply_eq_sum_intertwinerFamily] at h3
  have h3' := (measurePreserving_mul_left R.maximalCompactHaar k⁻¹).quasiMeasurePreserving.ae_eq_comp
    h3
  exact h1.symm.trans (h2.trans h3')

theorem intertwinerFamily_mul_inv (T : (Fin d → ℂ) →ₗ[ℂ] P.normalizedInductionSpace σ ν)
    (m : P.zeroLevi.maximalCompact) (j : Fin d) :
    (fun y => intertwinerFamily T j (y * (P.zeroLeviCompactInclusion m)⁻¹))
      =ᵐ[R.maximalCompactHaar]
      fun y => σ.action (m : P.zeroLeviSubgroup) (intertwinerFamily T j y) := by
  have hk : (((P.zeroLeviCompactInclusion m)⁻¹ : R.maximalCompact) : G) ∈ P.zeroLeviSubgroup := by
    simp only [Subgroup.coe_inv, coe_zeroLeviCompactInclusion]
    exact P.zeroLeviSubgroup.inv_mem (m : P.zeroLeviSubgroup).2
  have h := (mem_normalizedInductionCompact_iff (intertwinerFamily T j)).mp
    (intertwinerFamily_mem_compact T j) _ hk
  have he : (⟨(((P.zeroLeviCompactInclusion m)⁻¹ : R.maximalCompact) : G), hk⟩ :
      P.zeroLeviSubgroup)⁻¹ = (m : P.zeroLeviSubgroup) := by
    ext
    simp
  rw [he] at h
  exact h

variable (σ ν)

/-- **The Frobenius transform of `K`-intertwiners**: `T ↦ (x ↦ ∫_K ∑ⱼ (τ(k) x)ⱼ T(eⱼ)(k) dk)`,
from `Hom_K(τ, Ind_P(σ ⊗ e^ν))` to `Hom_{K ∩ M}(τ|_{K ∩ M}, σ)`. -/
noncomputable def compactFrobenius (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
    (hτ : Continuous τ) :
    intertwiners (P.normalizedInduction σ ν).action R.maximalCompact d τ →ₗ[ℂ]
      intertwiners σ.action P.zeroLevi.maximalCompact d (τ.comp P.zeroLeviCompactInclusion) where
  toFun T := ⟨CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily T.1),
    fun m x => by
      rw [MonoidHom.comp_apply]
      exact CompactFrobenius.frobenius_mulVec R.maximalCompactHaar τ hτ _ _ _
        (fun j => intertwinerFamily_mul_inv T.1 m j) x⟩
  map_add' S T := by
    apply Subtype.ext
    show CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily (S + T).1) =
      CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily S.1) +
        CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily T.1)
    rw [← CompactFrobenius.frobenius_add]
    rfl
  map_smul' c T := by
    apply Subtype.ext
    show CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily (c • T).1) =
      c • CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily T.1)
    rw [← CompactFrobenius.frobenius_smul]
    rfl

theorem compactFrobenius_injective (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
    (hτ : Continuous τ) : Function.Injective (compactFrobenius σ ν τ hτ) := by
  refine (injective_iff_map_eq_zero _).mpr fun T hT => ?_
  have h0 : CompactFrobenius.frobenius R.maximalCompactHaar τ hτ (intertwinerFamily T.1) = 0 :=
    congrArg Subtype.val hT
  have hf : ∀ i, intertwinerFamily T.1 i = 0 := fun i =>
    CompactFrobenius.eq_zero_of_frobenius_eq_zero R.maximalCompactHaar τ hτ _
      (intertwinerFamily_equivariant T.2) h0 i
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  have hx := coe_apply_eq_sum_intertwinerFamily (T := T.1) x
  simp only [hf, smul_zero, Finset.sum_const_zero] at hx
  exact Subtype.ext hx

/-- **Frobenius reciprocity bound**: `Hom_K(τ, Ind_P(σ ⊗ e^ν))` embeds in
`Hom_{K ∩ M}(τ|_{K ∩ M}, σ)`, for every exponent `ν`. -/
theorem finiteDimensional_intertwiners_normalizedInduction
    (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    [FiniteDimensional ℂ
      (intertwiners σ.action P.zeroLevi.maximalCompact d (τ.comp P.zeroLeviCompactInclusion))] :
    FiniteDimensional ℂ (intertwiners (P.normalizedInduction σ ν).action R.maximalCompact d τ) ∧
      finrank ℂ (intertwiners (P.normalizedInduction σ ν).action R.maximalCompact d τ) ≤
        finrank ℂ
          (intertwiners σ.action P.zeroLevi.maximalCompact d (τ.comp P.zeroLeviCompactInclusion)) :=
  ⟨FiniteDimensional.of_injective _ (compactFrobenius_injective σ ν τ hτ),
    LinearMap.finrank_le_finrank_of_injective (compactFrobenius_injective σ ν τ hτ)⟩

/-- **Admissibility of normalized induction**: if `σ` is admissible for `K ∩ M`, then every
`Ind_P(σ ⊗ e^ν)` is admissible for `K`. -/
theorem isAdmissible_normalizedInduction
    (hσ : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact) :
    Langlands.Archimedean.IsAdmissible (P.normalizedInduction σ ν).action R.maximalCompact := by
  intro d τ hτ
  have := hσ d (τ.comp P.zeroLeviCompactInclusion)
    (hτ.comp P.continuous_zeroLeviCompactInclusion)
  exact (finiteDimensional_intertwiners_normalizedInduction σ ν τ hτ).1

/-- **The `K`-type multiplicity bound passes to normalized induction**: a bound `C dim τ` for
the `K ∩ M`-types of `σ` gives the bound `C dim τ` for the `K`-types of every
`Ind_P(σ ⊗ e^ν)`. -/
theorem hasKTypeMultiplicityBound_normalizedInduction (C : ℝ)
    (hC : HasKTypeMultiplicityBound P.zeroLevi σ C) :
    HasKTypeMultiplicityBound R (P.normalizedInduction σ ν) C := by
  intro d τ hτ _
  obtain ⟨hfd, hle⟩ := intertwiners_bound_of_irreducible σ.action P.zeroLevi.maximalCompact C hC d
    (τ.comp P.zeroLeviCompactInclusion) (hτ.comp P.continuous_zeroLeviCompactInclusion)
  obtain ⟨hfd', hle'⟩ := finiteDimensional_intertwiners_normalizedInduction σ ν τ hτ
  exact ⟨hfd', le_trans (by exact_mod_cast hle') hle⟩

/-- Normalized induction from an irreducible unitary representation of `M` is admissible at
every exponent. -/
theorem isAdmissible_normalizedInduction_of_isIrreducible (hu : σ.IsUnitary)
    (hirr : σ.IsIrreducible) :
    Langlands.Archimedean.IsAdmissible (P.normalizedInduction σ ν).action R.maximalCompact :=
  isAdmissible_normalizedInduction σ ν
    (P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hirr hu)

end ParabolicPair

/-- **Admissibility and `K`-type bounds pass to normalized induction**, at every exponent. -/
theorem inductionKTypeTransferStatement : InductionKTypeTransferStatement.{u, v, w} :=
  fun _ _ _ _ _ _ _ _ _ _ _ P σ ν =>
    ⟨P.isAdmissible_normalizedInduction σ ν, P.hasKTypeMultiplicityBound_normalizedInduction σ ν⟩

/-- **Clause (c) of `InductionBasicStatement` from the multiplicity bound for irreducible
unitary representations**: for irreducible unitary `σ`, one constant `C` bounds the `K`-type
multiplicities of `Ind_P(σ ⊗ e^ν)` for every `ν`, and each of these is admissible. -/
theorem inductionTypeBound_of_irreducibleUnitaryMultiplicity
    (hF : IrreducibleUnitaryMultiplicityStatement.{u, v, w}) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (hu : σ.IsUnitary)
    (hirr : σ.IsIrreducible) :
    ∃ C : ℝ, ∀ ν : P.ComplexDual,
      let induced := P.normalizedInduction σ ν
      Langlands.Archimedean.IsAdmissible induced.action R.maximalCompact ∧
        HasKTypeMultiplicityBound R induced C := by
  obtain ⟨hadm, C, hC⟩ := hF 𝔸 P.zeroLeviSubgroup P.zeroLevi σ hu hirr
  exact ⟨C, fun ν => ⟨P.isAdmissible_normalizedInduction σ ν hadm,
    P.hasKTypeMultiplicityBound_normalizedInduction σ ν C hC⟩⟩

end Langlands.RealReductive
