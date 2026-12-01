import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import Langlands.Correspondence.Laumon.CurveLocalTermsShift
import Langlands.Correspondence.Laumon.FourierWeilComparisonProof
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import Langlands.Algebra.InternalSumProjection
import Langlands.Correspondence.Laumon.ArithmeticFourierOriginFibre
import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.SlopeSummandTwist

/-!
# Reduction of the transform of an extension by zero to its inputs

This module proves `FourierZeroExtensionRanksReductionStatement` of
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`
(`fourierZeroExtensionRanks_of_inputs`): the eleven inputs named there imply
`FourierZeroExtensionRanksStatement`, Laumon's Corollaire (2.3.1.3) for `K = j_!F[1]`,
`M = FTψ(K)[-1]` and the local monodromy `V` of `F` at `∞`.

* The local monodromy `V` of `K` in degree `-1` is that of `F` (`infinityLisseMonodromy`), the
  monodromy at `∞` vanishes in the other degrees, and `dim V = r(F)`.
* `Σ_x deg(x) a_x(K) = -(r(F) + s₀(F))` (`conductorSum_zeroExtendedShift`).
* The two cases of Proposition (2.3.1.1) used: all slopes of `V` below `1`
  (`fourierZeroExtension_of_slopes_lt_one`) and all slopes above `1`
  (`fourierZeroExtension_of_slopes_gt_one`); lissity comes from Corollaire (2.3.1.2).
* Tameness at `∞` makes `V` purely of slope `0` with Swan conductor `0`
  (`slopeSummand_infinityLisseMonodromy_of_tame`, `ladicSwan_infinityLisseMonodromy_of_tame`);
  tameness at `0` gives `s₀(F) = 0` by `TameZeroSwanStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open ValuativeRel
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Restrict

variable (ℓ : ℕ) [Fact ℓ.Prime] {G H : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] (φ : H →* G)

/-- Restriction along a continuous homomorphism preserves continuity. -/
theorem isLadicContinuous_restrict (hφ : Continuous φ)
    {A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G} (hA : IsLadicContinuous ℓ A) :
    IsLadicContinuous ℓ (A.restrict φ) := by
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) A.obj) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) A.obj)
  exact Continuous.comp (X := H) (Y := G) (f := φ) (g := A.representation) hA hφ

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- Restriction preserves being defined over a finite extension of `ℚ_ℓ`. -/
theorem isLadicDefinedOverFiniteExtension_restrict
    {A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) G}
    (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (A.restrict φ) := by
  obtain ⟨L, hL, b, hb⟩ := hA
  exact ⟨L, hL, b, fun h i j => hb (φ h) i j⟩

end Restrict

section Infinity

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The local monodromy at `∞` vanishes when the pullback of `𝓗ⁿK` to the punctured trait
does. -/
theorem subsingleton_infinityMonodromy
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (hz : IsZero (infinityEndSheaf k ℓ K n)) : Subsingleton (infinityMonodromy k ℓ K n) := by
  unfold infinityMonodromy
  split_ifs with h
  · exact subsingleton_stalkSpace_of_isZero (fieldGeometricPoint (endField k) (endGenericClosure k))
      ⟨_, h⟩ hz
  · exact inferInstanceAs (Subsingleton PUnit)

omit [Fintype k] in
/-- The punctured trait at `∞` maps to `𝔾_m`, compatibly with the map to `A`. -/
theorem puncturedEndToGm_comp_ι (e : FourierEnd) :
    puncturedEndToGm k e ≫ (gmOpen k).ι = puncturedEndToLine k e :=
  IsOpenImmersion.lift_fac _ _ _

/-- The pullback of `𝓗ⁿ(j_!F[1])` to the punctured trait at `∞` is that of `𝓗ⁿ⁺¹(j_!F)` along
`η_∞ → 𝔾_m → A`. -/
def infinityEndSheafZeroExtendedIso (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (n : ℤ) :
    infinityEndSheaf k ℓ (zeroExtendedShift k ℓ F) n ≅
      (puncturedEndToGm k .infinity ≫ (gmOpen k).ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ (fourierLine k).left
          (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F) (1 + n)) :=
  (puncturedEndToLine k .infinity)^*ᵃ[ℓ].mapIso
      (curveCohomologySheafShiftIso ℓ (fourierLine k).left
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F) 1 n (1 + n) rfl) ≪≫
    eqToIso (congrArg (fun a => (a)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ (fourierLine k).left
      (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F) (1 + n)))
      (puncturedEndToGm_comp_ι k .infinity).symm)

/-- Outside degree `-1`, the pullback of `𝓗ⁿ(j_!F[1])` to the punctured trait at `∞` is zero. -/
theorem isZero_infinityEndSheaf_zeroExtendedShift (hZP : ZeroExtensionPullbackStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (n : ℤ) (hn : n ≠ -1) :
    IsZero (infinityEndSheaf k ℓ (zeroExtendedShift k ℓ F) n) :=
  ((hZP k ℓ (fourierLine k) (gmOpen k) F (puncturedEnd k .infinity)
    (puncturedEndToGm k .infinity)).1 (1 + n) (by omega)).of_iso
    (infinityEndSheafZeroExtendedIso k ℓ F n)

/-- In degree `-1`, the pullback of `𝓗⁻¹(j_!F[1])` to the punctured trait at `∞` is the
pullback of `F`. -/
theorem nonempty_infinityEndSheaf_iso (hZP : ZeroExtensionPullbackStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    Nonempty (infinityEndSheaf k ℓ (zeroExtendedShift k ℓ F) (-1) ≅
      (F.upperStar ℓ (puncturedEndToGm k .infinity)).obj) := by
  obtain ⟨e⟩ := (hZP k ℓ (fourierLine k) (gmOpen k) F (puncturedEnd k .infinity)
    (puncturedEndToGm k .infinity)).2
  exact ⟨infinityEndSheafZeroExtendedIso k ℓ F (-1) ≪≫ e⟩

end Infinity

section Monodromy

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The local monodromy at `∞` of a lisse sheaf `F` on `𝔾_m`: the monodromy of its pullback to
the punctured trait at `∞`, restricted along `completionRestriction k` to the absolute Galois
group of `k((1/x))`. -/
abbrev infinityLisseMonodromy (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ)
      Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) :=
  (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
    (F.upperStar ℓ (puncturedEndToGm k .infinity))).restrict (completionRestriction k)

/-- The pullback of `𝓗⁻¹(j_!F[1])` to the punctured trait at `∞` is lisse. -/
theorem isAdicLisseSheaf_infinityEndSheaf (hZP : ZeroExtensionPullbackStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    ProEtale.IsAdicLisseSheaf (infinityEndSheaf k ℓ (zeroExtendedShift k ℓ F) (-1)) :=
  (F.upperStar ℓ (puncturedEndToGm k .infinity)).property.of_iso
    (nonempty_infinityEndSheaf_iso k ℓ hZP F).some.symm

/-- The local monodromy at `∞` of `j_!F[1]` in degree `-1` is that of `F`. -/
theorem nonempty_infinityMonodromy_iso (hZP : ZeroExtensionPullbackStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    Nonempty (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1) ≅
      infinityLisseMonodromy k ℓ F) := by
  have hL := isAdicLisseSheaf_infinityEndSheaf k ℓ hZP F
  unfold infinityMonodromy
  split_ifs
  exact ⟨(FiniteRepresentation.restrictFunctor (completionRestriction k)).mapIso
    ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso
      (ObjectProperty.isoMk _ (nonempty_infinityEndSheaf_iso k ℓ hZP F).some))⟩

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The local monodromy of `F` at `∞` has dimension the rank of `F`. -/
theorem finrank_infinityLisseMonodromy (hLMR : LisseMonodromyRankStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    Module.finrank (PadicAlgCl ℓ) (infinityLisseMonodromy k ℓ F) = lisseRank ℓ (gmOpen k) F :=
  hLMR ℓ (gmOpen k) (endField k) (endGenericClosure k) (puncturedEndToGm k .infinity) F

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The local monodromy of `F` at `∞` is continuous. -/
theorem isLadicContinuous_infinityLisseMonodromy (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    IsLadicContinuous ℓ (infinityLisseMonodromy k ℓ F) :=
  isLadicContinuous_restrict ℓ _ (henselianCompletionGalois k).continuous
    (isLadicContinuous_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph _ _).continuous _)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The local monodromy of `F` at `∞` is defined over a finite extension of `ℚ_ℓ`. -/
theorem isLadicDefinedOverFiniteExtension_infinityLisseMonodromy
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    IsLadicDefinedOverFiniteExtension ℓ (infinityLisseMonodromy k ℓ F) :=
  isLadicDefinedOverFiniteExtension_restrict ℓ _
    (isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph _ _) _)

/-- The prime `ℓ` is invertible in the residue field `k` of `k((1/x))`. -/
theorem natCast_ne_zero_laurentSeries_residueField :
    ((ℓ : ℕ) : 𝓀[LaurentSeries k]) ≠ 0 := by
  intro h
  have h' := congrArg (Langlands.LocalField.Laurent.residueEquiv k) h
  rw [map_natCast, map_zero] at h'
  have hdvd : ringChar k ∣ ℓ := (ringChar.spec k ℓ).mp h'
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  exact (Fact.out : ringChar k ≠ ℓ)
    ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : ℓ.Prime)).mp hdvd)

/-- The slope decomposition of the local monodromy of `F` at `∞` (`slopesExact`). -/
theorem infinityLisseMonodromy_slopes (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    (slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F)).Finite ∧
      DirectSum.IsInternal (slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F)) ∧
      ((∀ σ, MonoidHom.id _ σ ∈ localWildInertia (LaurentSeries k)
          (SeparableClosure (LaurentSeries k)) →
          (infinityLisseMonodromy k ℓ F).representation σ = 1) ↔
        slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) ⊆ {0}) := by
  obtain ⟨hfin, hint, -, -, -, htame⟩ :=
    (slopesExact (LaurentSeries k) (SeparableClosure (LaurentSeries k)) ℓ
      (natCast_ne_zero_laurentSeries_residueField k ℓ)
      Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)
      (MonoidHom.id _) Topology.IsEmbedding.id (fun σ _ => ⟨σ, rfl⟩)).1
      (infinityLisseMonodromy k ℓ F) (isLadicContinuous_infinityLisseMonodromy k ℓ F)
      (isLadicDefinedOverFiniteExtension_infinityLisseMonodromy k ℓ F)
  exact ⟨hfin, hint, htame⟩

end Monodromy

section SlopeSums

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (A : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ)
    Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))

/-- A slope summand of the zero representation is zero-dimensional. -/
theorem finrank_slopeSummand_of_subsingleton [Subsingleton A] (μ : ℝ) :
    Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) A μ) = 0 := by
  have : Subsingleton (Submodule (PadicAlgCl ℓ) A) :=
    (Submodule.subsingleton_iff _).mpr inferInstance
  rw [Subsingleton.elim (slopeSummand (MonoidHom.id _) A μ) ⊥, finrank_bot]

/-- The dimensions of the slope summands add up to the dimension (Laumon (2.1.2.4)). -/
theorem finsum_finrank_slopeSummand (hfin : (slopeSupport (MonoidHom.id _) A).Finite)
    (hint : DirectSum.IsInternal (slopeSummand (MonoidHom.id _) A)) :
    ∑ᶠ μ : ℝ, (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) A μ) : ℤ) =
      Module.finrank (PadicAlgCl ℓ) A := by
  have hs : ∀ μ ∉ hfin.toFinset, slopeSummand (MonoidHom.id _) A μ = ⊥ := by
    intro μ hμ
    by_contra h
    exact hμ (hfin.mem_toFinset.mpr h)
  have h := Langlands.InternalSum.finrank_eq_sum_inf hint ⊤ (fun _ => le_top) hfin.toFinset hs
  rw [finrank_top] at h
  rw [h, Nat.cast_sum, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · exact Finset.sum_congr rfl fun μ _ => congrArg Nat.cast
      (LinearEquiv.ofEq _ _ (top_inf_eq _).symm).finrank_eq
  · intro μ hμ
    rw [Function.mem_support] at hμ
    rw [Finset.mem_coe, hfin.mem_toFinset]
    show slopeSummand _ A μ ≠ ⊥
    intro h0
    apply hμ
    rw [h0, finrank_bot, Nat.cast_zero]

/-- If all slopes lie in `I`, the slope summands with slopes in `I` add up to the dimension. -/
theorem finsum_mem_finrank_slopeSummand (hfin : (slopeSupport (MonoidHom.id _) A).Finite)
    (hint : DirectSum.IsInternal (slopeSummand (MonoidHom.id _) A)) (I : Set ℝ)
    (hI : ∀ μ ∉ I, slopeSummand (MonoidHom.id _) A μ = ⊥) :
    ∑ᶠ (μ : ℝ) (_ : μ ∈ I),
        (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) A μ) : ℤ) =
      Module.finrank (PadicAlgCl ℓ) A := by
  rw [finsum_mem_inter_support_eq' _ I Set.univ fun μ hμ => iff_of_true ?_ trivial,
    finsum_mem_univ, finsum_finrank_slopeSummand k ℓ A hfin hint]
  by_contra h
  rw [Function.mem_support, hI μ h, finrank_bot, Nat.cast_zero] at hμ
  exact hμ rfl

/-- If all slopes lie in `I`, the Swan conductor is the sum over `I`. -/
theorem finsum_mem_slope_mul_finrank (I : Set ℝ)
    (hI : ∀ μ ∉ I, slopeSummand (MonoidHom.id _) A μ = ⊥) :
    ∑ᶠ (μ : ℝ) (_ : μ ∈ I),
        μ * (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) A μ) : ℝ) =
      ladicSwan (MonoidHom.id _) A := by
  rw [finsum_mem_inter_support_eq' _ I Set.univ fun μ hμ => iff_of_true ?_ trivial,
    finsum_mem_univ, ladicSwan]
  by_contra h
  rw [Function.mem_support, hI μ h, finrank_bot, Nat.cast_zero, mul_zero] at hμ
  exact hμ rfl

/-- If no slope lies in `I`, the slope summands with slopes in `I` have total dimension `0`. -/
theorem finsum_mem_finrank_slopeSummand_eq_zero (I : Set ℝ)
    (hI : ∀ μ ∈ I, slopeSummand (MonoidHom.id _) A μ = ⊥) :
    ∑ᶠ (μ : ℝ) (_ : μ ∈ I),
        (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) A μ) : ℤ) = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun μ hμ => by rw [hI μ hμ, finrank_bot, Nat.cast_zero]

/-- If no slope lies in `I`, the Swan conductor of the part with slopes in `I` is `0`. -/
theorem finsum_mem_slope_mul_finrank_eq_zero (I : Set ℝ)
    (hI : ∀ μ ∈ I, slopeSummand (MonoidHom.id _) A μ = ⊥) :
    ∑ᶠ (μ : ℝ) (_ : μ ∈ I),
        μ * (Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) A μ) : ℝ) = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun μ hμ => by
    rw [hI μ hμ, finrank_bot, Nat.cast_zero, mul_zero]

/-- Isomorphic representations have the same vanishing slope summands. -/
theorem slopeSummand_eq_bot_iff_of_iso
    {B₁ B₂ : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ)
      Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)} (e : B₁ ≅ B₂) (μ : ℝ) :
    slopeSummand (MonoidHom.id _) B₁ μ = ⊥ ↔ slopeSummand (MonoidHom.id _) B₂ μ = ⊥ := by
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, finrank_slopeSummand_congr _ e μ]

end SlopeSums

section SignedSlopes

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The signed slope rank of `j_!F[1]` at `∞` on a set `I` of slopes is minus the dimension of
the part of `F_{η_∞}` with slopes in `I`. -/
theorem infinitySlopeRank_zeroExtendedShift (hZP : ZeroExtensionPullbackStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (I : Set ℝ) :
    infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) I =
      -∑ᶠ (μ : ℝ) (_ : μ ∈ I), (Module.finrank (PadicAlgCl ℓ)
        (slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ) : ℤ) := by
  obtain ⟨e⟩ := nonempty_infinityMonodromy_iso k ℓ hZP F
  unfold infinitySlopeRank
  rw [finsum_eq_single _ (-1 : ℤ) fun n hn => ?_]
  · rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_mul]
    congr 1
    exact finsum_congr fun μ => finsum_congr fun _ => by
      rw [finrank_slopeSummand_congr _ e μ]
  · have := subsingleton_infinityMonodromy k ℓ _ n
      (isZero_infinityEndSheaf_zeroExtendedShift k ℓ hZP F n hn)
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun μ _ => by
      rw [finrank_slopeSummand_of_subsingleton k ℓ _ μ, Nat.cast_zero], mul_zero]

/-- The signed slope Swan conductor of `j_!F[1]` at `∞` on a set `I` of slopes is minus the
Swan conductor of the part of `F_{η_∞}` with slopes in `I`. -/
theorem infinitySlopeSwan_zeroExtendedShift (hZP : ZeroExtensionPullbackStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (I : Set ℝ) :
    infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) I =
      -∑ᶠ (μ : ℝ) (_ : μ ∈ I), μ * (Module.finrank (PadicAlgCl ℓ)
        (slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ) : ℝ) := by
  obtain ⟨e⟩ := nonempty_infinityMonodromy_iso k ℓ hZP F
  unfold infinitySlopeSwan
  rw [finsum_eq_single _ (-1 : ℤ) fun n hn => ?_]
  · rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_mul]
    congr 1
    exact finsum_congr fun μ => finsum_congr fun _ => by
      rw [finrank_slopeSummand_congr _ e μ]
  · have := subsingleton_infinityMonodromy k ℓ _ n
      (isZero_infinityEndSheaf_zeroExtendedShift k ℓ hZP F n hn)
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun μ _ => by
      rw [finrank_slopeSummand_of_subsingleton k ℓ _ μ, Nat.cast_zero, mul_zero], mul_zero]

end SignedSlopes

section Line

variable (k : Type u) [Field k]

/-- `𝔾_m` has a point. -/
instance gmOpen_nonempty_points : Nonempty ↥(gmOpen k) := by
  obtain ⟨x⟩ := gmOpen_nonempty k
  have h : (gmOpen k).ι.base x ∈ Set.range (gmOpen k).ι.base := Set.mem_range_self x
  rw [Scheme.Opens.range_ι] at h
  exact ⟨⟨_, h⟩⟩

/-- The rational point `0` of `A` is its zero section. -/
theorem rationalPointHom_zero_eq : rationalPointHom k 0 = affineLine.zero k := by
  simp [rationalPointHom, affineLine.zero, AffineSpace.zeroSection]
  rfl

/-- The origin of `A` does not lie in `𝔾_m`. -/
theorem fourierPoint_zero_notMem_gmOpen : fourierPoint k 0 ∉ gmOpen k := by
  intro h
  have h1 : fourierPoint k 0 ∈ Set.range (fourierOrigin k).left.base := by
    refine ⟨IsLocalRing.closedPoint k, ?_⟩
    change (affineLine.zero k).base _ = (rationalPointHom k 0).base _
    rw [rationalPointHom_zero_eq]
  have h2 : fourierPoint k 0 ∈ Set.range (fourierPuncturedInclusion k).left.base := by
    change _ ∈ Set.range ((gmOpen k).ι).base
    rw [Scheme.Opens.range_ι]
    exact h
  exact Set.disjoint_left.mp (isCompl_fourierOrigin_punctured k).disjoint h1 h2

end Line

section Perverse

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- `j_!F[1]` is perverse. -/
theorem isCurvePerverse_zeroExtendedShift (hZPv : ZeroExtensionPerverseStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
    WeilComplex.IsCurvePerverse
      ((weilRealization k ℓ (fourierLine k)).obj (zeroExtendedShift k ℓ F)) :=
  hZPv k ℓ (fourierLine k) (gmOpen k) F

/-- The transform of `j_!F[1]` is perverse. -/
theorem isCurvePerverse_fourier_zeroExtendedShift (hZPv : ZeroExtensionPerverseStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) := by
  let : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
  obtain ⟨e, -, -⟩ := arithmeticFourierWeilComparison k ℓ ψ
  have h := (isCurvePerverse_fourierTransform_obj_iff ψ hψ _).mpr
    (isCurvePerverse_zeroExtendedShift k ℓ hZPv F)
  exact ObjectProperty.prop_of_iso _ (e.app _).symm h

end Perverse

section Conductor

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The sum `Σ deg(x) a_x(j_!F[1])` over the closed points of `A` is `-(r(F) + s₀(F))`: the
only nonzero term is at the origin, where `a_0(j_!F) = r(F) + s₀(F)`. -/
theorem conductorSum_zeroExtendedShift (hLT : LocalTermsStatement.{u})
    (hZLT : ZeroExtensionLocalTermsStatement.{u})
    (hFP : FourierLineFinitePointsStatement.{u}) (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    ∑ᶠ x : (fourierLine k).left.finitePoints, ((fourierLine k).hom.degreeOver x.1 : ℝ) *
        totalConductor k ℓ (fourierLine k) (zeroExtendedShift k ℓ F) x =
      -((lisseRank ℓ (gmOpen k) F : ℝ) +
        lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0)) := by
  obtain ⟨h0, hdeg, hout, -⟩ := hFP k
  obtain ⟨-, hin, hout', -⟩ :=
    @hZLT k _ _ ℓ _ _ (fourierLine k) _ _ _ _ _ (gmOpen k) (gmOpen_nonempty_points k) F
  rw [finsum_eq_single _ ⟨fourierPoint k 0, h0⟩ fun x hx => ?_]
  · unfold zeroExtendedShift
    rw [totalConductor_shift k ℓ _ hLT,
      (hout' ⟨_, h0⟩ (fourierPoint_zero_notMem_gmOpen k)).2.2, hdeg]
    simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      Nat.cast_one, one_mul, neg_one_mul]
    rfl
  · have hx' : x.1 ∈ gmOpen k := by
      by_contra h
      exact hx (Subtype.ext (hout x.1 h))
    unfold zeroExtendedShift
    rw [totalConductor_shift k ℓ _ hLT, (hin x hx').2.2, mul_zero, mul_zero]

end Conductor

section Tame

variable (k : Type u) [Field k] [Fintype k]

/-- Completion maps the wild inertia of `k((1/x))` into the wild inertia `endWildInertia k` of
the henselian end field: by clause 4 of `henselianCompletionRamification`, the image fixes the
constants and the roots of the uniformizer of order prime to the characteristic, which generate
the tame closure. -/
theorem completionRestriction_mem_endWildInertia
    (σ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))
    (hσ : σ ∈ localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))) :
    completionRestriction k σ ∈ endWildInertia k := by
  obtain ⟨hun, hroots⟩ := ((henselianCompletionRamification k).2.2.2.1
    (completionRestriction k σ)).mp (Subgroup.mem_map_of_mem _ hσ)
  rw [endWildInertia, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  refine AlgEquiv.eq_self_of_mem_adjoin _ ?_ hz
  rintro y (hy | ⟨N, -, hpN, hyN⟩)
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hun y
      (endConstants_le_endUnramifiedField k y hy)
  · exact hroots N hpN y hyN

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fact (ringChar k ≠ ℓ)] in
/-- If `F` is tame at `∞`, the wild inertia of `k((1/x))` acts trivially on its local monodromy
there. -/
theorem infinityLisseMonodromy_wild_trivial (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF : IsTameLisseAt k ℓ .infinity F)
    (σ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))
    (hσ : MonoidHom.id _ σ ∈
      localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))) :
    (infinityLisseMonodromy k ℓ F).representation σ = 1 :=
  LinearMap.ext fun v => hF _ (completionRestriction_mem_endWildInertia k σ hσ) v

/-- If `F` is tame at `∞`, all slopes of its local monodromy at `∞` are `0` (Laumon (2.1.4)). -/
theorem slopeSummand_infinityLisseMonodromy_of_tame (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF : IsTameLisseAt k ℓ .infinity F) (μ : ℝ) (hμ : μ ≠ 0) :
    slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ = ⊥ := by
  by_contra h
  exact hμ ((infinityLisseMonodromy_slopes k ℓ F).2.2.mp
    (infinityLisseMonodromy_wild_trivial k ℓ F hF) (show μ ∈ slopeSupport _ _ from h))

/-- If `F` is tame at `∞`, the Swan conductor of its local monodromy at `∞` is `0`. -/
theorem ladicSwan_infinityLisseMonodromy_of_tame (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF : IsTameLisseAt k ℓ .infinity F) :
    ladicSwan (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) = 0 := by
  unfold ladicSwan
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  by_cases hμ : μ = 0
  · rw [hμ, zero_mul]
  · rw [slopeSummand_infinityLisseMonodromy_of_tame k ℓ F hF μ hμ, finrank_bot, Nat.cast_zero,
      mul_zero]

end Tame

section Lissity

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- If the local monodromy `V` of `j_!F[1]` at `∞` has no part of slope `1`, the transform of
`j_!F[1]` is lisse at every closed point of `𝔾_m` (Corollaire (2.3.1.2)): such a point lies under
a rational point `a₁ ≠ 0` over a finite extension `k₁`, where `V` keeps its slope decomposition. -/
theorem isLisseAtPoint_fourier_of_mem_gmOpen (hFL : FourierLissityAtFinitePointsStatement.{u})
    (hZPv : ZeroExtensionPerverseStatement.{u})
    (hISB : FourierZeroExtensionInfinitySlopeBaseChangeStatement.{u})
    (hFP : FourierLineFinitePointsStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (h1 : slopeSummand (MonoidHom.id _)
      (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) 1 = ⊥)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 ∈ gmOpen k) :
    IsLisseAtPoint ℓ (fourierLine k).left
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) z.1 := by
  obtain ⟨k₁, _, _, _, a₁, ha₁, hz₁⟩ := (hFP k).2.2.2 z.1 z.2 hz
  have : Fact (ringChar k₁ ≠ ℓ) := ⟨by rw [← Algebra.ringChar_eq k k₁]; exact Fact.out⟩
  rw [hz₁]
  refine ((hFL k ℓ ψ hψ _ (isCurvePerverse_zeroExtendedShift k ℓ hZPv F)).1 k₁ a₁ ha₁).mpr
    (Or.inl ?_)
  rw [← Submodule.finrank_eq_zero, hISB k ℓ k₁ _ (-1) 1, h1, finrank_bot]

/-- If all slopes of `V` are `> 1`, the transform of `j_!F[1]` is lisse at every closed point of
`A`: at the origin by Corollaire (2.3.1.2), since `V_{[0,1[} = 0`. -/
theorem isLisseAtPoint_fourier_of_slopes_gt_one (hFL : FourierLissityAtFinitePointsStatement.{u})
    (hZPv : ZeroExtensionPerverseStatement.{u})
    (hISB : FourierZeroExtensionInfinitySlopeBaseChangeStatement.{u})
    (hFP : FourierLineFinitePointsStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hV : ∀ μ : ℝ, μ ≤ 1 → slopeSummand (MonoidHom.id _)
      (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) μ = ⊥)
    (z : (fourierLine k).left.finitePoints) :
    IsLisseAtPoint ℓ (fourierLine k).left
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) z.1 := by
  by_cases hz : z.1 ∈ gmOpen k
  · exact isLisseAtPoint_fourier_of_mem_gmOpen k ℓ hFL hZPv hISB hFP ψ hψ F (hV 1 le_rfl) z hz
  · rw [(hFP k).2.2.1 z.1 hz]
    exact ((hFL k ℓ ψ hψ _ (isCurvePerverse_zeroExtendedShift k ℓ hZPv F)).2).mpr
      fun μ hμ => hV μ hμ.le

end Lissity

section Transfer

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- If the cohomology sheaves of `K` restricted to an open `U` are lisse and vanish outside degree
`-1`, those of `K[-1]` are lisse and vanish outside degree `0`. -/
theorem lisse_shift_neg_one_of_open (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (U : X.Opens)
    (hL : ∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K i)))
    (hZ : ∀ i : ℤ, i ≠ -1 → IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K i))) :
    (∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ X ((shiftFunctor _ (-1 : ℤ)).obj K) i))) ∧
    ∀ i : ℤ, i ≠ 0 → IsZero ((U.ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ X ((shiftFunctor _ (-1 : ℤ)).obj K) i)) :=
  ⟨fun i => (hL (-1 + i)).of_iso
      ((U.ι)^*ᵃ[ℓ].mapIso (curveCohomologySheafShiftIso ℓ X K (-1) i (-1 + i) rfl)).symm,
    fun i hi => (hZ (-1 + i) (by omega)).of_iso
      ((U.ι)^*ᵃ[ℓ].mapIso (curveCohomologySheafShiftIso ℓ X K (-1) i (-1 + i) rfl))⟩

/-- If the cohomology sheaves of `K` are lisse and vanish outside degree `-1`, those of `K[-1]`
are lisse and vanish outside degree `0`. -/
theorem lisse_shift_neg_one (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hL : ∀ i : ℤ, ProEtale.IsAdicLisseSheaf (curveCohomologySheaf ℓ X K i))
    (hZ : ∀ i : ℤ, i ≠ -1 → IsZero (curveCohomologySheaf ℓ X K i)) :
    (∀ i : ℤ, ProEtale.IsAdicLisseSheaf
      (curveCohomologySheaf ℓ X ((shiftFunctor _ (-1 : ℤ)).obj K) i)) ∧
    ∀ i : ℤ, i ≠ 0 → IsZero (curveCohomologySheaf ℓ X ((shiftFunctor _ (-1 : ℤ)).obj K) i) :=
  ⟨fun i => (hL (-1 + i)).of_iso (curveCohomologySheafShiftIso ℓ X K (-1) i (-1 + i) rfl).symm,
    fun i hi => (hZ (-1 + i) (by omega)).of_iso
      (curveCohomologySheafShiftIso ℓ X K (-1) i (-1 + i) rfl)⟩

end Transfer

section Ranks

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The generic rank of `K[-1]` is `-r(K)`. -/
theorem genericRank_shift_neg_one (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (genericRank ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj K) : ℝ) =
      -(genericRank ℓ (fourierLine k).left K : ℝ) := by
  rw [genericRank_shift, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_one_mul, Int.cast_neg]

/-- The stalk rank of `K[-1]` at a closed point is `-r_z(K)`. -/
theorem stalkRank_shift_neg_one (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (z : (fourierLine k).left.finitePoints) :
    (stalkRank k ℓ (fourierLine k) ((shiftFunctor _ (-1 : ℤ)).obj K) z : ℝ) =
      -(stalkRank k ℓ (fourierLine k) K z : ℝ) := by
  rw [stalkRank_shift, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_one_mul, Int.cast_neg]

/-- **Slopes `< 1`.** If `V` has no slope `≥ 1`, then `M = FTψ(j_!F[1])[-1]` is lisse on `𝔾_m`
in degree `0`, `r(M) = r(F) + s₀(F)` and `r_0'(M) = s₀(F) + s(V)`. -/
theorem fourierZeroExtension_of_slopes_lt_one (hLT : LocalTermsStatement.{u})
    (hZLT : ZeroExtensionLocalTermsStatement.{u}) (hFLR : FourierLocalRankStatement.{u})
    (hFL : FourierLissityAtFinitePointsStatement.{u}) (hZPv : ZeroExtensionPerverseStatement.{u})
    (hPLO : PerverseLisseOpenStatement.{u}) (hZP : ZeroExtensionPullbackStatement.{u})
    (hLMR : LisseMonodromyRankStatement.{u})
    (hISB : FourierZeroExtensionInfinitySlopeBaseChangeStatement.{u})
    (hFP : FourierLineFinitePointsStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hV : ∀ μ : ℝ, 1 ≤ μ → slopeSummand (MonoidHom.id _)
      (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) μ = ⊥) :
    ((∀ i : ℤ, ProEtale.IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) i))) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero (((gmOpen k).ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) i))) ∧
    (genericRank ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) : ℝ) =
      lisseRank ℓ (gmOpen k) F + lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) ∧
    ∀ z : (fourierLine k).left.finitePoints, z.1 = fourierPoint k 0 →
      (stalkRank k ℓ (fourierLine k) ((shiftFunctor _ (-1 : ℤ)).obj
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) z : ℝ) =
        lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) +
          ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) := by
  obtain ⟨e⟩ := nonempty_infinityMonodromy_iso k ℓ hZP F
  obtain ⟨hfin, hint, -⟩ := infinityLisseMonodromy_slopes k ℓ F
  have hW : ∀ μ : ℝ, 1 ≤ μ →
      slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ = ⊥ := fun μ hμ =>
    (slopeSummand_eq_bot_iff_of_iso k ℓ e μ).mp (hV μ hμ)
  have hout : ∀ μ ∉ Set.Ico (0 : ℝ) 1,
      slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ = ⊥ := by
    intro μ hμ
    rcases lt_or_ge μ 0 with h | h
    · exact slopeSummand_of_neg (MonoidHom.id _) _ h
    · exact hW μ (not_lt.mp fun h' => hμ ⟨h, h'⟩)
  obtain ⟨-, hi, -, hiii, -, -, -⟩ :=
    hFLR k ℓ ψ hψ _ (isCurvePerverse_zeroExtendedShift k ℓ hZPv F)
  have ha := conductorSum_zeroExtendedShift k ℓ hLT hZLT hFP F
  have h1 : infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) = 0 := by
    rw [infinitySlopeRank_zeroExtendedShift k ℓ hZP F,
      finsum_mem_finrank_slopeSummand_eq_zero k ℓ _ (Set.Ioi 1) fun μ hμ => hW μ (le_of_lt hμ),
      neg_zero]
  have h2 : infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) = 0 := by
    rw [infinitySlopeSwan_zeroExtendedShift k ℓ hZP F,
      finsum_mem_slope_mul_finrank_eq_zero k ℓ _ (Set.Ioi 1) fun μ hμ => hW μ (le_of_lt hμ),
      neg_zero]
  have h3 : infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) (Set.Ico 0 1) =
      -(lisseRank ℓ (gmOpen k) F : ℤ) := by
    rw [infinitySlopeRank_zeroExtendedShift k ℓ hZP F,
      finsum_mem_finrank_slopeSummand k ℓ _ hfin hint _ hout,
      finrank_infinityLisseMonodromy k ℓ hLMR F]
  have h4 : infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) (Set.Ico 0 1) =
      -ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) := by
    rw [infinitySlopeSwan_zeroExtendedShift k ℓ hZP F, finsum_mem_slope_mul_finrank k ℓ _ _ hout,
      ladicSwan_congr _ e]
  have hgen : (genericRank ℓ (fourierLine k).left
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) : ℝ) =
      -((lisseRank ℓ (gmOpen k) F : ℝ) +
        lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0)) := by
    have hi' : (genericRank ℓ (fourierLine k).left
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) : ℝ) =
        -((lisseRank ℓ (gmOpen k) F : ℝ) +
          lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0)) -
          infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) +
          infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) := by
      rw [← ha]
      exact hi
    rw [hi', h1, h2, Int.cast_zero, sub_zero, add_zero]
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · have hlis := (hPLO k ℓ (fourierLine k) _
      (isCurvePerverse_fourier_zeroExtendedShift k ℓ hZPv ψ hψ F)).1 (gmOpen k)
      fun z hz => isLisseAtPoint_fourier_of_mem_gmOpen k ℓ hFL hZPv hISB hFP ψ hψ F
        (hV 1 le_rfl) z hz
    exact lisse_shift_neg_one_of_open ℓ _ _ (gmOpen k) hlis.1 hlis.2
  · rw [genericRank_shift_neg_one, hgen, neg_neg]
  · have hz' := hiii z hz
    rw [stalkRank_shift_neg_one, hz', hgen, h3, h4]
    push_cast
    ring

/-- **Slopes `> 1`.** If `V` has no slope `≤ 1`, then `M = FTψ(j_!F[1])[-1]` is lisse on `A` in
degree `0` and `r(M) = s₀(F) + s(V)`. -/
theorem fourierZeroExtension_of_slopes_gt_one (hLT : LocalTermsStatement.{u})
    (hZLT : ZeroExtensionLocalTermsStatement.{u}) (hFLR : FourierLocalRankStatement.{u})
    (hFL : FourierLissityAtFinitePointsStatement.{u}) (hZPv : ZeroExtensionPerverseStatement.{u})
    (hPLO : PerverseLisseOpenStatement.{u}) (hZP : ZeroExtensionPullbackStatement.{u})
    (hLMR : LisseMonodromyRankStatement.{u})
    (hISB : FourierZeroExtensionInfinitySlopeBaseChangeStatement.{u})
    (hFP : FourierLineFinitePointsStatement.{u}) (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hV : ∀ μ : ℝ, μ ≤ 1 → slopeSummand (MonoidHom.id _)
      (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) μ = ⊥) :
    ((∀ i : ℤ, ProEtale.IsAdicLisseSheaf
        (curveCohomologySheaf ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) i)) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero
        (curveCohomologySheaf ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) i)) ∧
    (genericRank ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))) : ℝ) =
      lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) +
        ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) := by
  obtain ⟨e⟩ := nonempty_infinityMonodromy_iso k ℓ hZP F
  obtain ⟨hfin, hint, -⟩ := infinityLisseMonodromy_slopes k ℓ F
  have hout : ∀ μ ∉ Set.Ioi (1 : ℝ),
      slopeSummand (MonoidHom.id _) (infinityLisseMonodromy k ℓ F) μ = ⊥ := fun μ hμ =>
    (slopeSummand_eq_bot_iff_of_iso k ℓ e μ).mp (hV μ (not_lt.mp hμ))
  obtain ⟨-, hi, -, -, -, -, -⟩ :=
    hFLR k ℓ ψ hψ _ (isCurvePerverse_zeroExtendedShift k ℓ hZPv F)
  have ha := conductorSum_zeroExtendedShift k ℓ hLT hZLT hFP F
  have h1 : infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) =
      -(lisseRank ℓ (gmOpen k) F : ℤ) := by
    rw [infinitySlopeRank_zeroExtendedShift k ℓ hZP F,
      finsum_mem_finrank_slopeSummand k ℓ _ hfin hint _ hout,
      finrank_infinityLisseMonodromy k ℓ hLMR F]
  have h2 : infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) =
      -ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) := by
    rw [infinitySlopeSwan_zeroExtendedShift k ℓ hZP F, finsum_mem_slope_mul_finrank k ℓ _ _ hout,
      ladicSwan_congr _ e]
  have hi' : (genericRank ℓ (fourierLine k).left
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) : ℝ) =
      -((lisseRank ℓ (gmOpen k) F : ℝ) +
        lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0)) -
        infinitySlopeRank k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) +
        infinitySlopeSwan k ℓ (zeroExtendedShift k ℓ F) (Set.Ioi 1) := by
    rw [← ha]
    exact hi
  refine ⟨?_, ?_⟩
  · have hlis := (hPLO k ℓ (fourierLine k) _
      (isCurvePerverse_fourier_zeroExtendedShift k ℓ hZPv ψ hψ F)).2
      fun z => isLisseAtPoint_fourier_of_slopes_gt_one k ℓ hFL hZPv hISB hFP ψ hψ F hV z
    exact lisse_shift_neg_one ℓ _ _ hlis.1 hlis.2
  · rw [genericRank_shift_neg_one, hi', h1, h2]
    push_cast
    ring

end Ranks

/-- **Reduction of Corollaire (2.3.1.3) to its inputs.** -/
theorem fourierZeroExtensionRanks_of_inputs :
    FourierZeroExtensionRanksReductionStatement.{u} := by
  intro hLT hZLT hFLR hFL hZPv hPLO hZP hLMR hISB hTZS hFP k _ _ ℓ _ _ ψ hψ F
  obtain ⟨e⟩ := nonempty_infinityMonodromy_iso k ℓ hZP F
  have case1 := fourierZeroExtension_of_slopes_lt_one k ℓ hLT hZLT hFLR hFL hZPv hPLO hZP hLMR
    hISB hFP ψ hψ F
  have case4 := fourierZeroExtension_of_slopes_gt_one k ℓ hLT hZLT hFLR hFL hZPv hPLO hZP hLMR
    hISB hFP ψ hψ F
  refine ⟨case1, fun hF => ?_, fun h0 hV => ?_, case4, fun h0 hV => ?_⟩
  · have hV : ∀ μ : ℝ, 1 ≤ μ → slopeSummand (MonoidHom.id _)
        (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) μ = ⊥ := fun μ hμ =>
      (slopeSummand_eq_bot_iff_of_iso k ℓ e μ).mpr
        (slopeSummand_infinityLisseMonodromy_of_tame k ℓ F hF μ (by linarith))
    have hsw : ladicSwan (MonoidHom.id _)
        (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) = 0 :=
      (ladicSwan_congr _ e).trans (ladicSwan_infinityLisseMonodromy_of_tame k ℓ F hF)
    obtain ⟨hl, hr, hs⟩ := case1 hV
    exact ⟨hl, hr, fun z hz => by rw [hs z hz, hsw, add_zero]⟩
  · obtain ⟨hl, hr, hs⟩ := case1 hV
    have h0' := hTZS k ℓ F h0
    refine ⟨hl, ?_, fun z hz => by rw [hs z hz, h0', zero_add]⟩
    rw [h0', add_zero] at hr
    exact_mod_cast hr
  · obtain ⟨⟨hl, -⟩, hr⟩ := case4 hV
    exact ⟨hl, by rw [hr, hTZS k ℓ F h0, zero_add]⟩

end Langlands.Henniart.Laumon
