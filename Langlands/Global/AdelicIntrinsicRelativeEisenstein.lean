import Langlands.Global.AdelicIntrinsicNormalizedLeviSliceL2
import Langlands.Global.AdelicRelativeEisensteinSiegelBound
import Langlands.Global.AdelicParabolicConstantTermGrowth
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicEisensteinFamilyStandardSource

/-! # Continued relative Eisenstein series and their Siegel bounds -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic AdelicSiegelFactors PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (t.inclusion ≫ fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsG : SmoothOfRelativeDimension d G.X.hom)

local notation "M" => fam.M J
local notation "MG" => fam.l J ≫ fam.p J
local notation "KM" => K.comap (ContinuousMonoidHom.toMonoidHom (map F M G MG))
local notation "low" => fam.intrinsicStandardFamily J
local notation "L" => fam.intrinsicStandardIndex J I h
local notation "GA" => AdelicGroupPoints F G
local notation "P₁" => fam.P I
local notation "Param" => ComplexCharacterParameter F P₁
local notation "RealParam" => RealCharacterParameter F P₁

private local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

omit [NumberField F] in
/-- Root presentation of the intrinsic standard parabolic for the nested pair. -/
abbrev intrinsicRootPresentation :
    ParabolicRootPresentation ((low).p L) ((low).l L) ((low).a L) :=
  ⟨⟨(low).T, (low).i, (low).ν, (L).val, (low).f L⟩, (low).isCompatible L⟩

local notation "r" => intrinsicRootPresentation (fam := fam) h

private abbrev intrinsicWeylFintype : Fintype (relativeWeylGroup (r).data.i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)

omit [NumberField F] in
private theorem intrinsicFactor_mono : Mono (CommGroupScheme.groupHom (r).data.f).hom.hom.left :=
  (r).mono_groupHom_f

/-- The regular locus for the relative series is tested on the restriction
of its ambient parameter to the intrinsic parabolic. -/
def IsIntrinsicRegularParameter (R : ℝ) (lam : Param) : Prop :=
  letI := (low).mono_i
  letI := intrinsicWeylFintype (fam := fam) h
  letI := intrinsicFactor_mono (fam := fam) h
  (r).IsRegularParameter ((low).isCompatible L |>.splitComponent.1.1.1)
    (low).maximalSplit.isSplitSubtorus.1 R
      (parameterRestrict (t.intrinsicPresentation h).ambientParabolicHom lam)

set_option maxHeartbeats 1200000 in
/-- The intrinsic continuation of an actual square-integrable relative series,
with regular equality and a uniform Siegel bound on compact unitary families. -/
def IntrinsicRelativeEisensteinStatement : Prop :=
  EisensteinImaginaryContinuationStatement →
  EisensteinUniformTemperednessStatement →
  IsIwasawaCompact (fam.p fam.bot) K →
  ∀ (hmax : IsMaximalCompactSubgroup F G K),
    (∀ A, IsMaximalCompactSubgroup F (fam.M A)
      (K.comap (map F (fam.M A) G (fam.l A ≫ fam.p A)).toMonoidHom)) →
    IsClosedSubgroup rho →
    ∀ (ψ : GA → ℂ),
      IsSquareIntegrableInducedForm K hmax.1 rho hsG
        (adelicDifferentialCommutator_of_smooth F G hsG) (fam.p I) (fam.iU I) (fam.l I) ψ →
      ∃ (S : Param → GA → ℂ) (D : Set Param),
        Set.range (imaginaryParameter F P₁) ⊆ D ∧
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => S lam g) D) ∧
        (∃ R, ∀ lam, t.IsIntrinsicRegularParameter h R lam →
          S lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) ∧
          t.HasSummableRelativeSeries (hK.parameterTwist ψ lam)) ∧
        ∀ {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] RealParam) (C : Set (Fin n → ℝ)), IsCompact C →
          ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
            IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
            ∀ (t₀ : ℝ≥0ˣ) (Ω : Set GA), IsCompact Ω →
              ∃ (m : ℕ) (B : ℝ), ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
                ∀ b ∈ weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν t₀, ∀ w ∈ Ω,
                  let g := z * positiveMap F G fam.T fam.i T₀ j b * w
                  ‖S (imaginaryParameter F P₁ (f x)) g‖ ≤
                    B * Real.sqrt (siegelModulus F G fam.T fam.i fam.ν T₀ j b) *
                      adelicLogHeight F G rho g ^ m

set_option maxHeartbeats 3600000 in
theorem intrinsicRelativeEisenstein :
    t.IntrinsicRelativeEisensteinStatement h hK rho hsG := by
  intro hcont htemp hbot hmax hKLevi hrho ψ hψ
  let t' := t.intrinsicPresentation h
  let : IsAffine t'.P.X.left := (low).affineP L
  let : LocallyOfFiniteType t'.P.X.hom := (low).finiteTypeP L
  let : IsAffine t'.M.X.left := (low).affineM L
  let : LocallyOfFiniteType t'.M.X.hom := (low).finiteTypeM L
  let : IsClosedImmersion t'.p.hom.hom.left := (low).isClosedImmersion_p L
  let : Mono (r).data.i.hom.hom.left := (low).mono_i
  let : Fintype (relativeWeylGroup (r).data.i) := intrinsicWeylFintype (fam := fam) h
  let : Mono (CommGroupScheme.groupHom (r).data.f).hom.hom.left := intrinsicFactor_mono (fam := fam) h
  let hA := (low).isCompatible L |>.splitComponent.1.1.1
  let hT := (low).maximalSplit.isSplitSubtorus.1
  let hKM := t.intrinsicPresentation_isIwasawaCompact h hbot (hKLevi J)
  let hKJ := fam.isIwasawaCompact_of_bot hbot J
  have hMK (m : AdelicGroupPoints F M) (hm : m ∈ KM) : map F M G MG m ∈ K := hm
  have hrhoM : IsClosedSubgroup (rho.restrict MG) :=
    ((fam.isCompatible J).levi.isClosedSubgroup.comp (fam.isCompatible J).parabolic.isClosedSubgroup).comp hrho
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t'.inclusion ≫ fam.p J)) ψ := by
    rw [t'.inclusion_comp]
    exact fam.isLeftInvariantUnder_rationalImage_of_le le_rfl hψ.1.1
  have hu (u : AdelicGroupPoints F (fam.U J)) (g : GA) :
      ψ (map F _ G (fam.iU J ≫ fam.p J) u * g) = ψ g := by
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp (fam.radical_le_of_le h _
      (SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩))
    change map F _ G (fam.iU I ≫ fam.p I) v = map F _ G (fam.iU J ≫ fam.p J) u at hv
    rw [← hv]
    exact hψ.1.1 _ (Subgroup.mem_sup_left ⟨v, rfl⟩) g
  have hslice := intrinsicNormalizedLeviSliceL2 h rho hsG hmax (hKLevi J) hbot hKLevi hrho ψ hψ
  obtain ⟨l, v, E, Dv, Ck, S, D, hv, hE, hC, hDimag, hmer, heval, hreg⟩ :=
    t'.relativeEisensteinContinuation hK hKM ((low).a L) (r) hA hT rho (fam.leviSmooth J)
      hcont h hKJ hmax (hKLevi J) hrhoM hMK ψ hψ.1.2.1 hψ.1.2.2.1 hrat hu hslice
  refine ⟨S, D, hDimag, hmer, hreg, ?_⟩
  intro n f C hCpt T₀ j hsetup t₀ Ω hΩ
  obtain ⟨T₁, jM, hsetupM⟩ := fam.exists_leviSiegelAlgebraicSetup J
  let fM := (realCharacterParameterPullback (F := F) t'.ambientParabolicHom).comp f
  obtain ⟨m, hbound⟩ := fam.finiteContinuationSiegelBound J rho jM htemp t'.p t'.iU t'.l ((low).a L)
    (r) hA hT t'.unipotentRadical hKM (hKLevi J) hrhoM fM C hCpt v E Dv hv hE hsetupM t₀
  let S' (x : Fin n → ℝ) := S (imaginaryParameter F P₁ (f x))
  let E' (i : Fin l) (x : Fin n → ℝ) := E i (imaginaryParameter F t'.P (fM x))
  have hf (x : Fin n → ℝ) := t'.ambientParabolicHom_imaginaryParameter (f x)
  have hex := fam.relativeEisensteinSiegelBound J hKJ rho j jM hrho hsetup hsetupM
    _ C l m S' E' Ck hC (fun x _ u y k => by
      have he := heval _ (hDimag ⟨f x, rfl⟩) u y k
      rw [hf x] at he
      exact he) t₀ hbound Ω hΩ
  exact ⟨m, hex⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
