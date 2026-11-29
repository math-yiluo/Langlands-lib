import Langlands.Global.AdelicEisensteinExponentLabelBounds
import Langlands.Global.CuspidalTestExpansion.PieceSeriesExponent

/-! # Subunitarity of the transported affine label of a Bruhat piece -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatPiece

open Langlands.GroupScheme AdelicGroupPoints Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "split[" j "]" => (fam.a j ≫ fam.l j)
local notation "factor[" j "]" => CommGroupScheme.groupHom (fam.f j)
local notation "nested[" h "]" => CommGroupScheme.groupHom (fam.nestedSplitComponentHom h)
local notation "A[" j "]" => CommGroupScheme.toGrp (fam.A j)
local notation "Param[" j "]" => ComplexCharacterParameter F (fam.P j)

omit [NumberField F] in
private theorem nested_comp_factor {J₁ J : Idx} (hJ : J₁ ≤ J) :
    nested[hJ] ≫ factor[J₁] = factor[J] := by
  have : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  have : Mono fam.i := (Grp.forget _).mono_of_mono_map (f := fam.i) ‹Mono fam.i.hom.hom›
  apply (cancel_mono fam.i).mp
  have h := congrArg (fun i => i ≫ fam.p J) (fam.nestedSplitComponentHom_parabolic_comp hJ)
  simpa only [Category.assoc, fam.nestedParabolicHom_comp hJ,
    (fam.isCompatible J₁).factor_comp, (fam.isCompatible J).factor_comp] using h

/-- On the outer target split component the spectral slope is a character pullback. -/
theorem exponentSlope_pullback {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁) :
    ∃ j : A[J] ⟶ fam.P I, ∀ lam : Param[I],
      parameterRestrict split[J] (pc.exponentSlope hJ π lam) = parameterRestrict j lam := by
  refine ⟨(nested[hJ] ≫ split[J₁]) ≫
    (π ≫ pc.conjugation ≫ fam.l I₁) ≫ pc.source.inclusion, fun lam => ?_⟩
  simp only [exponentSlope, LinearMap.comp_apply]
  rw [fam.parameterRestrict_nestedExponentRestrict hJ]
  change parameterRestrict (nested[hJ] ≫ split[J₁])
    (parameterRestrict (π ≫ pc.conjugation ≫ fam.l I₁) (parameterRestrict pc.source.inclusion lam)) = _
  simp only [complexCharacterParameterPullback_comp, LinearMap.comp_apply]

private theorem exists_weylSplitFactor {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) :
    ∃ k : A[J] ⟶ A[I₁],
      k ≫ fam.a I₁ = nested[hJ] ≫ fam.a J₁ ≫ pc.conjugation ∧
      k ≫ factor[I₁] = factor[J] ≫ CommGroupScheme.groupHom (normalizingAut fam.i n).inv := by
  let : IsIso pc.conjugation := pc.weylLevi.isIso
  let : IsAffineHom (fam.M I₁).X.hom := (fam.isCompatible I₁).levi.isConnectedReductive.isAffineHom
  have hcent := ((fam.isCompatible J₁).splitComponent.comp_iso (asIso pc.conjugation)).1
  obtain ⟨g, hg⟩ := (fam.isCompatible I₁).splitComponent.exists_factor
    (fam.isCompatible J₁).splitComponent.1.1.1 hcent.2
  change g ≫ fam.a I₁ = fam.a J₁ ≫ pc.conjugation at hg
  refine ⟨nested[hJ] ≫ g, by rw [Category.assoc, hg], ?_⟩
  have : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  have : Mono fam.i := (Grp.forget _).mono_of_mono_map (f := fam.i) ‹Mono fam.i.hom.hom›
  have hσinv : fam.i ≫ (G.innerIso n.val).inv =
      CommGroupScheme.groupHom (normalizingAut fam.i n).inv ≫ fam.i := by
    rw [Iso.comp_inv_eq, Category.assoc, isNormalizingPoint_normalizingAut fam.i n, ← Category.assoc]
    change fam.i = CommGroupScheme.groupHom ((normalizingAut fam.i n).inv ≫
      (normalizingAut fam.i n).hom) ≫ fam.i
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hgf : g ≫ factor[I₁] = factor[J₁] ≫
      CommGroupScheme.groupHom (normalizingAut fam.i n).inv := by
    apply (cancel_mono fam.i).mp
    simp only [Category.assoc]
    rw [(fam.isCompatible I₁).factor_comp, ← Category.assoc g (fam.a I₁), hg,
      Category.assoc, pc.weylLevi.comp_eq, ← reassoc_of% (fam.isCompatible J₁).factor_comp, hσinv]
  rw [Category.assoc, hgf, ← Category.assoc, nested_comp_factor hJ]

private theorem parameterRealPart_weylNested {I J I₁ J₁ : Idx}
    {n : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J)
    {π : fam.P J₁ ⟶ fam.M J₁} (hπ : fam.l J₁ ≫ π = 𝟙 (fam.M J₁))
    (mu : Param[I₁]) {m : ℕ} (α : Fin m → characterLattice fam.T) (c : Fin m → ℝ)
    (hmu : parameterRealPart F A[I₁] (parameterRestrict split[I₁] mu) =
      ∑ r, c r ⊗ₜ[ℤ] (fam.f I₁ ≫ α r)) :
    parameterRealPart F A[J]
        (parameterRestrict split[J] (fam.nestedExponentRestrict hJ
          (weylParameter (fam.l I₁) pc.conjugation π mu))) =
      ∑ r, c r ⊗ₜ[ℤ]
        (fam.f J ≫ schemeWeylCharacterAction fam.i (QuotientGroup.mk n) (α r)) := by
  obtain ⟨k, hk, htor⟩ := pc.exists_weylSplitFactor hJ
  have hmap : (nested[hJ] ≫ split[J₁]) ≫ π ≫ pc.conjugation ≫ fam.l I₁ =
      k ≫ split[I₁] := by
    simp only [Category.assoc, ← Category.assoc (fam.l J₁) π, hπ, Category.id_comp]
    rw [← Category.assoc k (fam.a I₁), hk, Category.assoc, Category.assoc]
  rw [fam.parameterRestrict_nestedExponentRestrict hJ]
  change parameterRealPart F A[J]
    (parameterRestrict (nested[hJ] ≫ split[J₁])
      (parameterRestrict (π ≫ pc.conjugation ≫ fam.l I₁) mu)) = _
  rw [← LinearMap.comp_apply, ← complexCharacterParameterPullback_comp, hmap,
    complexCharacterParameterPullback_comp, LinearMap.comp_apply, parameterRealPart_pullback,
    hmu, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [realCharacterParameterPullback_tmul, schemeWeylCharacterAction_mk, weylAction_apply]
  have hchar : characterRestrict k (fam.f I₁ ≫ α r) =
      fam.f J ≫ (normalizingAut fam.i n).inv ≫ α r := by
    apply Additive.toMul.injective
    change k ≫ factor[I₁] ≫ CommGroupScheme.groupHom (α r) =
      factor[J] ≫ CommGroupScheme.groupHom (normalizingAut fam.i n).inv ≫
        CommGroupScheme.groupHom (α r)
    rw [← Category.assoc k factor[I₁], htor, Category.assoc]
  exact congrArg (fun χ : rationalCharacters A[J] => c r ⊗ₜ[ℤ] χ) hchar

/-- A nonpositive simple-root expression for the real normalized source exponent
gives a subunitary raw label of the Bruhat series at every imaginary parameter. -/
def PieceSeriesExponentBoundStatement {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁) : Prop :=
  fam.l J₁ ≫ π = 𝟙 (fam.M J₁) →
  (∀ α ∈ I.val, schemeWeylCharacterAction fam.i (QuotientGroup.mk n) α ∈
    positiveRelativeRoots fam.i fam.ν) →
  ∀ (ν : Param[I₁]) {m : ℕ} (α : Fin m → characterLattice fam.T) (c : Fin m → ℝ),
    (∀ r, α r ∈ I.val) → (∀ r, c r ≤ 0) →
    parameterRealPart F A[I₁]
      (parameterRestrict split[I₁] (ν - halfModulusParameter F (fam.P I₁))) =
        ∑ r, c r ⊗ₜ[ℤ] (fam.f I₁ ≫ α r) →
    ∀ (x : RealCharacterParameter F (fam.P I)) (s : PositiveRealTorus.intrinsicSubgroup F (fam.A J)),
      fam.IsDominantSplitPoint J s →
      let a := PositiveRealTorus.positivePointMap F (fam.P J) (fam.A J) split[J] s
      ‖parameterPower F (fam.P J)
          (pc.exponentSlope hJ π (imaginaryParameter F (fam.P I) x) + pc.exponentOffset hJ π ν) a‖ ≤
        ‖fam.halfModulus J a‖

set_option maxHeartbeats 2400000 in
theorem pieceSeries_exponentBound {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁) :
    pc.PieceSeriesExponentBoundStatement hJ π := by
  intro hπ hw ν m α c hα hc hmu
  obtain ⟨j, hj⟩ := pc.exponentSlope_pullback hJ π
  exact fam.norm_parameterPower_affine_imaginary_le_halfModulus J (pc.exponentSlope hJ π)
    (fam.parameterRealPart_restrict_slope_imaginary J _ j hj)
    (fam.nestedExponentRestrict hJ
      (weylParameter (fam.l I₁) pc.conjugation π (ν - halfModulusParameter F (fam.P I₁))))
    (fun r => schemeWeylCharacterAction fam.i (QuotientGroup.mk n) (α r)) c
    (fun r => hw (α r) (hα r)) hc
    (pc.parameterRealPart_weylNested hJ hπ _ α c hmu)

end Langlands.Global.StandardParabolicFamily.StandardBruhatPiece
