import Langlands.Global.AdelicRelativeEisensteinLevi
import Langlands.Global.AdelicAutomorphicLeviPullback
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicSquareIntegrableHeightExpansion

/-! # Automorphy of normalized nested Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J₁ J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam J₁ J)
  {K : Subgroup (AdelicGroupPoints F G)} {KM : Subgroup (AdelicGroupPoints F (fam.M J))}
  {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsG : SmoothOfRelativeDimension d G.X.hom)
  (hsM : SmoothOfRelativeDimension e (fam.M J).X.hom)

local notation "MG" => fam.l J ≫ fam.p J
local notation "mG" => map F (fam.M J) G MG
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsG
local notation "calcM" => adelicDifferentialCommutator_of_smooth F (fam.M J) hsM

/-- The normalized target Levi slices of an automorphic inducing function on the smaller
ambient parabolic are automorphic for the inner parabolic of the target Levi. -/
def NormalizedNestedLeviAutomorphyStatement : Prop :=
  J₁ ≤ J →
  IsMaximalCompactSubgroup F G K →
  IsIwasawaCompact (fam.p fam.bot) K →
  (∀ L, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  IsClosedSubgroup rho →
  (∀ a ∈ KM, mG a ∈ K) →
  ∀ (ψ : AdelicGroupPoints F G → ℂ) (k : K),
    fam.IsAutomorphicOn hsG (K.comap (ofInfinite F G).toMonoidHom) rho J₁ ψ →
    IsAutomorphicFunctionOn F (fam.M J) hsM calcM (parabolicQuotientSubgroup F t.p t.iU t.l)
      (KM.comap (ofInfinite F (fam.M J)).toMonoidHom) (rho.restrict MG)
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val)

set_option maxHeartbeats 3900000 in
theorem normalizedNestedLeviAutomorphy : t.NormalizedNestedLeviAutomorphyStatement rho hsG hsM (KM := KM) (K := K) := by
  intro hle hKmax hbot hKLevi hrho hcompact ψ k hψ
  let hK₁ := fam.isIwasawaCompact_of_bot hbot J₁
  let hKJ := fam.isIwasawaCompact_of_bot hbot J
  let : IsClosedImmersion (fam.p J₁).hom.hom.left := fam.isClosedImmersion_p J₁
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let : IsClosedImmersion (t.inclusion ≫ fam.p J).hom.hom.left := by rw [t.inclusion_comp]; infer_instance
  let lam := -halfModulusParameter F (fam.P J)
  let mu := parameterRestrict t.inclusion lam
  let f := hK₁.parameterTwist ψ mu
  have hf : fam.IsAutomorphicOn hsG (K.comap (ofInfinite F G).toMonoidHom) rho J₁ f :=
    parameterTwistAutomorphy_of_centerFinite
      (parameterTwistCenterFiniteReduction parabolicLeviCenterRestriction)
      F G fam J₁ K hK₁ hKmax hbot hKLevi rho hsG hrho ψ hψ mu
  let Γ := parabolicQuotientSubgroup F (fam.p J₁) (fam.iU J₁) (fam.l J₁)
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  have hM : IsRationalLeviSubgroup (fam.l J) := (fam.isCompatible J).levi
  have hUJ := fam.isUnipotentRadical J
  have hUJ₁ := fam.isUnipotentRadical J₁
  have hsplit := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive hUJ
  have hrad : parabolicUnipotentImage F (fam.p J) (fam.iU J) ≤ Γ := by
    rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_sup_left ((fam.radical_le_of_le hle) _ ⟨a, rfl⟩)
  have hinner := t.ambientParabolicHom_comp
  have hΓ : ∀ a ∈ parabolicQuotientSubgroup F t.p t.iU t.l, mG a ∈ Γ := by
    change parabolicQuotientSubgroup F t.p t.iU t.l ≤ Γ.comap (mG).toMonoidHom
    apply sup_le
    · intro a ha
      apply Subgroup.mem_sup_left
      have h := t.radical_map_mem a ha
      rwa [t.inclusion_comp] at h
    · rintro _ ⟨a, rfl⟩
      apply rationalImage_le_parabolicQuotientSubgroup (fam.p J₁) (fam.iU J₁) (fam.l J₁)
        (fam.isCompatible J₁).levi hUJ₁
      change mG (map F t.M (fam.M J) (t.l ≫ t.p) (rational F t.M a)) ∈ _
      have hm : (t.l ≫ t.p) ≫ MG = (t.l ≫ t.ambientParabolicHom) ≫ fam.p J₁ := by
        calc
          _ = t.l ≫ (t.p ≫ fam.l J) ≫ fam.p J := by simp only [Category.assoc]
          _ = _ := by simp only [← hinner, Category.assoc, t.inclusion_comp]
      rw [← map_comp_apply_of_hom, hm]
      exact rationalImage_comp_le _ _ ⟨a, rfl⟩
  have hcompactInf : ∀ a ∈ KM.comap (ofInfinite F (fam.M J)).toMonoidHom,
      (fam.M J).affinePointsTarget MG (CommAlgCat.of F (InfiniteAdeleRing F)) a ∈
        K.comap (ofInfinite F G).toMonoidHom := by
    intro a ha
    change ofInfinite F G _ ∈ K
    rw [← map_ofInfinite]
    exact hcompact _ ha
  have hAuto := automorphicLeviPullback (p := fam.p J) (fam.l J) (fam.iU J) hsG calcG hsM calcM rho
    fam.connectedReductive (fam.isCompatible J).parabolic hUJ hM hsplit Γ _ _ _ hrad hΓ hcompactInf
    k.val ((hKmax.mem_iff k.val).mp k.property).1 f hf
  convert hAuto using 1
  funext m
  have hh : hK₁.heightPower mu (mG m * k.val) =
      parameterPower F (fam.P J) lam (map F (fam.M J) (fam.P J) (fam.l J) m) := by
    obtain ⟨q, c, hc, hq⟩ := hK₁.exists_eq (mG m * k.val)
    have hq' : map F (fam.P J) G (fam.p J)
        (map F (fam.P J₁) (fam.P J) t.inclusion q) * c = mG m * k.val := by
      rw [← map_comp_apply_of_hom, t.inclusion_comp, hq]
    have he : hK₁.heightPower mu (mG m * k.val) = hKJ.heightPower lam (mG m * k.val) := by
      simp only [IsIwasawaCompact.heightPower, hK₁.height_eq hc hq, hKJ.height_eq hc hq', mu,
        complexParameterPairing_parameterRestrict, characterLog_map]
    rw [he, IsIwasawaCompact.heightPower, hKJ.height_eq k.property
      (congrArg (· * k.val) (map_comp_apply_of_hom (p := fam.p J) (fam.l J) m).symm)]
    rfl
  change normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val = hK₁.parameterTwist ψ mu (mG m * k.val)
  rw [normalizedLeviValue, ← map_comp_apply_of_hom, IsIwasawaCompact.parameterTwist, hh, mul_comm]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
