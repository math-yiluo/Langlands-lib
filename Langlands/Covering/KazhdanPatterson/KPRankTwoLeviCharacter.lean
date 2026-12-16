import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviBasis
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InducedInnerProductIntegrable
  Langlands.Global.RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
local notation "H" => AdelicGroupPoints F G
local notation "D" => AdelicGroupPoints F M
local notation "D₁" => normOneSubgroup F M
local notation "δ" => parameterPower F P (halfModulusParameter F P)

/-- The unitary part of normalized induction. The character is trivial on
the split component and on the rational points of the Levi. -/
def IsInducingCharacter (v : H → ℂ) (χ : D →* ℂˣ) : Prop :=
  Continuous (fun a => (χ a : ℂ)) ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
    (∀ a ∈ canonicalSubgroup F M, χ a = 1) ∧ (∀ a ∈ AdelicGroupPoints.rationalSubgroup F M, χ a = 1) ∧
    ∀ a g, v (map F P G p (map F M P l a) * g) =
      δ (map F M P l a) * (χ a : ℂ) * v g

omit [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] in
private theorem projection_split (hM : IsConnectedReductive M) (a : canonicalSubgroup F M) :
    canonicalNormOneProjection hM a.val = 1 := by
  obtain ⟨z,rfl⟩ := (positiveCentreEquiv F M hM).surjective a
  let e := intrinsicNormOneDecomposition F M hM
  have hz : e (z,1) = (positiveCentreEquiv F M hM z).val := by
    change (positiveCentreEquiv F M hM z).val * (1 : D) = _
    rw [mul_one]
  change (e.symm _).2 = 1
  rw [← hz, ContinuousMulEquiv.symm_apply_apply]

variable {p iU l}

/-- Extend a norm-one character by the canonical projection and restore the
half modulus using split equivariance. -/
theorem LeviEigenform.inducingCharacter (hM : IsConnectedReductive M) {v : H → ℂ}
    (he : LeviEigenform p l v) (hs : IsSplitComponentEquivariant p l v)
    (hv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) v) :
    ∃ χ, IsInducingCharacter p l v χ := by
  by_cases hz : v = 0
  · subst v
    exact ⟨1, continuous_const, by simp, by simp, by simp, by simp⟩
  obtain ⟨c,hc,hu⟩ := he
  let pr := canonicalNormOneProjection hM
  let χ := c.toHomUnits.comp pr
  have hpr : Continuous pr := continuous_snd.comp (intrinsicNormOneDecomposition F M hM).symm.continuous
  have htrans (a : D) (g : H) : v (map F P G p (map F M P l a) * g) =
      δ (map F M P l a) * (χ a : ℂ) * v g := by
    obtain ⟨z,hz⟩ := exists_canonicalSubgroup_mul_projection hM a
    have hval : v (map F P G p (map F M P l (pr a)) * g) = (χ a : ℂ) * v g :=
      congrFun (hu (pr a)).2 g
    conv_lhs => rw [hz, map_mul, map_mul, mul_assoc, hs _ z.property, hval]
    have hδ : δ (map F M P l a) = δ (map F M P l z.val) := by
      conv_lhs => rw [hz, parameterPower_map_mul_right _ l (pr a).property]
    rw [hδ, mul_assoc]
  refine ⟨χ,hc.comp hpr,fun a => (hu (pr a)).1,?_,?_,htrans⟩
  · intro a ha
    exact (congrArg c.toHomUnits (projection_split hM ⟨a,ha⟩)).trans (map_one _)
  · intro a ha
    obtain ⟨g,hg⟩ := Function.ne_iff.mp hz
    change v g ≠ 0 at hg
    have hδ := parameterPower_map_of_mem_normOne (halfModulusParameter F P) l
      (rationalSubgroup_le_normOneSubgroup F M ha)
    have h := htrans a g
    have hr : map F P G p (map F M P l a) ∈ parabolicLeviRationalImage F p l := by
      rw [← map_comp_apply l p]
      obtain ⟨b,rfl⟩ := ha
      exact ⟨b,rfl⟩
    rw [hv _ (Subgroup.mem_sup_right hr), hδ, one_mul] at h
    exact Units.ext (mul_right_cancel₀ hg (h.symm.trans (one_mul _).symm))

variable [IsAffine G.X.left] [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}

/-- Twisting multiplies the inducing character by the parameter character. -/
theorem IsInducingCharacter.twist (hK : IsIwasawaCompact p K) {v : H → ℂ} {χ : D →* ℂˣ}
    (h : IsInducingCharacter p l v χ) (lam : ComplexCharacterParameter F P) (a : D) (g : H) :
    hK.parameterTwist v lam (map F P G p (map F M P l a) * g) =
      δ (map F M P l a) * (χ a : ℂ) * parameterPower F P lam (map F M P l a) *
        hK.parameterTwist v lam g := by
  rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist, h.2.2.2.2,
    hK.heightPower_map_mul]
  ring

/-- Normalized transformation on a product of a unipotent and a Levi point. -/
theorem IsInducingCharacter.twist_unipotent_mul (hK : IsIwasawaCompact p K)
    (hU : IsUnipotent U) {v : H → ℂ} {χ : D →* ℂˣ} (h : IsInducingCharacter p l v χ)
    (hv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) v)
    (lam : ComplexCharacterParameter F P) {u : H} (hu : u ∈ parabolicUnipotentImage F p iU)
    (a : D) (g : H) :
    hK.parameterTwist v lam (u * map F P G p (map F M P l a) * g) =
      δ (map F M P l a) * (χ a : ℂ) * parameterPower F P lam (map F M P l a) *
        hK.parameterTwist v lam g := by
  rw [mul_assoc u, hK.isLeftInvariantUnder_parameterTwist iU l hU hv lam u
    (Subgroup.mem_sup_left hu), h.twist hK]

end Langlands.KazhdanPatterson.RankTwoMoments
