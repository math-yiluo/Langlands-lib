import Langlands.Covering.KazhdanPatterson.KPRankTwoDeterminantTwist
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
open Filter

section Transfer
variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
local notation "H" => AdelicGroupPoints F G
local notation "D" => AdelicGroupPoints F M

/-- A continuous unitary group character trivial on rational points and
on all images of adelic unipotent groups. -/
def IsAutomorphicTwist (ω : H →* ℂˣ) : Prop :=
  Continuous (fun g => (ω g : ℂ)) ∧ (∀ g, ‖(ω g : ℂ)‖ = 1) ∧
    (∀ g : RationalGroupPoints F G, ω (rational F G g) = 1) ∧
    ∀ {V : GroupScheme (Spec (CommRingCat.of F))}, IsUnipotent V → ∀ (j : V ⟶ G)
      (u : AdelicGroupPoints F V), ω (map F V G j u) = 1

/-- Pointwise multiplication by the value of the group character. -/
def characterMultiple (ω : H →* ℂˣ) (v : H → ℂ) (g : H) : ℂ := (ω g : ℂ) * v g

variable {ω : AdelicGroupPoints F G →* ℂˣ}

theorem IsAutomorphicTwist.norm_characterMultiple (h : IsAutomorphicTwist ω)
    (v : H → ℂ) (g : H) : ‖characterMultiple ω v g‖ = ‖v g‖ := by
  rw [characterMultiple, norm_mul, h.2.1, one_mul]

/-- The same twist on compactly supported tests. -/
def IsAutomorphicTwist.test (h : IsAutomorphicTwist ω) (f : C_c(H, ℂ)) : C_c(H, ℂ) :=
  (⟨_, h.1⟩ : C(H, ℂ)) • f

variable [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] [LocallyOfFiniteType P.X.hom] in
theorem IsAutomorphicTwist.convolution (h : IsAutomorphicTwist ω)
    (lam : ComplexCharacterParameter F P) (f : C_c(H, ℂ)) (v : H → ℂ) :
    hK.inducedConvolution lam f (characterMultiple ω v) =
      characterMultiple ω (hK.inducedConvolution lam (h.test f) v) := by
  funext g
  unfold characterMultiple IsIwasawaCompact.inducedConvolution
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have he : h.test f y = (ω y : ℂ) * f y := rfl
  simp only [he, IsIwasawaCompact.inducedRightTranslate, IsIwasawaCompact.parameterTwist,
    map_mul, Units.val_mul]
  ring

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] [LocallyOfFiniteType P.X.hom] in
theorem IsAutomorphicTwist.integral (h : IsAutomorphicTwist ω)
    (iU : U ⟶ P) {V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine V.X.left]
    (hV : IsUnipotent V) (j : V ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (v : H → ℂ) (lam : ComplexCharacterParameter F P) (g : H) :
    hK.intertwiningIntegral iU j w (characterMultiple ω v) lam g =
      (ω g : ℂ) * hK.intertwiningIntegral iU j w v lam g := by
  unfold IsIwasawaCompact.intertwiningIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  let a := (Quotient.out x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j))
  obtain ⟨u,hu⟩ : ∃ u, map F V G j u = a.val := a.property
  have he : ω ((innerAdelicPoint F G w)⁻¹ * a.val * g) = ω g := by
    rw [map_mul, map_mul, ← hu, h.2.2.2 hV, map_inv, innerAdelicPoint_eq_rational, h.2.2.1,
      inv_one, one_mul, one_mul]
  unfold IsIwasawaCompact.intertwiningIntegrand IsIwasawaCompact.parameterTwist characterMultiple
  rw [he, mul_assoc]

omit [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] in
theorem IsAutomorphicTwist.intertwining (h : IsAutomorphicTwist ω)
    [IsAffine U.X.left] (iU : U ⟶ P) [IsClosedImmersion (iU ≫ p).hom.hom.left]
    (hU : IsUnipotent U) (l : M ⟶ P) (c : M ⟶ M) (pr : P ⟶ M)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (v : H → ℂ) (lam : ComplexCharacterParameter F P) :
    hK.intertwiningOperator hK iU l iU c pr w (characterMultiple ω v) lam =
      characterMultiple ω (hK.intertwiningOperator hK iU l iU c pr w v lam) := by
  funext g
  unfold IsIwasawaCompact.intertwiningOperator
  rw [h.integral hK iU hU (iU ≫ p) w v lam g, characterMultiple, mul_left_comm]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsClosedImmersion p.hom.hom.left] in
/-- Removing a character that restricts to the inducing character leaves
the half-modulus transformation law. -/
theorem IsInducingCharacter.remove_twist {φ : H → ℂ} {χ : D →* ℂˣ}
    (hχ : IsInducingCharacter p l φ χ)
    (he : ∀ m, χ m = ω (map F P G p (map F M P l m))) :
    IsInducingCharacter p l (characterMultiple ω⁻¹ φ) 1 := by
  refine ⟨continuous_const, fun _ => norm_one, fun _ _ => rfl, fun _ _ => rfl, fun a g => ?_⟩
  simp only [characterMultiple, MonoidHom.inv_apply, map_mul, Units.val_inv_eq_inv_val,
    Units.val_mul, hχ.2.2.2.2, he, MonoidHom.one_apply, Units.val_one, mul_one]
  field_simp

end Transfer
open Langlands.GroupScheme.GeneralLinear Langlands.Global.GeneralLinearStandardFamily
  Langlands.GeneralLinear.BlockShape

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin 2) 𝕜
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := smoothStatement (Fin 2) 𝕜
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
local notation "H" => AdelicGroupPoints F G

theorem BorelDeterminantType.exists_twist {S : Langlands.Global.StandardIndex F
    (groupScheme (Fin 2) (CommRingCat.of F)) (family F 2).i (family F 2).ν}
    (hS : S.val = ∅) {φ : H → ℂ} (hφ : BorelDeterminantType S φ) :
    ∃ (ω : H →* ℂˣ) (v : H → ℂ), IsAutomorphicTwist ω ∧ φ = characterMultiple ω v ∧
      IsInducingCharacter ((family F 2).p S) ((family F 2).l S) v 1 := by
  have : S = J := Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  subst S
  obtain ⟨χ,ξ,hχ,hn,he⟩ := hφ
  obtain ⟨hc,hr⟩ := determinant_character_properties F (ξ := ξ) hχ he
  let ω := ξ.comp (ordinaryDeterminant F).toMonoidHom
  refine ⟨ω, characterMultiple ω⁻¹ φ, ?_, ?_, hχ.remove_twist he⟩
  · refine ⟨hc.comp (ordinaryDeterminant F).continuous, fun g => hn _, fun g => ?_,
      fun {V} hV j u => ?_⟩
    · change ξ (ordinaryDeterminant F (rational F G g)) = 1
      rw [ordinaryDeterminant_rational, hr]
    · change ξ (ordinaryDeterminant F (map F V G j u)) = 1
      rw [ordinaryDeterminant_unipotent F hV, map_one]
  · funext g
    simp only [characterMultiple, MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]

end Langlands.KazhdanPatterson.RankTwoMoments
