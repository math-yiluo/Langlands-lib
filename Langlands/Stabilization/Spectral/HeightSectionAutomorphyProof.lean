import Langlands.Stabilization.Spectral.HeightSectionAutomorphy
import Langlands.Global.AdelicNormOneAutomorphicExtension
import Langlands.Global.AdelicParabolicSliceAutomorphyProof
import Langlands.Global.AdelicSquareIntegrableLeviSliceAutomorphy
import Langlands.Global.AdelicAdjunctionKernel
import Langlands.Global.AdelicSplitComponentShifts
import Langlands.Global.AdelicNormalizedLeviSlice
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.TraceFormula.TwistedDiscrete.MinimalHeightSection

/-! # Fixed-height automorphy via normalized Levi slices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

open InducedInnerProductIntegrable

section
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "H" => RealCharacterDual F P
local notation "T" => fam.A J
local notation "j" => (fam.a J ≫ fam.l J)

/-- Lift a height continuously to the positive split component, using torus coordinates. -/
private theorem exists_lift :
    ∃ S : H → AdelicGroupPoints F P, Continuous S ∧
      ∀ x, S x ∈ fam.positiveSplitComponent J ∧ characterLog F P (S x) = x := by
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  have hinj := characterRestrict_splitComponent_injective r
  have hsurj := r.isCompatible.levi.characterRestrict_bijective.2
  have hrange : (characterRestrict j).range = (characterRestrict (fam.a J)).range := by
    rw [characterRestrict_comp]
    exact SetLike.coe_injective (hsurj.range_comp (characterRestrict (fam.a J)))
  let : (characterRestrict j).range.FiniteIndex := hrange.symm ▸
    r.isCompatible.splitComponent.finiteIndex_range_characterRestrict r.isCompatible.levi.isConnectedReductive
  obtain ⟨D, hD, ⟨e⟩⟩ := r.isCompatible.splitComponent.isCentralSplitTorus.1.1
  let : Fintype D := @Fintype.ofFinite D hD
  let S := logSection F P T j hinj D e
  refine ⟨fun x => S (Multiplicative.ofAdd x), S.continuous.comp continuous_ofAdd, fun x => ?_⟩
  let a := (positiveAmbientLogEquiv F P T j hinj D e).symm (Multiplicative.ofAdd x)
  exact ⟨⟨a.val, a.property, rfl⟩, congrArg Multiplicative.toAdd
    (characterLogHom_logSection F P T j hinj D e (Multiplicative.ofAdd x))⟩

variable [IsClosedImmersion (fam.p J).hom.hom.left]

private theorem continuous_section {ψ : A → ℂ} (hψ : Continuous ψ) (b : H) :
    Continuous (heightSection fam J hK ψ b) := by
  obtain ⟨S, hc, hS⟩ := exists_lift fam J
  let x (g : A) := S (b - hK.height g)
  have hx : Continuous x := hc.comp (continuous_const.sub hK.continuous_height)
  have heq : heightSection fam J hK ψ b = fun g => fam.normalizedAction J (x g) ψ g := by
    funext g
    exact heightSection_eq fam J hK ψ b g (hS _).1 (by rw [(hS _).2, sub_add_cancel])
  rw [heq]
  exact ((continuous_parameterPower (-halfModulusParameter F P)).comp hx).mul
    (hψ.comp (((AdelicGroupPoints.map F P G (fam.p J)).continuous.comp hx).mul continuous_id))

private theorem finite_section {ψ : A → ℂ}
    (hψ : IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) ψ) (b : H) :
    IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom)
      (heightSection fam J hK ψ b) := by
  let L : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun f => heightSection fam J hK f b
      map_add' := by
        intro f g
        funext x
        simp only [heightSection, StandardParabolicFamily.normalizedAction, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        funext x
        simp only [heightSection, StandardParabolicFamily.normalizedAction, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_left_comm c] }
  have heq : (fun k : K.comap (ofInfinite F G).toMonoidHom => fun g : A =>
      heightSection fam J hK ψ b (g * ofInfinite F G k)) =
      L ∘ fun k : K.comap (ofInfinite F G).toMonoidHom => fun g : A =>
        ψ (g * ofInfinite F G k) := by
    funext k g
    change _ = heightSection fam J hK (fun y => ψ (y * ofInfinite F G k)) b g
    have hk : ofInfinite F G k ∈ K := k.2
    simp only [heightSection, StandardParabolicFamily.normalizedAction,
      hK.height_mul_right g hk, mul_assoc]
  unfold IsInfiniteSubgroupFiniteFunction at hψ ⊢
  rw [heq, Set.range_comp, Submodule.span_image]
  infer_instance

end

open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RepresentationGrowth

/-- Every fixed-height section of an automorphic function on the inducing quotient
is again automorphic there, with the same compact and matrix representation. -/
theorem heightSectionAutomorphy : HeightSectionAutomorphyStatement := by
  intro F _ _ G _ _ _ fam J K hK hbot hmax hLevi N d rho hs hrho ψ Kinf ha b
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  obtain ⟨S, _, hS⟩ := exists_lift fam J
  have hshift (c : RealCharacterDual F (fam.P J)) : fam.IsAutomorphicOn hs Kinf rho J
      (fam.normalizedAction J (S c) ψ) := by
    have hu := StandardParabolicFamily.IsAutomorphicOn.unnormalizedAction fam hs Kinf rho ha
      ⟨S c, (hS c).1⟩
    exact (fam.automorphicSubmodule hs Kinf rho J).smul_mem
      (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) (S c)) hu
  let f := heightSection fam J hK ψ b
  have hleft : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) f := by
    intro x hx g
    have hh := hK.height_leftInvariant_parabolic (fam.iU J) (fam.l J)
      (fam.isUnipotentRadical J).1.isUnipotent x hx g
    let c := b - hK.height g
    have hc : characterLog F (fam.P J) (S c) + hK.height g = b := by
      rw [(hS c).2, sub_add_cancel]
    rw [show f = heightSection fam J hK ψ b from rfl,
      heightSection_eq fam J hK ψ b _ (hS c).1 (hh.symm ▸ hc),
      heightSection_eq fam J hK ψ b _ (hS c).1 hc]
    exact (hshift c).1 x hx g
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have := subsingleton_adelicGroupPoints_of_closed_zeroMatrix rho hrho
    refine isAutomorphicFunctionOn_of_subsingleton hs _ _ _ rho hleft
      ⟨‖f 1‖ + 1, by positivity, 0, fun g => ?_⟩
    rw [Subsingleton.elim g 1, Real.rpow_zero, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K := by
    have h : fam.indexOfSimpleRoots ∅ = fam.bot :=
      Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots, StandardParabolicFamily.bot])
    rw [h]
    exact hbot
  refine parabolicSliceAutomorphyCriterion F G fam J K hmin hmax hLevi rho hs hrho f hleft
    (continuous_section fam J hK ha.2.1.1 b) ?_ (finite_section fam J hK ha.2.2.1 b) ?_
  · obtain ⟨L, hLo, hL⟩ := ha.2.1.2.2
    refine ⟨L ⊓ K.map (finite F G).toMonoidHom,
      hLo.inter (IsMaximalCompactSubgroup.isOpen_finite F G K hmax), fun l hl => ?_⟩
    exact heightSection_right fam J hK
      (IsMaximalCompactSubgroup.map_finite_le_comap_ofFinite hmax hl.2) (hL l hl.1) b
  intro k
  -- Restrict the fixed translation to the Levi after right translation by k.
  let φ := fam.normalizedAction J (S b) ψ
  have hR := isAutomorphicFunctionOn_translatedLeviRestriction
    (hsM := fam.leviSmooth J)
    (hcM := adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
    fam.connectedReductive (fam.isCompatible J).parabolic (fam.isUnipotentRadical J)
    (fam.isCompatible J).levi hmax hrho (hshift b) k
  -- Extend the restriction from the norm-one Levi by the positive centre.
  classical
  have hM := (fam.isCompatible J).levi.isConnectedReductive
  have htor := (fam.isCompatible J).splitComponent
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM htor
  let : (characterRestrict (fam.a J)).range.FiniteIndex := htor.finiteIndex_range_characterRestrict hM
  obtain ⟨I, _, ⟨e₀⟩⟩ := htor.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let r := Fintype.card I
  let t : ULift (Fin r) ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
  let e : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ t)
  let π := normOneProjection F (fam.M J) (fam.A J) (fam.a J) hi _ e htor.1.2
  have hext := normOneAutomorphicExtension (fam.A J) (fam.a J) hi e htor.1.2
    (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
    (K.comap (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)
    hN ((fam.isClosedSubgroup_levi J).comp hrho) (hLevi J).1 _ hR
  have hslice : (fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k.val) =
      fun m => translatedLeviRestriction (q := fam.p J) (fam.l J) k.val φ (π m).val := by
    funext m
    let z := positiveFactor F (fam.M J) (fam.A J) (fam.a J) hi _ e m
    let a := positivePointMap F (fam.M J) (fam.A J) (fam.a J) z
    have hz : a ∈ canonicalSubgroup F (fam.M J) := by
      rw [← imageSubgroup_eq_canonicalSubgroup htor]
      exact ⟨z.val, z.property, rfl⟩
    have ham : a * (π m).val = m :=
      positivePointMap_mul_normOneFactor F (fam.M J) (fam.A J) (fam.a J) hi _ e m
    conv_lhs => rw [← ham]
    rw [normalizedLeviValue_splitComponent_mul (heightSection_equivariant fam J hK ψ b) hz,
      normalizedLeviValue_of_mem_normOne (π m).property, translatedLeviRestriction_apply]
    apply heightSection_eq fam J hK ψ b _ (hS b).1
    rw [map_comp_apply_of_hom, hK.height_map_mul, hK.height_of_mem k.property,
      characterLog_map_of_mem_normOne _ (π m).property, zero_add, add_zero, (hS b).2]
  rw [hslice]
  exact hext

end Langlands.Stabilization.Spectral
