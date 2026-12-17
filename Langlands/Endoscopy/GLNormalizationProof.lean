import Langlands.Endoscopy.GLNormalization
import Langlands.Correspondence.RankOneOperationCompatibility
import Langlands.Correspondence.SupercuspidalOperationRealization
import Langlands.Correspondence.RankOneComparison
import Langlands.Weil.Representation.RankDeterminantProof
import Langlands.Weil.Representation.DualClasses
import Langlands.Weil.Local.ParameterOperations
import Langlands.WeilDeligne.ParameterNormalFormHelpers
import Langlands.WeilDeligne.BlockDualProof

/-! # Transport of the full correspondence by duality of Weil–Deligne pairs -/

noncomputable section

namespace Langlands.Endoscopy.GLNormalization

open Langlands.Correspondence Langlands.Weil.Local Langlands.WeilDeligneRepresentation
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure

universe uF uP uA

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance fieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

/-- Evaluation intertwines the two negative transposes with the original operator. -/
theorem dualClass_dualClass (X : LocalPairClass.{uF,uP} F) :
    dualClass (dualClass X) = X := by
  induction X using Quotient.inductionOn with
  | _ A =>
    symm
    apply Quotient.sound
    refine ⟨⟨FiniteRepresentation.dualDualEquiv A.toFiniteRepresentation, ?_⟩⟩
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro ℓ
    change Module.Dual ℂ A at ℓ
    change ℓ (A.monodromy v) = - -ℓ (A.monodromy v)
    rw [neg_neg]

theorem parameterDual_involutive {n : ℕ+} :
    Function.Involutive (parameterDual.{uF,uP} F (n := n)) := by
  intro D
  apply parameterForget_injective
  rw [parameterForget_dual, parameterForget_dual, dualClass_dualClass]

/-- With the two input pairs dualized, the Artin epsilon predicate is exactly
geometric epsilon for the original pairs and the same additive character. -/
theorem isArtinPairEpsilon_dual_iff (eC : ReciprocityFamily F)
    (ε : NonabelianSystem.Assignment.{uF,uP} F) (hε : NonabelianSystem.IsSystem F eC ε)
    (ψ : NontrivialAdditiveCharacter F) (X Y : LocalPairClass.{uF,uP} F) (z : ℂˣ × ℤ) :
    IsArtinPairEpsilon F eC ε hε ψ (dualClass X) (dualClass Y) z ↔
      IsArithmeticPairEpsilonFactor F eC ε hε ψ X Y z.1 z.2 := by
  rw [IsArtinPairEpsilon, dualClass_dualClass, dualClass_dualClass]

theorem dualClass_twistClass (χ : localWeilGroup F →* ℂˣ) (X : LocalPairClass.{uF,uP} F) :
    dualClass (twistClass χ X) = twistClass χ⁻¹ (dualClass X) := by
  induction X using Quotient.inductionOn with
  | _ A =>
    apply Quotient.sound
    refine ⟨⟨Representation.Equiv.mk (LinearEquiv.refl ℂ (Module.Dual ℂ A)) ?_, rfl⟩⟩
    intro g
    change (Langlands.twist χ A.representation).dual g =
      (Langlands.twist χ⁻¹ A.representation.dual) g
    rw [Langlands.dual_twist]

theorem rankOneParameter_dual {χ : localWeilGroup F →* ℂˣ}
    {D : WeilDeligneClass.{uF,uP} F 1} (h : IsRankOneParameterCharacter F χ D) :
    IsRankOneParameterCharacter F χ⁻¹ (parameterDual F D) := by
  obtain ⟨A, hA, ⟨e⟩⟩ := h
  refine ⟨dual A, ?_, ⟨WeilDeligneRepresentation.Equiv.trans ?_
    (WeilDeligneRepresentation.dualEquiv e).symm⟩⟩
  · rw [parameterForget_dual, ← hA]; rfl
  · refine ⟨(scalarCharacterDualEquiv χ).symm, ?_⟩
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change (scalarCharacterDualEquiv χ).symm 0 w =
      -((scalarCharacterDualEquiv χ).symm v) 0
    simp
    rfl

theorem reciprocityHom_artin (e : ReciprocityCandidate F) (w : localWeilGroup F) :
    reciprocityHom F (artinReciprocity F e) w = reciprocityHom F e w⁻¹ := by
  rw [map_inv]
  rfl

theorem weilCharacter_artin (e : ReciprocityCandidate F) (χ : QuasiCharacter F) :
    weilCharacter F (artinReciprocity F e) χ = (weilCharacter F e χ)⁻¹ := by
  apply MonoidHom.ext
  intro w
  exact map_inv χ (reciprocityHom F e w)

theorem order_arithmeticFrobenius {e : ReciprocityCandidate F} (he : IsGeometricReciprocity F e) :
    F.canonicalTopologicalData.orderHom (reciprocityHom F (artinReciprocity F e)
      (localGeometricFrobenius F)⁻¹) = Multiplicative.ofAdd (1 : ℤ) := by
  rw [reciprocityHom_artin, inv_inv]
  exact (DFunLike.congr_fun he.1 (LocalClassField.WeilQuotients.projection
    (localResidueDegree F) (localGeometricFrobenius F))).trans (localGeometricFrobenius_degree F)

private theorem determinant_of_dual {n : ℕ+} (D E : WeilDeligneClass.{uF,uP} F n)
    (h : parameterForget F E = dualClass (parameterForget F D)) (w : localWeilGroup F) :
    parameterDeterminant F E w⁻¹ = parameterDeterminant F D w := by
  obtain ⟨D, hD⟩ := D
  obtain ⟨E, hE⟩ := E
  induction D using Quotient.inductionOn with
  | _ A =>
    induction E using Quotient.inductionOn with
    | _ B =>
      change classOf B.val = classOf (dual A.val) at h
      obtain ⟨e⟩ := (classOf_eq_iff _ _).mp h
      change FiniteRepresentation.determinantCharacter B.val.toFiniteRepresentation w⁻¹ =
        FiniteRepresentation.determinantCharacter A.val.toFiniteRepresentation w
      rw [FiniteRepresentation.determinantCharacter_eq
        (A := B.val.toFiniteRepresentation) (B := (dual A.val).toFiniteRepresentation)
        e.representationEquiv]
      apply Units.ext
      change LinearMap.det (A.val.representation (w⁻¹)⁻¹).dualMap =
        LinearMap.det (A.val.representation w)
      rw [LinearMap.det_dualMap, inv_inv]

theorem artin_factors {e : ReciprocityCandidate F} {c : FullMap.{uF,uP,uA} F}
    (h : FullFactorCompatibility F e c) : ArtinFactorCompatibility F e (artinMap F c) := by
  obtain ⟨hL, eC, ε, hε, hb, hE⟩ := h
  refine ⟨eC, ε, hε, hb, ?_⟩
  intro ψ r t D E
  obtain ⟨hex, hL'⟩ := hL ψ r t (parameterDual F D) (parameterDual F E)
  refine ⟨hex, ?_⟩
  intro μ hμ
  obtain ⟨P, hP, hL''⟩ := hL' μ hμ
  obtain ⟨z, hz, hE'⟩ := (hE ψ r t (parameterDual F D) (parameterDual F E)).2 μ hμ
  rw [parameterForget_dual, parameterForget_dual] at hL'' hE'
  refine ⟨P, z, hP, ?_, hz, hE'⟩
  rw [artinPairL, dualClass_tensorClass]
  exact hL''

theorem artin_twists {e : ReciprocityCandidate F} {c : FullMap.{uF,uP,uA} F}
    (h : TwistCompatibility F e c) :
    TwistCompatibility F (artinReciprocity F e) (artinMap F c) := by
  intro n D χ
  obtain ⟨E, hE, hπ⟩ := h n (parameterDual F D) χ
  refine ⟨parameterDual F E, ?_, ?_⟩
  · change parameterForget F E =
      twistClass (weilCharacter F e χ) (parameterForget F (parameterDual F D)) at hE
    change parameterForget F (parameterDual F E) =
      twistClass (weilCharacter F (artinReciprocity F e) χ) (parameterForget F D)
    rw [parameterForget_dual, hE, dualClass_twistClass, parameterForget_dual,
      dualClass_dualClass, weilCharacter_artin]
  · unfold artinMap
    rw [parameterDual_involutive F E]
    exact hπ

theorem reciprocitySquare {e : ReciprocityCandidate F} {c : FullMap.{uF,uP,uA} F}
    (he : IsGeometricReciprocity F e) (h : RankOneCompatibility F e c) :
    ReciprocitySquare F e c := by
  refine ⟨fun _ => rfl, order_arithmeticFrobenius F he, ?_⟩
  intro χ
  obtain ⟨D, hD, hπ⟩ := h χ
  refine ⟨weilCharacter_artin F e χ, D, hD, ?_, hπ, ?_⟩
  · rw [weilCharacter_artin]
    exact rankOneParameter_dual F hD
  · exact congrArg (c 1) (parameterDual_involutive F D)

theorem artin_smoothDual {c : FullMap.{uF,uP,uA} F} (h : DualCompatibility F c)
    (n : ℕ+) (D : WeilDeligneClass.{uF,uP} F n) :
    IsSmoothDual F (c n D) (artinMap F c n D) := by
  obtain ⟨E, hE, hπ⟩ := h n D
  have heq : E = parameterDual F D := by
    apply parameterForget_injective
    rw [parameterForget_dual]
    exact hE
  subst E
  exact hπ

theorem artin_correspondence {c : FullMap.{uF,uP,uA} F} (hc : IsFullCorrespondence F c) :
    IsArtinCorrespondence F (artinMap F c) := by
  obtain ⟨hb, hd, e, he, h₁, hdet, ht, hf⟩ := hc
  refine ⟨fun n => (hb n).comp (parameterDual_involutive F).bijective, ?_,
    e, he, ?_, artin_factors F hf, artin_twists F ht, ?_⟩
  · intro n D
    exact ⟨parameterDual F D, parameterForget_dual F D, artin_smoothDual F hd n (parameterDual F D)⟩
  · intro χ
    obtain ⟨D, _, hD, hπ, hmap⟩ := ((reciprocitySquare F he h₁).2.2 χ).2
    exact ⟨parameterDual F D, hD, hmap.symm ▸ hπ⟩
  · intro n D w
    rw [reciprocityHom_artin, ← determinant_of_dual F D _ (parameterForget_dual F D) w]
    exact hdet n (parameterDual F D) w⁻¹

theorem apply_recGL (c : FullMap.{uF,uP,uA} F) (h : RankwiseBijective F c)
    (n : ℕ+) (π : AutomorphicClass.{uF,uA} F n) : c n (recGL F c h n π) = π :=
  (recGL F c h n).symm_apply_apply π

/-- AGIKMS F.4, in both directions of the bijections. -/
theorem normalization : NormalizationStatement.{uF,uP,uA} := by
  intro p hp F c hc
  have ha := artin_correspondence F hc
  refine ⟨ha, ?_, artin_smoothDual F hc.2.1, ?_⟩
  · obtain ⟨e, he, h₁, _⟩ := hc.2.2
    exact ⟨e, he, reciprocitySquare F he h₁⟩
  · intro n π
    have h : recGL F (artinMap F c) ha.1 n π = parameterDual F (recGL F c hc.1 n π) := by
      apply (ha.1 n).injective
      exact (apply_recGL F (artinMap F c) ha.1 n π).trans
        ((congrArg (c n) (parameterDual_involutive F (recGL F c hc.1 n π))).trans
          (apply_recGL F c hc.1 n π)).symm
    refine ⟨h, ?_⟩
    intro τ hτ
    have hs := artin_smoothDual F hc.2.1 n (recGL F c hc.1 n π)
    rw [apply_recGL F c hc.1 n π] at hs
    apply (hc.1 n).injective
    rw [h, apply_recGL F c hc.1 n τ]
    exact ((isSmoothDual_iff_eq_contragredient F _ _).mp hs).trans
      ((isSmoothDual_iff_eq_contragredient F _ _).mp hτ).symm

/-- Specialization to a witness of the native existence and uniqueness statement. -/
theorem of_fullCorrespondenceStatement (h : FullCorrespondenceStatement.{uF,uP,uA}) :
    ∃ (c : FullMap.{uF,uP,uA} F) (hc : IsFullCorrespondence F c), Comparison F c hc := by
  obtain ⟨c, hc⟩ := (h p F).exists
  exact ⟨c, hc, normalization F c hc⟩

/-- On any scalar line the inverse map gives exactly the character transported
by the corresponding reciprocity isomorphism. -/
theorem rankOne_recGL {e : ReciprocityCandidate F} {c : FullMap.{uF,uP,uA} F}
    (hb : RankwiseBijective F c) (h₁ : RankOneCompatibility F e c)
    {χ : QuasiCharacter F} {π : AutomorphicClass.{uF,uA} F 1}
    (hπ : IsRankOneCharacter F χ π) :
    IsRankOneParameterCharacter F (weilCharacter F e χ) (recGL F c hb 1 π) := by
  obtain ⟨D, hD, hπ'⟩ := h₁ χ
  have heq : recGL F c hb 1 π = D := (hb 1).injective
    ((apply_recGL F c hb 1 π).trans (IsRankOneCharacter.class_unique F hπ hπ'))
  rw [heq]
  exact hD

/-- The uncentered special block on two coordinates, as a member of the
Frobenius-semisimple parameter space on which the correspondence is defined. -/
def specialTwo : WeilDeligneClass.{uF,0} F 2 := by
  refine ⟨Quotient.mk _ ⟨(localSpecialBlock F 2).val, (localSpecialBlock F 2).property, ?_⟩,
    localSpecialBlock_rank F 2⟩
  intro g _
  exact ParameterNormalForm.isSemisimple_pi (V := fun _ : Fin 2 => ℂ)
    (fun j => (localNormCharacter F g : ℂ) ^ j.val • (LinearMap.id : Module.End ℂ ℂ))
    (fun _ => Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id)

/-- The dual twist for the rank-two special block, with its nonzero monodromy.
In either slot the factor comparison uses the actual pair, here in the first slot. -/
theorem specialTwo_comparison {c : FullMap.{uF,0,uA} F} (hc : IsFullCorrespondence F c) :
    (localSpecialBlock F 2).val.monodromy ≠ 0 ∧
    parameterForget F (specialTwo F) = classOf (localSpecialBlock F 2).val ∧
    parameterForget F (parameterDual F (specialTwo F)) =
      twistClass (localNormCharacter F).toMonoidHom⁻¹ (parameterForget F (specialTwo F)) ∧
    IsSmoothDual F (c 2 (specialTwo F)) (artinMap F c 2 (specialTwo F)) ∧
    ∃ (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{uF,0} F)
      (hε : NonabelianSystem.IsSystem F eC ε), ∀ (ψ : NontrivialAdditiveCharacter F) (t : ℕ)
      (E : WeilDeligneClass.{uF,0} F t.succPNat), ArtinFactorsAt F eC ε hε ψ
        (r := 1) (specialTwo F) E (artinMap F c 2 (specialTwo F)) (artinMap F c _ E) := by
  refine ⟨localSpecialBlock_monodromy_ne_zero F 0, rfl, ?_,
    artin_smoothDual F hc.2.1 _ _, ?_⟩
  · rw [parameterForget_dual]
    have heq := (classOf_eq_iff _ _).mpr
      ⟨specialBlockDualEquiv (localNormCharacter F).toMonoidHom 2⟩
    have hinv : (localNormCharacter F).toMonoidHom ^ (1 - ((2 : ℕ) : ℤ)) =
        (localNormCharacter F).toMonoidHom⁻¹ := by
      apply MonoidHom.ext
      intro w
      rw [MonoidHom.zpow_apply, show 1 - ((2 : ℕ) : ℤ) = -1 by decide, zpow_neg_one]
      rfl
    rw [hinv] at heq
    exact heq
  · obtain ⟨e, _, _, _, _, hf⟩ := hc.2.2
    obtain ⟨eC, ε, hε, _, h⟩ := artin_factors F hf
    exact ⟨eC, ε, hε, fun ψ t E => h ψ 1 t (specialTwo F) E⟩

end Langlands.Endoscopy.GLNormalization
