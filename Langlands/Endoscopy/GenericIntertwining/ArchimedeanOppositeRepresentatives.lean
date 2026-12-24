import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamber
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLifts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence
import Langlands.Geometry.Manifold.LinearLieGroup.ProductDecomposition
import Langlands.Representation.RealReductive.ParabolicNilradicalLangInjective

/-! # Opposite representatives for the Weyl quotient -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

/-- The part of the target radical positive for the transported source chamber. -/
def forwardSpace : Submodule ℝ 𝔸 :=
  Q.nilradical ⊓ P.nilradical.comap (R.ad w.rep⁻¹)

/-- The part of the target radical negative for the transported source chamber. -/
def reverseSpace : Submodule ℝ 𝔸 :=
  Q.nilradical ⊓ P.oppositeNilradical.comap (R.ad w.rep⁻¹)

theorem disjoint_forward_reverse : Disjoint w.forwardSpace w.reverseSpace := by
  have hd : Disjoint P.nilradical P.oppositeNilradical :=
    P.iSupIndep_rootSpace.disjoint_biSup_biSup
      (show Disjoint P.positiveRoots P.negativeRoots from
        Set.disjoint_left.mpr fun _ hp hn => (not_lt.mpr hp.2.le) hn.2)
  apply Submodule.disjoint_def.mpr
  intro X h₁ h₂
  have hx := Submodule.disjoint_def.mp hd (R.ad w.rep⁻¹ X) h₁.2 h₂.2
  rw [← R.ad_one X, ← mul_inv_cancel w.rep, R.ad_mul, hx, map_zero]

private theorem rootSpace_transport (β : Module.Dual ℝ Q.splitPart) :
    (Q.rootSpace β).map (R.ad w.rep⁻¹) = P.rootSpace (w.split.symm.dualMap β) := by
  have h : Q.splitPart.map (R.ad w.rep⁻¹) = P.splitPart := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      rw [← show (w.split ⟨X,hX⟩ : 𝔸) = R.ad w.rep⁻¹ X from w.split_eq_ad _]
      exact (w.split _).property
    · intro X hX
      refine ⟨_, (w.split.symm ⟨X,hX⟩).property, ?_⟩
      rw [← w.split_eq_ad, LinearEquiv.apply_symm_apply]
  have he : (ofSplit w.rep⁻¹ h).split = w.split.symm := by
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    rw [coe_ofSplit_split, inv_inv, w.split_symm_eq_ad]
  rw [rootSpace_map w.rep⁻¹ h, he]

theorem forward_sup_reverse : w.forwardSpace ⊔ w.reverseSpace = Q.nilradical := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  refine iSup₂_le fun β hβ => ?_
  have h := w.isRoot_split hβ.1
  have hm : Q.rootSpace β ≤ (P.rootSpace (w.split.symm.dualMap β)).comap (R.ad w.rep⁻¹) :=
    Submodule.map_le_iff_le_comap.mp (w.rootSpace_transport β).le
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero h) with hn | hp
  · apply le_sup_of_le_right
    have he : P.rootSpace (w.split.symm.dualMap β) ≤ P.oppositeNilradical :=
      le_biSup P.rootSpace (show w.split.symm.dualMap β ∈ P.negativeRoots from ⟨h, hn⟩)
    exact le_inf (Q.rootSpace_le_nilradical hβ) (hm.trans (Submodule.comap_mono he))
  · apply le_sup_of_le_left
    exact le_inf (Q.rootSpace_le_nilradical hβ)
      (hm.trans (Submodule.comap_mono (P.rootSpace_le_nilradical ⟨h, hp⟩)))

open private isExpLieAlgebra_nilradicalUnits from
  Langlands.Representation.RealReductive.ParabolicNilradicalLangInjective

private theorem splitFlow_mem (S : ParabolicPair R) (H : S.splitPart) {n : G}
    (hn : n ∈ S.nilradicalSubgroup) (t : ℝ) :
    S.splitFlow H n t ∈ S.nilradicalSubgroup :=
  (S.nilradicalLeviConj (S.splitPartExp (t • H)) ⟨n, hn⟩).property

private theorem exists_contracted_factors {n : G} (hn : n ∈ Q.nilradicalSubgroup) :
    ∃ (t : ℝ) (X Y : R.lieAlgebra), (X : 𝔸) ∈ w.forwardSpace ∧ (Y : 𝔸) ∈ w.reverseSpace ∧
      R.exp X * R.exp Y = Q.splitFlow (-Q.regularElement) n t := by
  obtain ⟨O, α, β, ho, h₁, _, _, hm, he⟩ :=
    (isExpLieAlgebra_nilradicalUnits Q).exists_exp_mul_exp
      (show w.forwardSpace ≤ Q.nilradical from inf_le_left)
      (show w.reverseSpace ≤ Q.nilradical from inf_le_left)
      w.forward_sup_reverse.ge w.disjoint_forward_reverse
  have hc : Continuous (fun g : G => (R.toUnits g : 𝔸)) :=
    Units.continuous_val.comp R.isEmbedding.continuous
  have ht := hc.continuousAt.tendsto.comp (Q.tendsto_splitFlow_neg_regular hn)
  obtain ⟨t, ht⟩ := (ht.eventually (ho.eventually_mem (by simpa using h₁))).exists
  let y := R.toUnits (Q.splitFlow (-Q.regularElement) n t)
  have hy : y ∈ Q.contractUnits :=
    Q.toUnits_mem_contractUnits_iff.mpr (splitFlow_mem Q _ hn _)
  have hl : Q.nilradical ≤ R.lieAlgebra.toSubmodule := by
    rw [Q.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  refine ⟨t, ⟨α y, hl (hm y).1.1⟩, ⟨β y, hl (hm y).2.1⟩, (hm y).1, (hm y).2, ?_⟩
  apply R.toUnits_injective
  apply Units.ext
  rw [map_mul, Units.val_mul, R.coe_toUnits_exp, R.coe_toUnits_exp]
  exact he y hy ht

/-- A target radical element factors into an element conjugate into the source
radical followed by one conjugate into its opposite. -/
theorem exists_radical_factors (n : radical Q) :
    ∃ a b : radical Q, w.rep⁻¹ * (a : G) * w.rep ∈ radical P ∧
      w.rep⁻¹ * (b : G) * w.rep ∈ P.coverNbar (MonoidHom.id G) ∧ a * b = n := by
  have hn : (n : G) ∈ Q.coverN (MonoidHom.id G) := n.property
  rw [Q.coverN_id] at hn
  obtain ⟨t, X, Y, hx, hy, he⟩ := w.exists_contracted_factors hn
  let H := -Q.regularElement
  have hq (Z : R.lieAlgebra) (hz : (Z : 𝔸) ∈ Q.nilradical) :
      Q.splitFlow H (R.exp Z) (-t) ∈ radical Q := by
    rw [radical, Q.coverN_id]
    exact splitFlow_mem Q H (Q.exp_mem_nilradicalSubgroup hz) _
  refine ⟨⟨_, hq X hx.1⟩, ⟨_, hq Y hy.1⟩, ?_, ?_, ?_⟩
  · change w.rep⁻¹ * Q.splitFlow H (R.exp X) (-t) * w.rep ∈ P.coverN (MonoidHom.id G)
    rw [P.coverN_id, ← w.splitFlow_conj]
    apply splitFlow_mem
    have hm : ((R.adjoint w.rep⁻¹ X : R.lieAlgebra) : 𝔸) ∈ P.nilradical := by
      rw [R.coe_adjoint_apply, ← R.ad_apply]
      exact hx.2
    have h' := P.exp_mem_nilradicalSubgroup hm
    rwa [R.exp_adjoint_apply, inv_inv] at h'
  · change w.rep⁻¹ * Q.splitFlow H (R.exp Y) (-t) * w.rep ∈ P.coverNbar (MonoidHom.id G)
    rw [P.coverNbar_id, ← w.splitFlow_conj]
    have hm : ((R.adjoint w.rep⁻¹ Y : R.lieAlgebra) : 𝔸) ∈ P.oppositePair.nilradical := by
      rw [P.nilradical_oppositePair, R.coe_adjoint_apply, ← R.ad_apply]
      exact hy.2
    have h' := P.oppositePair.exp_mem_nilradicalSubgroup hm
    rw [R.exp_adjoint_apply, inv_inv] at h'
    exact splitFlow_mem P.oppositePair (w.split H) h' _
  · apply Subtype.ext
    change Q.splitFlow H (R.exp X) (-t) * Q.splitFlow H (R.exp Y) (-t) = (n : G)
    have hmul (x y : G) : Q.splitFlow H x (-t) * Q.splitFlow H y (-t) =
        Q.splitFlow H (x * y) (-t) := by unfold ParabolicPair.splitFlow; group
    rw [hmul, he, ← Q.splitFlow_add H, neg_add_cancel, Q.splitFlow_zero]

theorem hasOppositeRepresentatives : w.HasOppositeRepresentatives := by
  intro z
  obtain ⟨n, rfl⟩ := Quotient.exists_rep z
  obtain ⟨a, b, ha, hb, rfl⟩ := w.exists_radical_factors n
  refine ⟨b, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_), ?_⟩
  · change w.rep⁻¹ * ((a : G) * (b : G) * (b : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P
    rwa [inv_inv, mul_inv_cancel_right]
  · simpa only [mul_inv_rev, inv_inv, mul_assoc] using
      (P.coverNbar (MonoidHom.id G)).inv_mem hb

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
