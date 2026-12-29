import Langlands.Ngo.Hitchin.BoundaryDisc
import Langlands.Ngo.Hitchin.ComponentCurve
import Langlands.Ngo.Hitchin.DiscCompletion
import Langlands.AlgebraicGeometry.NormalizationDefect.Completion
import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure

/-! # The normal component of a finite curve cover on a coordinate disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open ComponentDeck

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
  {H : CommGroupScheme X.left} {D : Support (X := X) H} {v : D.bad} (d : D.Disc v)
local notation "O" => PowerSeries k

variable [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
  [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ X) [IsFinite p.left]

/-- Pulling the smooth covering curve back to the coordinate disc preserves normality. -/
theorem normal_cover : IsNormal (pullback d.p p.left) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : Smooth Z.hom := SmoothOfRelativeDimension.smooth 1 Z.hom
  have : AlgebraicGeometry.IsNoetherian X.left := stacks_isNoetherian_of_locallyOfFiniteType X.hom
  have hd : topologicalKrullDim X.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom 1
  have hnorm : IsCurveNormalization (𝟙 Z.left) := by
    refine ⟨inferInstance, isNormal_of_isRegular _ (isRegular_of_smooth_over_field Z.hom),
      ⊤, dense_univ, ?_, ?_⟩
    · simp
    · infer_instance
  let a : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let q := (family X a).hom
  have : IsIso q := inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  have hover : d.p ≫ X.hom = Spec.map (CommRingCat.ofHom (PowerSeries.C (R := k))) := by
    change (d.d.map ≫ pullback.snd (𝟙 _) X.hom) ≫ X.hom = _
    rw [Category.assoc, ← pullback.condition, Category.comp_id]
    exact d.d.over
  have hq : d.p ≫ inv q = Spec.map (CommRingCat.ofHom (PowerSeries.map (RingHom.id k))) ≫ d.d.map := by
    have hm : PowerSeries.map (RingHom.id k) = RingHom.id O := by ext z n; rfl
    change (d.d.map ≫ q) ≫ inv q = _
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, hm, CommRingCat.ofHom_id,
      Spec.map_id, Category.id_comp]
  have hc := FormalDisc.completion_of_projected_disc X.hom d.p hover d.d.map
    (d.d.isClosedImmersion 2) (RingHom.id k) (inv q) hq
  exact (Defect.normalization_completed hd p.left hnorm d.p hc
    (IsPullback.of_hasPullback d.p p.left).flip (IsPullback.id_horiz _)).2.1

variable [Flat p.left]

/-- The connected component through a lift of `y` is integral and finite flat over the disc. -/
theorem normal_part (y : Z.left) (hy : p.left y = v.val) :
    ∃ (W : Scheme.{u}) (i : W ⟶ pullback d.p p.left),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧ IsNormal W ∧ IsIntegral W ∧
      IsFinite (i ≫ pullback.fst _ _) ∧ Flat (i ≫ pullback.fst _ _) ∧
      ∃ z : W, (i ≫ pullback.snd _ _) z = y ∧
        (i ≫ pullback.fst _ _) z = IsLocalRing.closedPoint O := by
  have : IsNormal (pullback d.p p.left) := d.normal_cover p
  have : AlgebraicGeometry.IsNoetherian (pullback d.p p.left) :=
    stacks_isNoetherian_of_locallyOfFiniteType (pullback.fst d.p p.left)
  obtain ⟨x, hx, hy'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := d.p) (g := p.left) (IsLocalRing.closedPoint O) y (d.closed.trans hy.symm)
  have : IsClosedImmersion (inclusion x) := ComponentDeck.closed x
  have hn : IsNormal (part x) := inferInstance
  have hi : IsIntegral (part x) := connectedLocallyNoetherianDomainStalksIntegral (part x)
    inferInstance inferInstance hn.stalk_isDomain
  obtain ⟨z, hz⟩ : x ∈ Set.range (inclusion x) := by rw [range_inclusion]; exact mem_connectedComponent
  refine ⟨part x, inclusion x, inferInstance, inferInstance, hn, hi, inferInstance,
    inferInstance, z, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hz, hy']
  · rw [Scheme.Hom.comp_apply, hz, hx]

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
