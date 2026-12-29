import Langlands.Ngo.Hitchin.DiscEquation
import Langlands.Ngo.Hitchin.DiscParameter
import Langlands.Ngo.Hitchin.DiscLoopClass

/-! # A parameter at a point above the centre of a disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Scheme.IdealSheafData
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open Multidegree

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private theorem unit_of_equation {Z : Scheme.{u}} {U T M : Over Z}
    [IsAffine T.left] [IsAffine M.left] (i : M ⟶ U) (j : M ⟶ T)
    {I : Z.IdealSheafData} (hU : I.comap U.hom = ⊤) (t : Γ(T.left, ⊤))
    (ht : I.comap T.hom = .ofIdealTop (Ideal.span {t})) : IsUnit (j.left.appTop t) := by
  have hh : (ofIdealTop (Ideal.span {t})).comap j.left = ⊤ := by
    rw [← ht, ← comap_comp, Over.w j, ← Over.w i, comap_comp, hU, comap_top]
  have h := congrArg (fun a : M.left.IdealSheafData => a.ideal ⟨⊤, isAffineOpen_top M.left⟩) hh
  dsimp only at h
  rw [ideal_top_comap_of_isAffine, ideal_top_ofIdealTop, Ideal.map_span,
    Set.image_singleton] at h
  exact Ideal.span_singleton_eq_top.mp h

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
  {K : CommGroupScheme X.left} {D : Support (X := X) K} {v : D.bad} (d : D.Disc v)
  [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  {J : CommGroupScheme X.left} (p : Z ⟶ X) (E : UnitRestriction p.left J)

omit [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] in
private theorem complement_top (y : Z.left) (hy : IsClosed {y}) (hp : p.left y = v.val) :
    (vanishingIdeal (X := Z.left) ⟨{y}, hy⟩).comap
      ((Over.pullback p.left).obj (Over.mk (D.complement v).ι)).hom = ⊤ := by
  apply (support_eq_bot_iff _).mp
  rw [support_comap]
  ext z
  change pullback.snd (D.complement v).ι p.left z ∈
    ((vanishingIdeal (X := Z.left) ⟨{y}, hy⟩).support : Set Z.left) ↔ False
  rw [coe_support_vanishingIdeal]
  apply iff_false_intro
  intro hz
  have e : pullback.snd (D.complement v).ι p.left z = y := hz
  have eq := congrArg (fun f : pullback (D.complement v).ι p.left ⟶ X.left => f z)
    (pullback.condition (f := (D.complement v).ι) (g := p.left))
  change (D.complement v).ι (pullback.fst (D.complement v).ι p.left z) =
    p.left (pullback.snd (D.complement v).ι p.left z) at eq
  rw [e, hp] at eq
  exact (pullback.fst (D.complement v).ι p.left z).property eq

variable [IsAlgClosed k] [IsIntegral X.left] [IsIntegral Z.left] [IsProper Z.hom]
  [SmoothOfRelativeDimension 1 Z.hom] [IsFinite p.left]

/-- Existence of a parameter on the chosen finite cover of the disc. -/
theorem exists_parameter (y : Z.left) (hy : IsClosed {y}) (hp : p.left y = v.val) :
    ∃ x : d.loops J, d.IsParameter p E y hy x := by
  obtain ⟨hI, _⟩ := integralDegree_point Z y hy
  obtain ⟨t, ht⟩ := d.equation p.left hI
  have : IsAffine ((Over.pullback p.left).obj (Over.mk d.p)).left :=
    inferInstanceAs (IsAffine (pullback d.p p.left))
  have : IsAffine d.overlap.left := inferInstanceAs (IsAffine (Spec (.of (LaurentSeries k))))
  have : IsAffine ((Over.pullback p.left).obj d.overlap).left :=
    inferInstanceAs (IsAffine (pullback d.overlap.hom p.left))
  have hu := unit_of_equation ((Over.pullback p.left).map d.toComplement)
    ((Over.pullback p.left).map d.toDisc) (complement_top (v := v) p y hy hp) t ht
  refine ⟨(d.loopPoint J).symm ((E.points d.overlap).symm hu.unit), t, ht, ?_⟩
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

variable [IsAffineHom J.X.hom] [Smooth J.X.hom] [Flat p.left]
  [LocallyOfFinitePresentation p.left]

/-- An equation of one point gives class one for the modification degree. -/
theorem parameter_degree (c : d.LoopClassMap) {y : Z.left} {hy : IsClosed {y}}
    (hp : p.left y = v.val) {x : d.loops J} (hx : d.IsParameter p E y hy x) :
    E.modificationDegree p (c.value J x).toAdd = 1 := by
  obtain ⟨t, ht, he⟩ := hx
  obtain ⟨hI, hc⟩ := integralDegree_point Z y hy
  let F := (unitTorsorStatement p.left J E).some
  let L := GmFrame.gmFrameEquivalence.{u}
  rw [c.computes J x ((F.lines L).functor.obj (idealLine hI))]
  · change -integralDegree Z (E.components p unitTorsorStatement L
      (picardClass X J ((F.lines L).functor.obj (idealLine hI)))) = 1
    dsimp only [F]
    rw [UnitRestriction.components_lines, idealLine_class, hc, neg_neg]
  · have : Flat ((Over.pullback p.left).obj (Over.mk d.p)).hom :=
      MorphismProperty.pullback_snd (P := @Flat) _ _ d.flat_disc
    apply F.modification
    apply ideal_modification hI L _ _ (complement_top (v := v) p y hy hp) (hI.comap_of_flat _) t ht
    simpa only [UnitRestriction.gmPoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] using he

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
