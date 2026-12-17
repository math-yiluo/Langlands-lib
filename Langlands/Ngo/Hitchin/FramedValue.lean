import Langlands.Ngo.Hitchin.FrameCentres
import Langlands.Ngo.Hitchin.DiscCompletion
import Langlands.Ngo.Hitchin.CameralDisc

/-! # Local values and completions at the frames of a disc -/

noncomputable section
universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Langlands.GroupScheme
open CommRingCat (ofHom)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin.FramedFibre

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {R T C : Over X.left}
    {Ω : Type u} [Field Ω] {b : Spec (.of Ω) ⟶ Spec (.of k)}

lemma curveMap_smooth [SmoothOfRelativeDimension 1 X.hom] [Etale R.hom] :
    SmoothOfRelativeDimension 1 (curveMap X R b) := by
  have : Etale (splittingCover X R (Over.mk b)).hom :=
    inferInstanceAs (Etale (pullback.snd R.hom (family X (Over.mk b)).hom))
  exact smoothOfRelativeDimension_comp 0 1 (splittingCover X R (Over.mk b)).hom
    (projection X (Over.mk b))

/-- A map from the power series disc identifying the completed local ring. -/
def Completes {S : Scheme.{u}} (d : Spec (.of (PowerSeries Ω)) ⟶ S) : Prop :=
  let A := S.presheaf.stalk (d (closedPoint (PowerSeries Ω)))
  ∃ e : AdicCompletion (maximalIdeal A) A ≃+* PowerSeries Ω,
    ∀ c, e (algebraMap A _ c) = (Scheme.stalkClosedPointTo d).hom c

variable {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} {Θ : Type w} [Group Θ] {act : Θ →* P.Aut}
    {H : GroupScheme X.left} (σ : SchemeAction H T) (π : T ⟶ C)
    (F : DeckSections R H (weylAction act)) (a : Parameter X C (Over.mk b))

/-- A possible local value at a point of the geometric curve is obtained by a
regular generic arc with a framed cameral presentation on a coordinate disc. -/
def IsValue (x : Over.mk b ⟶ X) (n : ℕ) : Prop :=
  ∃ u : Spec (.of (PowerSeries Ω)) ⟶ (family X (Over.mk b)).left,
    u ≫ projection X (Over.mk b) = Spec.map (ofHom PowerSeries.C) ∧
    Spec.map (ofHom PowerSeries.constantCoeff) ≫ u ≫ (family X (Over.mk b)).hom = x.left ∧
    (∀ d : Spec (.of (PowerSeries Ω)) ⟶ (splittingCover X R (Over.mk b)).left,
       d ≫ (splittingCover X R (Over.mk b)).hom = u → Completes d) ∧
    ∃ α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω,
      α (rootDiscriminant Ω P) ≠ 0 ∧ ∃ _hf : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α),
      IsCameralDisc σ π F (u ≫ a.left) α ∧ n = Local.lieDefectDimension α

variable {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec (.of k)}
    (δ : FormalDisc X t) (φ : K →+* Ω) (h : Spec.map (ofHom φ) ≫ t = b)

include h in
private lemma extended_map :
    let f : Over.mk b ⟶ Over.mk t := Over.homMk (Spec.map (ofHom φ)) h
    δ.extend φ h ≫ ((Over.pullback X.hom).map f).left =
      Spec.map (ofHom (PowerSeries.map φ)) ≫ δ.map := by
  intro f
  change _ ≫ pullback.lift _ _ _ = _
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, δ.over]
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ Spec.map (ofHom φ) = _
    rw [pullback.lift_fst_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    simp
  · rw [Category.assoc, pullback.lift_snd]
    exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm

/-- Extending the constants of a formal disc preserves the local value test,
including the completion requirement at every lift of the disc. -/
theorem value_of_disc [SmoothOfRelativeDimension 1 X.hom] [Etale R.hom]
    (x : Over.mk b ⟶ X) (hx : Spec.map (ofHom φ) ≫ δ.point = x.left)
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (ha : α (rootDiscriminant Ω P) ≠ 0)
    (hf : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α))
    (hd : IsCameralDisc σ π F (δ.extend φ h ≫ a.left) α) :
    IsValue σ π F a x (Local.lieDefectDimension α) := by
  refine ⟨δ.extend φ h, pullback.lift_fst .., ?_, ?_, α, ha, hf, hd, rfl⟩
  · have e : δ.extend φ h ≫ (family X (Over.mk b)).hom =
        Spec.map (ofHom (PowerSeries.map φ)) ≫ δ.toCurve := pullback.lift_snd ..
    rw [e, ← hx, FormalDisc.point, ← Category.assoc, ← Category.assoc (Spec.map (ofHom φ)), ← Spec.map_comp,
      ← Spec.map_comp]
    congr 2
  · intro d he
    have : SmoothOfRelativeDimension 1 (curveMap X R b) := curveMap_smooth
    let f : Over.mk b ⟶ Over.mk t := Over.homMk (Spec.map (ofHom φ)) h
    refine FormalDisc.completion_of_projected_disc (curveMap X R b) d ?_
      δ.map (δ.isClosedImmersion 2) φ
      ((splittingCover X R (Over.mk b)).hom ≫ ((Over.pullback X.hom).map f).left) ?_
    · rw [curveMap, ← Category.assoc, he]
      exact pullback.lift_fst ..
    · rw [← Category.assoc, he]
      exact extended_map δ φ h

end Langlands.Ngo.Hitchin.FramedFibre
