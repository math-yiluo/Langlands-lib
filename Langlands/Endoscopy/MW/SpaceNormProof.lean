import Langlands.Endoscopy.MW.SpaceNorm
import Langlands.Endoscopy.MW.RootCentreProof
import Langlands.Endoscopy.MW.CentralProductProof
import Langlands.Endoscopy.MW.CentralFibreProof
import Langlands.Endoscopy.MW.PointedSpaceProof
import Langlands.Endoscopy.TwistedTransferFactor.NormProof

/-! # Origin independence and comparison with the geometric norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace SpaceNorm
variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F k H ≅ baseChanged F k H}
  (N : NormChart ((baseChange (baseMap F k)).mapIso α) β) (S : EndoscopicSpace N.P α H)
  {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}

local notation "αk" => Functor.mapIso (baseChange (baseMap F k)) α

private theorem balance (hS : S.IsInduced ξ) (e f : Origins N.P αk) (g : SpaceGroup k H) :
    S.pair g (classOf e) = S.pair (g * (ξ (ratio e f)).val) (classOf f) := by
  let z := ratio e f
  obtain ⟨u, hu, he⟩ := hS.2.1 z f
  have h : u = e := Subtype.ext (hu.trans (inv_mul_cancel_right _ _))
  symm
  apply Quot.sound
  refine ⟨z, ?_, ?_⟩
  · change g * (ξ z).val = g * (S.centreMap z).val
    rw [hS.1]
  · exact (congrArg classOf h).symm.trans he.symm

theorem independent [IsAlgClosed k]
    (hc : Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ) (hS : S.IsInduced ξ) :
    Independent N S := by
  intro e f t
  obtain ⟨u, hu, -⟩ := lift_unique N.P (ratio e f)
  have hs : N.sourceT u * f.val = e.val := (congrArg (· * f.val) hu).trans (inv_mul_cancel_right _ _)
  have ht : N.targetT (N.ξPoints u) = (ξ (ratio e f)).val := (hc _ u hu).symm
  refine ⟨t * u, ?_, ?_⟩
  · rw [map_mul, mul_assoc, hs]
  · rw [map_mul, map_mul, ht, balance N S hS e f]

private theorem target_central (g : SpaceGroup k H) :
    N.e' * rationalPoints.mapEquiv β g = g * N.e' := by
  have h := OriginChange.mapRat β N.e' g
  rw [N.central] at h
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← h]
  change g ≫ (Iso.refl (baseChanged F k H)).hom.hom.hom = g
  rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

private def chart (e : Origins N.P αk) : SpaceGroup k H ≃ S.Points :=
  (Equiv.mulRight N.e'⁻¹).trans (CentralProduct.chart S.origins S.centreMap (classOf e))

private theorem chart_apply (e : Origins N.P αk) (g : SpaceGroup k H) :
    chart N S e (g * N.e') = S.pair g (classOf e) := by
  change S.pair (g * N.e' * N.e'⁻¹) (classOf e) = _
  rw [mul_inv_cancel_right]

private theorem actions (hS : S.IsInduced ξ) (e : Origins N.P αk) (g b : SpaceGroup k H) :
    chart N S e ((rationalTwist β).left g b) = S.space.left g (chart N S e b) ∧
    chart N S e ((rationalTwist β).right b g) = S.space.right (chart N S e b) g := by
  have hm := hS.2.2.2.1
  obtain ⟨a, ha⟩ := (Equiv.mulRight N.e').surjective b
  change a * N.e' = b at ha
  subst b
  constructor
  · change chart N S e (g * (a * N.e')) = _
    rw [← mul_assoc, chart_apply, chart_apply]
    exact (hm g a (classOf e)).1.symm
  · change chart N S e (a * N.e' * rationalPoints.mapEquiv β g) = _
    rw [mul_assoc, target_central N, ← mul_assoc, chart_apply, chart_apply]
    exact (hm g a (classOf e)).2.symm

private theorem conjugate (hS : S.IsInduced ξ) (e : Origins N.P αk) (g b : SpaceGroup k H) :
    chart N S e ((rationalTwist β).conj g b) = S.space.conj g (chart N S e b) := by
  rw [TwistedSpace.conj, TwistedSpace.conj, (actions N S hS e g _).2,
    (actions N S hS e g⁻¹ b).1]

private theorem compares (hS : S.IsInduced ξ) (hi : Independent N S)
    (e : Origins N.P αk) (he : e.val = N.e) (b : SpaceGroup k H) :
    image N S (chart N S e b) = classImage N b := by
  ext a
  constructor
  · rintro ⟨f, t, x, y, hx, hy⟩
    obtain ⟨s, hs, ht⟩ := hi f e t
    refine ⟨s, x, y, ?_, ?_⟩
    · rw [hs, he] at hx
      exact hx
    · apply (chart N S e).injective
      rw [conjugate N S hS, chart_apply, ← ht, hy]
  · rintro ⟨t, x, y, hx, hy⟩
    refine ⟨e, t, x, y, ?_, ?_⟩
    · rw [he, hx]
    · rw [← chart_apply N S, ← conjugate N S hS, hy]
theorem classes [CharZero k] [IsAlgClosed k] (φ : SpaceGroup k H ≃ S.Points)
    (hf : Coordinates N S φ) (hw : N.WeylCompatibility) : ClassMap N S φ := by
  have him (b : S.Points) : image N S b = classImage N (φ.symm b) := by
    rw [← hf.2.2, φ.apply_symm_apply]
  have hgeom := geometricNorm _ _ αk β N hw
  constructor
  · intro a
    constructor
    · intro ha
      obtain ⟨t, x, hx⟩ := ((torusReduction _ αk N.P N.e N.a N.pinned).2 a).1.mp ha
      refine ⟨φ ((rationalTwist β).conj 1 (N.targetT (N.ξPoints t) * N.e')), ?_⟩
      rw [hf.2.2]
      exact ⟨t, x, 1, hx, rfl⟩
    · rintro ⟨b, hb⟩
      rw [him] at hb
      exact ((hgeom _).2.2 a hb).1
  · intro b
    have h := hgeom (φ.symm b)
    refine ⟨by rw [him]; exact h.1, ?_, ?_⟩
    · intro y
      have he : φ.symm (S.space.conj y b) = (rationalTwist β).conj y (φ.symm b) := by
        apply φ.injective
        rw [φ.apply_symm_apply, (hf.2.1 y _).2.2, φ.apply_symm_apply]
      rw [him, he, him b]
      exact h.2.1 y
    · rw [him]
      exact fun a ha => (h.2.2 a ha).2

private theorem unique {φ ψ : SpaceGroup k H ≃ S.Points}
    (hf : Coordinates N S φ) (hg : Coordinates N S ψ) : φ = ψ := by
  obtain ⟨e, he, hu⟩ := hf.1
  obtain ⟨f, hff, hv⟩ := hg.1
  have : f = e := Subtype.ext (hff.trans he.symm)
  subst f
  apply Equiv.ext
  intro b
  obtain ⟨a, ha⟩ := (Equiv.mulRight N.e').surjective b
  change a * N.e' = b at ha
  subst b
  exact (hu a).trans (hv a).symm

theorem identify [IsAlgClosed k] [LocallyOfFiniteType G.X.hom]
    (hS : S.IsInduced ξ) (hi : Independent N S) : ∃ φ, Coordinates N S φ := by
  let e : Origins N.P αk := ⟨N.e, (fibre_iff N.P αk N.e).mpr ⟨N.a, N.pinned⟩⟩
  refine ⟨chart N S e, ⟨e, rfl, chart_apply N S e⟩, ?_, compares N S hS hi e rfl⟩
  intro g b
  have h := actions N S hS e g b
  exact ⟨h.1, h.2, conjugate N S hS e g b⟩

end SpaceNorm

theorem spaceNorm : SpaceNormStatement.{u} := by
  intro F k _ _ _ _ _ G H _ _ _ α β N S ξ hc hS
  have hi := SpaceNorm.independent N S hc hS
  obtain ⟨φ, hf⟩ := SpaceNorm.identify N S hS hi
  exact ⟨hi, φ, ⟨hf, SpaceNorm.classes N S φ hf⟩, fun ψ hg => SpaceNorm.unique N S hg.1 hf⟩

end Langlands.Endoscopy.MW
