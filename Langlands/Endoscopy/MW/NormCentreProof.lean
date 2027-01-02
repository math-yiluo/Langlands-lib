import Langlands.Endoscopy.MW.NormCentre
import Langlands.Endoscopy.MW.RootCentreProof
import Langlands.Endoscopy.MW.EndoscopicSpaceProof
import Langlands.Endoscopy.MW.PointedSpaceProof

/-! # Central equivariance, translation and induction from a norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor
universe u

attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace NormCentre

private theorem conj_central {X : Type*} [Group X] (x : X) (z : Subgroup.center X) :
    x * z.val * x⁻¹ = z.val := by
  rw [Subgroup.mem_center_iff.mp z.property x, mul_inv_cancel_right]

private theorem of_conj {X : Type*} [Group X] {x t : X} (z : Subgroup.center X)
    (h : z.val = x⁻¹ * t * x) : t = z.val := by
  calc
    t = x * z.val * x⁻¹ := by rw [h]; group
    _ = _ := conj_central x z

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H}
  (N : NormChart α β)

theorem of_diagram (g h) (D : CarriesDiagram N N g h) : CarriesTori N g h := by
  obtain ⟨s, r, x, y, u, eq, hs, ht, -⟩ := D
  exact ⟨x, y, fun t => ⟨s t, hs t, by rw [ht, eq]⟩⟩

private theorem twist_lift (z : Subgroup.center (rationalPoints G)) (t)
    (ht : N.sourceT t = z.val) :
    N.sourceT (rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom) t) =
      (Subgroup.centerCongr (rationalPoints.mapEquiv α) z).val := by
  have hs : rationalPoints.mapEquiv (adjointAt α N.e) (N.sourceT t) =
      N.sourceT (rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom) t) := by
    change (t ≫ N.P.inclusion.hom.hom) ≫ (adjointAt α N.e).hom.hom.hom =
      (t ≫ (CommGroupScheme.groupHom N.a.torusIso.hom).hom.hom) ≫ N.P.inclusion.hom.hom
    rw [← N.pinned, Category.assoc, ← Grp.comp_hom_hom, N.a.square, Grp.comp_hom_hom,
      Category.assoc]
  rw [← hs, ht, OriginChange.mapRat]
  exact conj_central N.e (Subgroup.centerCongr (rationalPoints.mapEquiv α) z)

variable [IsAlgClosed k]
  {ξ : Subgroup.center (rationalPoints G) →* Subgroup.center (rationalPoints H)}
  (hc : Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ)
include hc

theorem invariant (z : Subgroup.center (rationalPoints G)) :
    ξ (Subgroup.centerCongr (rationalPoints.mapEquiv α) z) = ξ z := by
  obtain ⟨t, ht, -⟩ := lift_unique N.P z
  let s := rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom) t
  have hk : N.ξPoints (t * s⁻¹) = 1 := (N.kernel _).mpr ⟨t, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at hk
  apply Subtype.ext
  exact (hc _ s (twist_lift N z t ht)).trans
    ((congrArg N.targetT hk.symm).trans (hc z t ht).symm)

theorem equivariant (g h) (D : CarriesTori N g h) (z : Subgroup.center (rationalPoints G)) :
    h (ξ z).val = (ξ (Subgroup.centerCongr g z)).val := by
  obtain ⟨x, y, d⟩ := D
  obtain ⟨t, ht, -⟩ := lift_unique N.P z
  obtain ⟨s, hs, hr⟩ := d t
  have hs' : N.sourceT s = (Subgroup.centerCongr g z).val :=
    of_conj (x := x) _ ((congrArg g ht.symm).trans hs)
  calc
    h (ξ z).val = y⁻¹ * N.targetT (N.ξPoints s) * y := (congrArg h (hc z t ht)).trans hr
    _ = _ := by
      have he : N.targetT (N.ξPoints s) = (ξ (Subgroup.centerCongr g z)).val := (hc _ s hs').symm
      rw [he]
      simpa only [inv_inv] using conj_central y⁻¹ (ξ (Subgroup.centerCongr g z))

omit hc in
private theorem translate_conj {X : Type*} [Group X] (θ : MulAut X) (z : Subgroup.center X)
    (x u e : X) : x⁻¹ * (z.val * u * e) * θ x = z.val * (x⁻¹ * (u * e) * θ x) := by
  rw [mul_assoc z.val, ← mul_assoc x⁻¹ z.val, Subgroup.mem_center_iff.mp z.property]
  simp only [mul_assoc]

private theorem forward (z : Subgroup.center (rationalPoints G)) {b a} (h : N.Related b a) :
    N.Related ((ξ z).val * b) (z.val * a) := by
  obtain ⟨t, x, y, rfl, rfl⟩ := h
  obtain ⟨s, hs, -⟩ := lift_unique N.P z
  have h₁ : N.sourceT s = z.val := hs
  have h₂ : N.targetT (N.ξPoints s) = (ξ z).val := (hc z s hs).symm
  refine ⟨s * t, x, y, ?_, ?_⟩
  · rw [map_mul, h₁]
    exact translate_conj (rationalPoints.mapEquiv α) z x _ N.e
  · rw [map_mul, map_mul, h₂]
    exact translate_conj (rationalPoints.mapEquiv β) (ξ z) y _ N.e'

theorem translates : Translates N ξ := by
  intro z b a
  refine ⟨fun h => ?_, forward N hc z⟩
  simpa only [map_inv, Subgroup.coe_inv, inv_mul_cancel_left] using forward N hc z⁻¹ h

end NormCentre
open NormCentre

theorem normCentre : NormCentreStatement.{u} := by
  intro F k _ _ _ _ G H _ _ _ α β N
  refine ⟨of_diagram N, ?_⟩
  intro hf hσ
  obtain ⟨ξ, hc, hu⟩ := restriction_unique N.P N.Q _ hf
  have hi := invariant N hc
  have he := fun σ => equivariant N hc _ _ (hσ σ)
  exact ⟨ξ, ⟨hc, hi, he, translates N hc, endoscopicSpace N.P α H ξ hi he⟩,
    fun c h => hu c h.1⟩

end Langlands.Endoscopy.MW
