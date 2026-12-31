import Langlands.Ngo.Nonstandard.LeviIncidence
import Langlands.Ngo.DeltaCodimension.DiscFrames
import Langlands.Ngo.DeltaCodimension.ToralDiscProof
import Langlands.Ngo.ToralPolynomialityProof

/-! # The number of prescribed jet coefficients in any disc chart -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard
namespace Langlands.Ngo.Nonstandard
open Hitchin DeltaCodimension

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/-- Compare polynomial coordinates over the power series ring itself. -/
theorem disc_card_eq {C : Over X.left} {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec (.of k)}
    {δ : FormalDisc X t} {I J : Type u} [Fintype I] [Fintype J]
    (a : DiscTrivialization C δ I) (b : DiscTrivialization C δ J) :
    Fintype.card I = Fintype.card J := by
  let f := b.iso.symm ≪≫ a.iso
  have hover : f.hom ≫ Spec.algebraMap (PowerSeries K) (MvPolynomial I (PowerSeries K)) =
      Spec.algebraMap (PowerSeries K) (MvPolynomial J (PowerSeries K)) := by
    change (b.iso.inv ≫ a.iso.hom) ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C
      (σ := I) (R := PowerSeries K))) = _
    rw [Category.assoc, a.over, ← b.over, b.iso.inv_hom_id_assoc]
    rfl
  let g : MvPolynomial I (PowerSeries K) →ₐ[PowerSeries K] MvPolynomial J (PowerSeries K) :=
    Spec.homEquivAlgHom ⟨f.hom, hover⟩
  let e : CommRingCat.of (MvPolynomial I (PowerSeries K)) ≅
      CommRingCat.of (MvPolynomial J (PowerSeries K)) :=
    { hom := Spec.preimage f.hom
      inv := Spec.preimage f.inv
      hom_inv_id := by rw [← Spec.preimage_comp, f.inv_hom_id, Spec.preimage_id]
      inv_hom_id := by rw [← Spec.preimage_comp, f.hom_inv_id, Spec.preimage_id] }
  have hi : IsIso e.hom := e.isIso_hom
  have hg : Function.Bijective g := (ConcreteCategory.isIso_iff_bijective e.hom).mp hi
  have ht := (AlgEquiv.ofBijective g hg).trdeg_eq
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
    Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype] at ht
  exact_mod_cast ht

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup CameralJetCoordinates.finite
  CameralJetCoordinates.add CameralJetCoordinates.mod CameralJetCoordinates.finV
  LinearJetFiber.addV LinearJetFiber.modV LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW

variable (H : CameralChartData.{u,v,w,z} X)

theorem disc_card {D : LineBundle X.left} {K : Type u} [Field K] [IsAlgClosed K]
    {t : Spec (.of K) ⟶ Spec (.of k)} {δ : FormalDisc X t} {I : Type u} [Fintype I]
    (a : DiscTrivialization (H.E.twistedBase D) δ I) : Fintype.card I = Module.finrank ℤ H.M := by
  let := (Spec.preimage t).hom.toAlgebra
  have hc : GoodCharacteristic K (H.pin.base.map H.i) := by
    rw [GoodCharacteristic, coxeterBound_map, ← Algebra.ringChar_eq k K]
    exact H.good
  obtain ⟨F⟩ := toralPolynomiality K H.I H.M H.N H.R (H.pin.base.map H.i) hc
  obtain ⟨e⟩ := DiscCover.lineFrame δ.toCurve D
  obtain ⟨s⟩ := DiscCover.torsorFrame δ.toCurve H.τ
  obtain ⟨b, _⟩ := toralDisc H.E δ e s F
  simpa using disc_card_eq a b

/-- Number of scalar conditions for `n` discs of common length `N`. -/
def jetCost (n N : ℕ) : ℕ := n * (Module.finrank ℤ H.M * N)

theorem jetCost_eq {D : LineBundle X.left} {n N : ℕ}
    (J : CameralJetCoordinates X (H.E.twistedBase D) n N) :
    H.jetCost n N = n * Fintype.card (J.ι × Fin N) := by
  cases n with
  | zero => simp [jetCost]
  | succ n => rw [jetCost, Fintype.card_prod, Fintype.card_fin, H.disc_card (J.τ 0)]

/-- Select a threshold before choosing the twisting bundle, the prescribed
points, their disc charts or the section coordinates. -/
theorem uniformLeviThreshold [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (n N : ℕ) (hN : 2 ≤ N) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ (J : CameralJetCoordinates X (H.E.twistedBase D) n N), Function.Surjective J.ev ∧
      ∀ (h : Function.Surjective J.ev) (w₀ : J.Index → k)
        (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens),
        J.HasLeviCharts h w₀ O (Curve.degree X D).toNat → J.HasSection h w₀ O := by
  obtain ⟨d, hd⟩ := H.leviThreshold n N hN
  refine ⟨max d ((H.jetCost n N : ℤ) + 1), ?_⟩
  intro D hD J
  obtain ⟨he, hs⟩ := hd D (le_trans (le_max_left _ _) hD) J
  refine ⟨he, fun h w₀ O => hs h w₀ O ?_⟩
  rw [← H.jetCost_eq J]
  omega

end CameralChartData
end Langlands.Ngo.Nonstandard
