import Langlands.Ngo.Nonstandard.MarkedDiscExtension
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Extending a coordinate system on a marked disc -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Nonstandard.MarkedDisc
open Hitchin Hitchin.JetFlat

variable {I : Type u}

open MvPolynomial in
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem polynomialSquare (I : Type u) {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) :
    IsPullback (sm (MvPolynomial.map (σ := I) g)) (sm (C (σ := I))) (sm C) (sm g) := by
  let _ := g.toAlgebra
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R (MvPolynomial I R) S (MvPolynomial I S))

theorem coord_restrict {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (g : R →+* S) (b : sp T ⟶ sp (MvPolynomial I S)) (i : I) :
    coord (b ≫ sm (MvPolynomial.map g)) i = coord b i := by
  have hb : Spec.preimage (b ≫ sm (MvPolynomial.map g)) =
      CommRingCat.ofHom (MvPolynomial.map (σ := I) g) ≫ Spec.preimage b := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  unfold coord
  rw [hb]
  change (Spec.preimage b).hom (MvPolynomial.map g (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]

variable {k K L Ω : Type u} [Field k] [Field K] [Field L] [Field Ω]
    {X : Over (sp k)} {C : Over X.left} {t : sp K ⟶ sp k} {σ : sp L ⟶ sp k}
    (d : FormalDisc X t) (a : DiscTrivialization C d I) (φ : K →+* L) (h : sm φ ≫ t = σ)

/-- Forget the extended constants on the pullback of the family to the disc. -/
def restrictDisc : pullback C.hom (extend d φ h).toCurve ⟶ pullback C.hom d.toCurve :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ sm (PowerSeries.map φ)) (by
    rw [pullback.condition, Category.assoc, toCurve_extend])

theorem discSquare :
    IsPullback (restrictDisc (C := C) d φ h ≫ a.iso.hom)
      (pullback.snd _ _) (sm (MvPolynomial.C (σ := I))) (sm (PowerSeries.map φ)) := by
  have sq : IsPullback (restrictDisc (C := C) d φ h) (pullback.snd _ _)
      (pullback.snd _ _) (sm (PowerSeries.map φ)) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback _ _)
    rw [restrictDisc, pullback.lift_fst, ← toCurve_extend d φ h]
    exact IsPullback.of_hasPullback _ _
  apply sq.of_iso (Iso.refl _) a.iso (Iso.refl _) (Iso.refl _) <;> simp [a.over]

/-- The Cartesian chart in the same variables over the extended disc. -/
def extendChart : DiscTrivialization C (extend d φ h) I where
  iso := (discSquare d a φ h).isoIsPullback _ _ (polynomialSquare I (PowerSeries.map φ))
  «over» := IsPullback.isoIsPullback_hom_snd ..

theorem extendChart_restrict :
    (extendChart d a φ h).iso.hom ≫ sm (MvPolynomial.map (PowerSeries.map φ)) =
      restrictDisc d φ h ≫ a.iso.hom :=
  IsPullback.isoIsPullback_hom_fst ..

variable {ρ : sp Ω ⟶ sp k} (ψ : L →+* Ω) (hψ : sm ψ ≫ σ = ρ)
    (χ : K →+* Ω) (hχ : sm χ ≫ t = ρ)

theorem twice_extend (hc : ψ.comp φ = χ) :
    (extend d φ h).extend ψ hψ = d.extend χ hχ := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst ..).trans (pullback.lift_fst ..).symm
  · rw [FormalDisc.extend, FormalDisc.extend, pullback.lift_snd, pullback.lift_snd,
      toCurve_extend, ← Category.assoc, sm_comp, ← PowerSeries.map_comp, hc]

/-- The whole arc, in the extended chart, agrees with the arc read directly
using the composite field embedding. -/
theorem localArc_extendChart (hc : ψ.comp φ = χ) (s : Parameter X C (Over.mk ρ)) :
    localArc ψ (extend d φ h) hψ (extendChart d a φ h) s = localArc χ d hχ a s := by
  let b := pullback.lift ((extend d φ h).extend ψ hψ ≫ s.left) (sm (PowerSeries.map ψ))
    ((extend d φ h).extend_parameter ψ hψ s)
  let c := pullback.lift (d.extend χ hχ ≫ s.left) (sm (PowerSeries.map χ)) (d.extend_parameter χ hχ s)
  have hb : b ≫ restrictDisc d φ h = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, restrictDisc, pullback.lift_fst, show b ≫ _ = _ from pullback.lift_fst ..,
        twice_extend d φ h ψ hψ χ hχ hc]
      exact (pullback.lift_fst ..).symm
    · rw [Category.assoc, restrictDisc, pullback.lift_snd, ← Category.assoc,
        show b ≫ _ = _ from pullback.lift_snd .., sm_comp, ← PowerSeries.map_comp, hc]
      exact (pullback.lift_snd ..).symm
  funext i
  change coord (b ≫ (extendChart d a φ h).iso.hom) i = coord (c ≫ a.iso.hom) i
  rw [← coord_restrict (PowerSeries.map φ), Category.assoc, extendChart_restrict,
    ← Category.assoc, hb]

theorem tuple_extendChart {n N : ℕ} (δ : Fin n → FormalDisc X t)
    (τ : ∀ i, DiscTrivialization C (δ i) I)
    (hc : ψ.comp φ = χ) (s : Parameter X C (Over.mk ρ)) :
    jetTuple (N := N) ψ hψ (fun i => extend (δ i) φ h)
      (fun i => extendChart (δ i) (τ i) φ h) s = jetTuple χ hχ δ τ s := by
  funext j
  unfold jetTuple
  rw [localArc_extendChart _ _ φ h ψ hψ χ hχ hc]

end Langlands.Ngo.Nonstandard.MarkedDisc
