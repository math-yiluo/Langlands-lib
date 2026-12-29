import Langlands.Endoscopy.Nonstandard.FullLeviClassPoints

/-! # Full Levi models in prescribed root coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.FullLevi

open Nonstandard Nonstandard.PrescribedDiagrams.Realization SplittingFieldLift GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000

variable {D D' : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- The action on the root datum of a pinning in a second system of coordinates. -/
def transportAction (L : RootPairing.Equiv D.datum D'.datum) (ρ : Γ →* D.datum.Aut) :
    Γ →* D'.datum.Aut where
  toFun s := L.comp ((ρ s).comp (L.symm _ _))
  map_one' := by
    rw [map_one]
    apply RootPairing.Equiv.weightHom_injective
    ext χ : 1
    exact L.weightEquiv.apply_symm_apply χ
  map_mul' a b := by
    rw [map_mul]
    apply RootPairing.Equiv.weightHom_injective
    ext χ : 1
    change L.weightEquiv ((ρ a).weightEquiv ((ρ b).weightEquiv (L.weightEquiv.symm χ))) =
      L.weightEquiv ((ρ a).weightEquiv (L.weightEquiv.symm
        (L.weightEquiv ((ρ b).weightEquiv (L.weightEquiv.symm χ)))))
    rw [LinearEquiv.symm_apply_apply]

theorem transportAction_weight (L : RootPairing.Equiv D.datum D'.datum)
    (ρ : Γ →* D.datum.Aut) (s : Γ) (χ : D.X) :
    (transportAction L ρ s).weightEquiv (L.weightEquiv χ) =
      L.weightEquiv ((ρ s).weightEquiv χ) := by
  change L.weightEquiv ((ρ s).weightEquiv (L.weightEquiv.symm (L.weightEquiv χ))) = _
  rw [LinearEquiv.symm_apply_apply]

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [Finite Γ] [CharZero F]
  (A : DiagramPinned F K) {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  (hG : IsConnectedReductive A.group)
  (B : IntegralModel ↥𝒪[F] F A.group) (hB : IsReductive B.group)

local notation "Ω" => SeparableClosure F

local instance coordinateAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).X.hom := by
  change IsAffineHom (Limits.pullback.snd A.group.X.hom (algebraBaseMap F Ω))
  infer_instance

/-- The full Levi with a choice of root coordinates on the integral pinning.
The underlying group, inclusion and model are independent of those coordinates. -/
def coordinateLevi (charts : LocalParabolics B (𝟙 A.group))
    (Q : GaloisPinningData F Ω A.group) [IsAffineHom Q.torus.toGrp.X.hom]
    (E : RootPairing.Equiv D.datum Q.toSplitPinning.rootDatum)
    (hQ : RationalKostant.Compatible π ρ Q (leviCoordinates Q.toSplitPinning E)) :
    LocalLevi π ρ Set.univ where
  G := A.group
  M := A.group
  ag' := isAffine_of_isAffineHom A.group.X.hom
  sg := hG.smooth
  am' := isAffine_of_isAffineHom A.group.X.hom
  redG := hG
  redM := hG
  B := B
  smooth := hB.smooth
  special := hB.isConnectedReductive_algebraMap 𝓀[F]
  i := 𝟙 A.group
  parabolics := charts
  Q := Q
  P := Q
  A := leviCoordinates Q.toSplitPinning E
  L := leviCoordinates Q.toSplitPinning E
  torus := Iso.refl Q.torus
  commutes := (Category.comp_id _).trans (Category.id_comp Q.inclusion).symm
  lattice := by
    intro χ
    change (CommGroupScheme.baseChange (algebraBaseMap F Ω)).map (𝟙 Q.torus) ≫
      (leviCoordinates Q.toSplitPinning E).weight χ = (leviCoordinates Q.toSplitPinning E).weight χ
    rw [(CommGroupScheme.baseChange (algebraBaseMap F Ω)).map_id, Category.id_comp]
  closed := by
    rw [Category.comp_id]
    exact Q.isMaximalTorus.2.1
  ambient := hQ
  levi := hQ
  weylG := isUnit_weyl Q.toSplitPinning
  weylM := isUnit_weyl Q.toSplitPinning

/-- Integral coordinates for the full Levi together with the conjugating
element and the change of torus back to the prescribed geometric pinning. -/
structure CoordinateModel (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut)
    (φ : Ω ≃ₐ[F] K) (L : RootPairing.Equiv D.datum A.datum.datum) where
  charts : LocalParabolics B (𝟙 A.group)
  Q : GaloisPinningData F Ω A.group
  [affine : IsAffineHom Q.torus.toGrp.X.hom]
  E : RootPairing.Equiv D.datum Q.toSplitPinning.rootDatum
  compatible : RationalKostant.Compatible π ρ Q (leviCoordinates Q.toSplitPinning E)
  integral : (coordinateLevi A hG B hB charts Q E compatible).Integral
  m : Points Ω A.group
  t : (sepPin φ A.pin).toSplitPinning.torus ≅ Q.toSplitPinning.torus
  conjugates : ConjugatesTori Ω A.pin.inclusion Q.inclusion m t
  weight : (leviCoordinates Q.toSplitPinning E).weight.trans (chartPullback t) =
    L.weightEquiv.trans (sepDatum φ A.pin).weightEquiv

attribute [instance] CoordinateModel.affine

namespace CoordinateModel

variable {A hG B hB} {φ : SeparableClosure F ≃ₐ[F] K} {L : RootPairing.Equiv D.datum A.datum.datum}

abbrev levi (R : CoordinateModel A hG B hB π ρ φ L) : LocalLevi π ρ Set.univ :=
  coordinateLevi A hG B hB R.charts R.Q R.E R.compatible

/-- An intertwining identity on weights suffices to choose an integral
full Levi in the new coordinates. -/
theorem nonempty (hqs : IsQuasiSplit A.group) (hc : A.RationalChamber)
    (hr : ∀ (τ : Gal(Ω/F)) (χ : D.X),
      (A.pin.galoisAction ((φ.symm.trans τ).trans φ)).weightEquiv (L.weightEquiv χ) =
        L.weightEquiv ((ρ (π.proj τ)).weightEquiv χ)) :
    Nonempty (CoordinateModel A hG B hB π ρ φ L) := by
  have ha : GaloisRealizes A π (transportAction L ρ) φ := by
    intro τ
    apply RootPairing.Equiv.weightHom_injective
    ext x : 1
    obtain ⟨χ, rfl⟩ := L.weightEquiv.surjective x
    exact (transportAction_weight L ρ (π.proj τ) χ).trans (hr τ χ).symm
  obtain ⟨charts, Q, hT, E, hQ, hi, g, t, hg, ht⟩ :=
    exists_localLevi A π φ hqs hc ha B hB
  have hk : RationalKostant.Compatible π ρ Q
      (leviCoordinates Q.toSplitPinning (E.comp L)) := by
    refine ⟨hQ.pinned, fun τ χ => ?_⟩
    have hh := hQ.action τ (L.weightEquiv χ)
    rw [transportAction_weight] at hh
    exact hh
  let m : Points Ω A.group :=
    Lie.affineBaseChangeEquiv F Ω A.group Ω (AffineWeil.sectionsCoeffEquiv Ω _ g)
  have hm : sectionOver Ω m = g := by
    simp only [sectionOver, m, MulEquiv.symm_apply_apply]
  refine ⟨⟨charts, Q, E.comp L, hk, ⟨hi.torus, hi.ambient, hi.levi⟩, m, t, ?_, ?_⟩⟩
  · unfold ConjugatesTori
    rw [hm]
    exact hg.symm
  · ext χ : 1
    exact DFunLike.congr_fun (weight_trans_chartPullback φ A.pin Q E t ht) (L.weightEquiv χ)

end CoordinateModel
end Langlands.Endoscopy.Weighted.FullLevi
