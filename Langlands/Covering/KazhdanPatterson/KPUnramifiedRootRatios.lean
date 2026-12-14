import Langlands.Covering.KazhdanPatterson.KPCuspidalPrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.LocalField.RingEquivTransport
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.RankinSelberg.HighlyRamified.UnitarySpherical
import Langlands.Representation.Classification.SegmentIntervalLinkage
import Langlands.Representation.Classification.CuspidalIntegralTwistFreenessProof

/-! # Excluding the two exceptional root ratios for an irreducible spherical series -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory GeneralLinear Langlands.Correspondence Langlands.Unramified
open PadicField.TopologicalData

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) {r : ℕ}

local notation "T" => F.canonicalTopologicalData

private theorem datum_twist (a b : ℂˣ)
    (h : ∀ x : F.Carrierˣ, (character F b x : ℂ) =
      ((T).normalizedAbs x : ℂ) * (character F a x : ℂ)) :
    unramifiedCuspidalDatum F b = (unramifiedCuspidalDatum F a).twist 1 := by
  let A := rankOneSupercuspidalObject.{0, 0} F (character F a)
  let B := rankOneSupercuspidalObject.{0, 0} F (character F b)
  let χ := (T).determinantPowerCharacter 1 1
  let A' := SupercuspidalRep.twist χ ((T).isOpen_ker_determinantPowerCharacter 1 1)
    ((T).ker_determinant_le_ker_determinantPowerCharacter 1 1) A
  have he (g : GeneralLinear 1 F.Carrier) : (χ g : ℂ) =
      ((T).normalizedAbs (determinant g) : ℂ) := by
    rw [show (χ g : ℂ) = _ from coe_realPowerCharacter ((T).determinantNorm 1) 1 g,
      Real.rpow_one, (T).determinantNorm_coe]
  let E : B.obj.representation.Equiv A'.obj.representation := by
    refine Representation.Equiv.mk (LinearEquiv.refl ℂ (ULift.{0} ℂ)) ?_
    intro g
    apply LinearMap.ext
    intro x
    change (character F b (determinant g) : ℂ) • x =
      (χ g : ℂ) • ((character F a (determinant g) : ℂ) • x)
    rw [h, he, mul_smul]
  have hcls : B.isoClass = A'.isoClass :=
    (SupercuspidalRep.isoClass_eq_iff B A').mpr ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso E)⟩
  exact congrArg (fun c => (⟨1, Nat.one_pos, c⟩ : (T).CuspidalDatum.{0,0})) hcls

private theorem singleton_linked (ρ : (T).CuspidalDatum.{0,0}) :
    ((T).singletonSegment ρ).IsLinked ((T).singletonSegment (ρ.twist 1)) := by
  have ha : ((T).singletonSegment ρ).HasIntegralCoordinates ρ 0 0 :=
    ⟨by simp [singletonSegment], by simp [singletonSegment]⟩
  have hb : ((T).singletonSegment (ρ.twist 1)).HasIntegralCoordinates ρ 1 1 :=
    ⟨by simp [singletonSegment], by simp [singletonSegment]⟩
  exact ((ha.precedes_iff (Classification.cuspidalIntegralTwistFreeness.{0,0} F T) hb).mpr
    (by norm_num [Segment.IntervalPrecedes])).isLinked

/-- In an irreducible full unramified series no inducing character is the
absolute-value twist of another. -/
theorem principalSeries_ne_norm_twist (z : Fin (r+1) → ℂˣ)
    (hi : (principalSeriesOfTuple F z).IsIrreducible) (i j : Fin (r+1)) :
    ¬ ∀ x : F.Carrierˣ, (character F (z i) x : ℂ) =
      ((T).normalizedAbs x : ℂ) * (character F (z j) x : ℂ) := by
  let ρ := fun k => unramifiedCuspidalDatum F (z k)
  let A := fun k => rankOneSupercuspidalObject.{0,0} F (character F (z k))
  have h : ∑ k, (ρ k).rank = r + 1 := by simp [ρ, unramifiedCuspidalDatum]
  let d := SegmentProductDatum.ofCuspidals T ρ h A
  have hs : d.HasSegmentSocles :=
    SegmentProductDatum.ofCuspidals_hasSegmentSocles T ρ h A (fun _ => rfl)
  have e := SmoothRep.equivOfIso (SegmentProductDatum.ofCuspidalsInducedIso T ρ h A)
  have he : (T).cuspidalProductInduced ρ h A = unitaryBlock F z := rfl
  rw [he] at e
  have hu := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv
    (RankinSelberg.HighlyRamified.unitaryBlockEquiv F z)).mpr hi
  have hd : d.induced.representation.IsIrreducible :=
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr hu
  have hun := (Classification.segmentSocleProductIrreducibility.{0,0} F T r d hs).mp hd
  have hm (k : Fin (r+1)) : (T).singletonSegment (ρ k) ∈ d.multisegment :=
    List.mem_ofFn.mpr ⟨k, rfl⟩
  intro hbad
  apply hun _ (hm j) _ (hm i)
  rw [show ρ i = (ρ j).twist 1 from datum_twist F _ _ hbad]
  exact singleton_linked F _

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (e : F.Carrier ≃+* L)

/-- The unramified character of uniformizer value `a` in a second field model. -/
def kpTransportCharacter (a : ℂˣ) : Lˣ →* ℂˣ :=
  (character F a).toMonoidHom.comp (Units.map e.symm.toMonoidHom)

/-- The transported character ratios obey the KP principal series root
condition with either orientation of the root. -/
theorem kpTransportCharacter_ratios (he : Continuous e) (he' : Continuous e.symm)
    (z : Fin (r+1) → ℂˣ) (hi : (principalSeriesOfTuple F z).IsIrreducible)
    (i j : Fin (r+1)) :
    let χ := fun k => kpTransportCharacter F e (z k)
    χ i / χ j ≠ kpAbsoluteValueCharacter L ∧ χ i / χ j ≠ (kpAbsoluteValueCharacter L)⁻¹ := by
  intro χ
  have h (s t : Fin (r+1)) : χ s / χ t ≠ kpAbsoluteValueCharacter L := by
    intro hst
    apply principalSeries_ne_norm_twist F z hi s t
    intro x
    let y := Units.map e.toMonoidHom x
    have hy (k) : χ k y = character F (z k) x := by
      change character F (z k) (Units.map e.symm.toMonoidHom y) = _
      congr 1
      ext
      exact e.symm_apply_apply _
    have hval := DFunLike.congr_fun hst y
    rw [MonoidHom.div_apply, hy, hy, div_eq_iff_eq_mul] at hval
    rw [hval, Units.val_mul, kpAbsoluteValueCharacter_apply,
      ← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact congrArg (fun a : ℝ => (a : ℂ) * (character F (z t) x : ℂ))
      (LocalField.residueNormalizedAbsoluteValue_map e he he' x)
  refine ⟨h i j, fun hij => h j i ?_⟩
  apply MonoidHom.ext
  intro x
  have heq := congrArg Inv.inv (DFunLike.congr_fun hij x)
  simpa only [MonoidHom.div_apply, MonoidHom.inv_apply, div_eq_mul_inv, mul_inv_rev, inv_inv] using heq

open Langlands.Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open CompletionPadic

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Every outside component has an ordered series whose transported inducing
characters satisfy the two root exclusions used on the cover. -/
theorem KPSphericalCuspidalFamily.exists_regular_principalSeries
    {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} {ev : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion}
    {V : Finset (Global.FinitePlace K)}
    (i : KPSphericalCuspidalFamily n r ev V) (w : {v // v ∉ V})
    (hc : Continuous (ev w.val) ∧ Continuous (ev w.val).symm) :
    ∃ z : Fin (r+1) → ℂˣ, Eigenvalues.ofTuple z = i.parameters w ∧
      Monotone (fun j => ‖(z j : ℂ)‖) ∧
      (kpCompletionPrincipalSeries w.val (ev w.val) z).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent i.val.1 w.val
        ((kpCompletionPrincipalSeries w.val (ev w.val) z).comp
          (Matrix.GeneralLinearGroup.map (ev w.val).toRingHom)) ∧
      ∀ a b, let χ := fun k => kpTransportCharacter (padicField w.val) (ev w.val) (z k)
             let ν := kpAbsoluteValueCharacter (HeightOneSpectrum.adicAbv K w.val).Completion
             χ a / χ b ≠ ν ∧ χ a / χ b ≠ ν⁻¹ := by
  obtain ⟨z, hz, hm, hi, hloc⟩ := i.exists_principalSeries w
  refine ⟨z, hz, hm, hi, hloc, ?_⟩
  let a := Matrix.GeneralLinearGroup.map (n := Fin (r+1)) (ev w.val).symm.toRingHom
  have hs : Function.Surjective a := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map (ev w.val).toRingHom g, ?_⟩
    ext j k
    simp [a]
  have hir := (Clifford.isIrreducible_comp_iff_of_surjective a hs
    (principalSeriesOfTuple (padicField w.val) z)).mp hi
  apply kpTransportCharacter_ratios (padicField w.val) (ev w.val) _ _ z hir
  · change @Continuous _ _ (padicField w.val).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K w.val).Completion)) (ev w.val)
    rw [← completion_topology_eq w.val]
    exact hc.1
  · change @Continuous _ _
      (inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K w.val).Completion))
      (padicField w.val).canonicalTopologicalData.topology (ev w.val).symm
    rw [← completion_topology_eq w.val]
    exact hc.2

end Langlands.KazhdanPatterson
