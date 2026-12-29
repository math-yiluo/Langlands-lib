import Langlands.Endoscopy.Rigid.Global.AdjustedDescent
import Langlands.Endoscopy.Rigid.Global.SettingEmbeddings
import Langlands.Endoscopy.Rigid.Global.PlaceCoordinates

/-! # Descent of an adjusted point in global torus coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Galois
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic PlusDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} (R : Langlands.Endoscopy.Global.Realization D)
  {v : Place F} (c : CentralAdjustment (D.localizeStandard v))
  {H : GroupScheme (Spec (CommRingCat.of F))} (m : DualModel F H R.galoisL) (b : Choice F H)

local notation "K" => AlgebraicClosure F

/-- The chosen decomposition subgroup acts on the global cocharacters
through the Galois form of the realized dual group. -/
def localAction (S : Langlands.Endoscopy.Global.Setting F) (v : Place F) (b : Choice F H) :=
  (torusAction b).comp (decomp (settingEmbeddings S) v).toMonoidHom

theorem adjusted_weil (z : TorusDualPoints b) (hz : m.embed b z = adjustedMatrix c)
    (w : S.Wv v) (x : b.lattice K) :
    z (ofAdd (localAction S v b (settingProjection S v w) x)) = z (ofAdd x) := by
  have hm : adjustedMatrix c ∈ R.galoisL.dual := (m.isDual b).2.1 ⟨z, hz⟩
  obtain ⟨g, hg, hfix⟩ := adjusted_lifts R c hm w⁻¹
  let σ : Gal(K/F) := S.projection (S.localization v w⁻¹)
  have hg' : (g, σ) ∈ R.galoisL.group := by
    unfold σ
    rw [S.commutes]
    exact hg
  obtain ⟨u, hu, he⟩ := (m.isDual b).2.2.2.2.2 σ
  have hgu : g⁻¹ * u ∈ R.galoisL.dual := by
    have h := R.galoisL.group.mul_mem (R.galoisL.group.inv_mem hg') hu
    change (g⁻¹ * u, σ⁻¹ * σ) ∈ R.galoisL.group at h
    rw [inv_mul_cancel] at h
    exact h
  have hc := adjusted_commute R c _ hgu
  have hf : z.comp (torusAction b σ⁻¹).toAddMonoidHom.toMultiplicative = z := by
    apply (m.isDual b).1
    rw [← he, hz]
    calc u * adjustedMatrix c * u⁻¹ =
        g * (g⁻¹ * u) * adjustedMatrix c * (g * (g⁻¹ * u))⁻¹ := by rw [mul_inv_cancel_left]
      _ = g * adjustedMatrix c * g⁻¹ := by
        rw [mul_assoc g, ← hc, mul_inv_rev, ← mul_assoc, mul_assoc g, mul_inv_cancel_right]
      _ = _ := hfix
  have hd : decomp (settingEmbeddings S) v (settingProjection S v w) = σ⁻¹ := by
    rw [settingProjection_commutes]
    unfold σ
    rw [map_inv, map_inv, inv_inv]
  change z (ofAdd (torusAction b (decomp (settingEmbeddings S) v (settingProjection S v w)) x)) = _
  rw [hd]
  exact DFunLike.congr_fun hf (ofAdd x)

theorem adjusted_decomposition (z : TorusDualPoints b) (hz : m.embed b z = adjustedMatrix c)
    (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) (x : b.lattice K) :
    z (ofAdd (torusAction b (decomp (settingEmbeddings S) v σ) x)) = z (ofAdd x) := by
  obtain ⟨E, hE, he⟩ := torusLatticeGaloisContinuity F K b.torus
    (isSplitTorus_baseChange_of_isSepClosure b.torus b.isMaximal.1)
  let p := decomp (settingEmbeddings S) v
  obtain ⟨w, r, hr, hw⟩ := (settingProjection_dense S v).exists_mem_open
    ((E.fixingSubgroup_isOpen.leftCoset (p σ)).preimage p.continuous)
    ⟨σ, 1, E.fixingSubgroup.one_mem, mul_one (p σ)⟩
  have hr1 : torusAction b r = 1 := (he r ((IntermediateField.mem_fixingSubgroup_iff E r).mp hr)).2
  have hw' : p σ * r = p (settingProjection S v w) := hw
  have hρ : localAction S v b (settingProjection S v w) = torusAction b (p σ) := by
    change torusAction b (p (settingProjection S v w)) = _
    rw [← hw', map_mul, hr1, mul_one]
  rw [← hρ]
  exact adjusted_weil R c m b z hz w x

/-- The adjustment at a single place, expressed on a global quotient
torus, yields a unique plus character of the completed pair. -/
theorem existsUnique_adjusted_place {X : ReductiveObject F} (h : X.IsValid K)
    (a : CompatibleChoices X.q) (M : DualModel F X.G R.galoisL) (t : TorusDualPoints a.target)
    (ht : ordinaryPoint a M t = adjustedMatrix c) :
    ∃! s : ReductiveDualPlus (completedReductivePair_valid X v h),
      placeCoordinates (settingEmbeddings S) h a v s = t := by
  apply existsUnique_place (settingEmbeddings S) h a v M t
  · rw [ht]
    exact adjusted_commute R c
  · exact adjusted_decomposition R c M a.source
      (t.comp (latticeMap («K» := K) a.torusMap).toAddMonoidHom.toMultiplicative) ht

end Langlands.Endoscopy.Rigid.Global
