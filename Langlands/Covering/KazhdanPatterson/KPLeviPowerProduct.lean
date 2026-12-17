import Langlands.Covering.KazhdanPatterson.KPLeviPowerLocalization
import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Localization of the product of covered blocks on determinant powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear NumberField IsDedekindDomain KTheory Global Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity
open ProductDetection (powerBlockHom)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
local notation "P" Y:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum Y)

section Global
variable (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "A" => coveredBlockPowerSubgroup (P C) B n

/-- The product of the adelic determinant-power blocks in the covered Levi. -/
def powerBlockProduct : (∀ i, (A) i) →* coveredLevi (P C) B :=
  MonoidHom.noncommPiCoprod (fun i => (coveredBlock (P C) B i).subtype.comp ((A) i).subtype) (by
    let := C.topology
    let := C.datum.adelicTopology
    intro i j hij x y
    exact kpAdelicBlockCommutation.2 K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff B
      i j hij x.val x.property y.val)

@[simp] theorem powerBlockProduct_mulSingle (i : Fin B.length) (x : (A) i) :
    C.powerBlockProduct B (Pi.mulSingle i x) = x.val.val := by
  unfold powerBlockProduct
  erw [MonoidHom.noncommPiCoprod_mulSingle]
  rfl

end Global

variable (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" Y:arg => kpFinitePlaceTwistedCocycle hζ v c (KPTraceCoverData.hc Y) (KPTraceCoverData.ρ Y)

/-- The determinant of the local inclusion is the corresponding one-place idele. -/
theorem determinant_twistedEmbedding (x : (σ C).Extension) :
    determinant ((P C) (C.twistedEmbedding v x)) = kpPlaceIdeleInclusion (.inl v) (determinant x.right) := by
  apply Units.ext
  apply kpAdele_ext
  intro w
  have he : Units.map (kpAdeleEval w).toMonoidHom (determinant ((P C) (C.twistedEmbedding v x))) =
      determinant ((C.twistedEmbedding v x).right w) := by
    rw [← kpAdelicGLEval_kpNumberFieldAdelicProjection C.datum w, kpAdelicGLEval,
      Matrix.GeneralLinearGroup.map_det]
    rfl
  refine (congrArg Units.val he).trans ?_
  by_cases hw : w = Sum.inl v
  · subst w
    rw [twistedEmbedding_right_self, kpAdeleEval_kpPlaceIdeleInclusion_self]
  · rw [twistedEmbedding_right_of_ne _ v _ hw, map_one, kpAdeleEval_kpPlaceIdeleInclusion_of_ne hw]
    rfl

theorem twistedEmbedding_mem_idelePower (x : (σ C).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n (r+1) Fv) : C.twistedEmbedding v x ∈ C.idelePower := by
  obtain ⟨a, ha⟩ := (mem_determinantPowerSubgroup _ _ _).mp hx
  refine ⟨kpPlaceIdeleInclusion (.inl v) a, ?_⟩
  change kpPlaceIdeleInclusion (.inl v) a ^ n = determinant ((P C) (C.twistedEmbedding v x))
  erw [determinant_twistedEmbedding, ← map_pow]
  exact congrArg (kpPlaceIdeleInclusion (.inl v)) ha

/-- Inclusion of the twisted finite-place Levi in the adelic covered Levi. -/
def twistedLeviEmbedding (B : BlockShape (r+1)) : leviPreimage B (σ C) →* coveredLevi (P C) B :=
  ((C.twistedEmbedding v).comp (leviPreimage B (σ C)).subtype).codRestrict _ (by
    intro x
    change (P C) (C.twistedEmbedding v x.val) ∈ B.leviSubgroup (Adeles K)
    apply B.mem_leviSubgroup_of_apply_eq_zero
    intro i j hij
    apply kpAdele_ext
    intro w
    rw [← kpAdelicGLEval_apply_val, kpAdelicGLEval_kpNumberFieldAdelicProjection, map_zero]
    apply B.apply_eq_zero_of_mem_leviSubgroup _ hij
    by_cases hw : w = Sum.inl v
    · subst w
      rw [twistedEmbedding_right_self]
      exact x.property
    · rw [twistedEmbedding_right_of_ne _ v _ hw]
      exact one_mem _)

variable {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1)
  (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
local notation "L" => kpLeviShape l hs
local notation "κ" => (fun i : Fin k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 (X i).hc (X i).ρ)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "N" => blockCoverPowerSubgroup L n κ Hv c
local notation "U" => powerFactorPreimage L n κ Hv c
local notation "A" => coveredBlockPowerSubgroup (P C) L n
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) v

/-- Insert a local power factor into the corresponding adelic power block. -/
def localPowerBlock (i : Fin k) : (U) i →* (A) i :=
  (C.idelePowerBlockEquiv L X (Nat.succ_pos r) i).toMonoidHom.comp
    ((((X i).twistedEmbedding v).comp ((U) i).subtype).codRestrict _
      (fun x => (X i).twistedEmbedding_mem_idelePower v x.val x.property))

@[simp] theorem localPowerBlock_val (i : Fin k) (x : (U) i) :
    (C.localPowerBlock v hs X i x).val =
      C.fullBlockEquiv L X (Nat.succ_pos r) i ((X i).twistedEmbedding v x.val) :=
  (C.fullBlockEquiv_idelePower L X (Nat.succ_pos r) i ⟨_,
    (X i).twistedEmbedding_mem_idelePower v x.val x.property⟩).symm

/-- Insert a tuple of local power factors into the adelic power blocks. -/
def localPowerTuple : (∀ i, (U) i) →* ∀ i, (A) i :=
  MonoidHom.pi fun i => (C.localPowerBlock v hs X i).comp (Pi.evalMonoidHom _ i)

theorem localPowerTuple_mulSingle (i : Fin k) (x : (U) i) :
    C.localPowerTuple v hs X (Pi.mulSingle i x) = Pi.mulSingle i (C.localPowerBlock v hs X i x) := by
  funext j
  change C.localPowerBlock v hs X j ((Pi.mulSingle i x : ∀ a, (U) a) j) = _
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

/-- Local power product followed by adelic inclusion equals adelic power
product after including each local block. -/
theorem twistedLeviEmbedding_powerBlockHom
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) (σ C) (MonoidHom.id _)
      ((L).leviEmbedding Fv)) (hk : 0 < k) (x : N) :
    C.twistedLeviEmbedding v L (powerBlockHom L hA κ Hv c (σ C) m hk x) =
      C.powerBlockProduct L (C.localPowerTuple v hs X (blockCoverPowerCoordinates L n κ Hv c x)) := by
  let q := blockCoverPowerCoordinates L n κ Hv c
  let p := powerBlockHom L hA κ Hv c (σ C) m hk
  have he : (C.twistedLeviEmbedding v L).comp (p.comp q.symm.toMonoidHom) =
      (C.powerBlockProduct L).comp (C.localPowerTuple v hs X) := by
    apply MonoidHom.pi_ext
    intro i y
    have hy : p (q.symm (Pi.mulSingle i y)) = coveredLeviBlockInclusion L (σ C) κ Hv c m i y.val :=
      coveredLeviPowerEquiv_projection_mulSingle L (σ C) κ Hv c m n hA hk i y
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hy,
      MonoidHom.comp_apply, localPowerTuple_mulSingle, powerBlockProduct_mulSingle, localPowerBlock_val]
    exact Subtype.ext (C.fullBlockEquiv_twistedEmbedding v hs X m i y.val y.property).symm
  exact DFunLike.congr_fun he (q x)

end Langlands.KazhdanPatterson.KPTraceCoverData
