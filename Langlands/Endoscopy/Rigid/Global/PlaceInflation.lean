import Langlands.Endoscopy.Rigid.Global.InfiniteCup
import Langlands.Endoscopy.Rigid.InflationPairing
import Langlands.Endoscopy.Rigid.Global.TorusFamily

/-! # Ordinary and rigid torus pairings over completions -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois NumberField
open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open Representation Multiplicative LocalDuality TransferFactor.Global
open scoped _root_.CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F]

section Infinity

variable (v : InfinitePlace F)

local notation "L" => v.Completion
local notation "K" => AlgebraicClosure v.Completion
local notation "Γ" => Gal(AlgebraicClosure v.Completion/v.Completion)

/-- At a real or complex completion, inflation preserves the Tate value given by the
norm-zero representative and the sign cocycle. -/
theorem infinitePairing_schemeInflation
    {W : UExtension L K} {iotaT : Rigid.TorusFamily W}
    (hiota : IsKalethaTorusFamily (realInvariant v) W iotaT)
    (X : TorusObject L) (hX : X.IsValid K) (x : TorusH1 L K X.S)
    (s : TorusDualPlus («K» := K) X) (κ : fixedDual (torusAction L K X.S))
    (hκ : ∀ lam : Ylat L K X.S,
      κ.val (ofAdd lam) = s (ofAdd (YbarPlus.mk X.q (latticeMap X.q lam))))
    {d : ℂˣ} (hv : HasInfiniteTorusValue L X.S κ x d) :
    torusPairing iotaT X hX (schemeInflation W X.z x) s = d := by
  obtain ⟨ft, lam, hnorm, hκval, zc, hzc, hzx, hz⟩ := hv
  let i := InfiniteCup.level v
  let c := InfiniteCup.sign v
  have hc := InfiniteCup.fundamental v
  have hN : ∀ σ : Γ, σ ∈ (i.subgroup : Subgroup Γ) →
      ∀ m : Ylat L K X.S, torusAction L K X.S σ m = m := by
    intro σ hσ m
    rw [show σ = 1 from Subgroup.mem_bot.mp hσ, map_one]
    rfl
  have hzv : zc.val = tateNakayamaCochain i c lam :=
    funext fun σ => (hz σ).trans (InfiniteCup.cup_apply v X.S lam σ).symm
  have htor : Coinvariants.mk (torusAction L K X.S) lam ∈
      Submodule.torsion ℤ (Coinvariants (torusAction L K X.S)) := by
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨⟨(Fintype.card Γ : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    change (Fintype.card Γ : ℤ) • Coinvariants.mk (torusAction L K X.S) lam = 0
    have h := congrArg (Coinvariants.mk (torusAction L K X.S)) hnorm
    simpa only [map_sum, Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ,
      map_zero, natCast_zsmul] using h
  -- Compare [1 → S] with [Z → S] using the identity on S.
  let X₀ := trivialTorusObject X.S
  have hX₀ : X₀.IsValid K := torusTorsionObject_valid hX.isTorus one_pos
  have hlam₀ : latticeMap («K» := K) X₀.q lam = lam := latticeMap_trivialTorusObject X.S lam
  let y₀ : YbarPlusTor («K» := K) X₀.q :=
    ⟨YbarPlus.mk X₀.q (latticeMap X₀.q lam), ybarPlus_mk_latticeMap_mem_torsion (q := X₀.q) htor⟩
  let y' : YbarPlusTor («K» := K) X.q :=
    ⟨YbarPlus.mk X.q (latticeMap X.q (latticeMap X₀.q lam)),
      ybarPlus_mk_latticeMap_mem_torsion (q := X.q) (by rw [hlam₀]; exact htor)⟩
  obtain ⟨x₀, ⟨zc₀, hzc₀, hzx₀⟩, hiota₀⟩ := hiota.tateNakayama X₀ hX₀
    (trivialTorusObject_pointSubgroup X.S) y₀ lam rfl i c hc hN
  have hq : X₀.q ≫ X.q = 𝟙 X.S ≫ X.q := by
    change (((1 : ℕ) : ℤ) • 𝟙 X.S) ≫ X.q = _
    rw [Nat.cast_one, one_zsmul]
  have hnat := hiota.natural X₀ X hX₀ hX (𝟙 X.S) X.q (trivialTorusObjectHom X.S X.Z)
    (trivialTorusObjectHom_comp X.S X.z) hq y₀ y' (latticeMap X₀.q lam) rfl rfl
  have hx₀ : x₀ = x := by
    rw [← hzx]
    apply Subtype.ext
    change x₀.val = Quotient.mk _ zc
    rw [← hzx₀]
    exact congrArg _ (Subtype.ext (hzc₀.trans hzv.symm))
  have hxval : Quotient.mk (cohomologySetoid _ _) zc = x.val := by
    rw [← hzx]
    rfl
  have hkey : iotaT X hX y' = schemeInflation W X.z x := by
    rw [hnat, hiota₀, hx₀, schemeInflation, schemeInflation, inflation_eq_mk (W := W) x zc hzc hxval,
      inflation_eq_mk (W := W) x zc hzc hxval]
    refine congrArg (Rigid.RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => ?_)))
    change zc.val (W.proj w) ≫ (CommGroupScheme.groupHom (𝟙 X.S)).hom.hom = zc.val (W.proj w)
    exact Category.comp_id _
  rw [torusPairing, ← hkey, Equiv.symm_apply_apply]
  change s (ofAdd (YbarPlus.mk X.q (latticeMap X.q (latticeMap X₀.q lam)))) = d
  rw [← hκ, hlam₀, hκval]

end Infinity

local instance finiteVal (v : Langlands.Global.FinitePlace F) :
    ValuativeRel (Langlands.Global.FiniteCompletion F v) :=
  Langlands.Global.FiniteCompletion.valuativeRel v
local instance finiteLocal (v : Langlands.Global.FinitePlace F) :
    IsNonarchimedeanLocalField (Langlands.Global.FiniteCompletion F v) :=
  Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField v
local instance finiteChar (v : Langlands.Global.FinitePlace F) :
    CharZero (Langlands.Global.FiniteCompletion F v) :=
  charZero_of_injective_algebraMap (algebraMap F (Langlands.Global.FiniteCompletion F v)).injective

/-- The ordinary pairing used in the classical transfer factor, for a torus defined
only over the completion. -/
def HasOrdinaryValue : (v : Place F) → (S : CommGroupScheme (Spec (CommRingCat.of (Completion v)))) →
    fixedDual (torusAction (Completion v) (AlgebraicClosure (Completion v)) S) →
    TorusH1 (Completion v) (AlgebraicClosure (Completion v)) S → ℂˣ → Prop
  | .inl w => HasInfiniteTorusValue w.Completion
  | .inr w => HasTorusValue (Langlands.Global.FiniteCompletion F w)
      (AlgebraicClosure (Langlands.Global.FiniteCompletion F w))

variable {W : LocalExtensions F} (hW : W.IsCanonical) (v : Place F)

local notation "L" => Completion v
local notation "K" => AlgebraicClosure (Completion v)

section ClassicalTorus

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "Sᵥ" => _root_.CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F L)) T

/-- Identify the two conventions for the completed field in ordinary cohomology. -/
def placeClass : PlaceH1 T v ≃ TorusH1 L K Sᵥ := by
  cases v <;> exact Equiv.refl _

/-- Identify the two conventions for the completed field in the dual. -/
def placeCharacter : PlaceDual T v ≃ fixedDual (torusAction L K Sᵥ) := by
  cases v <;> exact Equiv.refl _

theorem hasOrdinaryValue_iff (κ : PlaceDual T v) (x : PlaceH1 T v) (d : ℂˣ) :
    HasOrdinaryValue v Sᵥ (placeCharacter v T κ) (placeClass v T x) d ↔
      HasPlaceValue T v κ x d := by
  cases v <;> rfl

end ClassicalTorus

/-- The ordinary pairing agrees with the rigid pairing on inflated classes at every place. -/
theorem placePairing_schemeInflation
    (X : TorusObject L) (hX : X.IsValid K) (x : TorusH1 L K X.S)
    (s : TorusDualPlus («K» := K) X) (κ : fixedDual (torusAction L K X.S))
    (hκ : ∀ lam : Ylat L K X.S,
      κ.val (ofAdd lam) = s (ofAdd (YbarPlus.mk X.q (latticeMap X.q lam))))
    {d : ℂˣ} (hv : HasOrdinaryValue v X.S κ x d) :
    torusPairing (localTorusFamily hW v) X hX (schemeInflation (W v) X.z x) s = d := by
  cases v with
  | inl w => exact infinitePairing_schemeInflation w (localTorusFamily_spec hW (.inl w)) X hX x s κ hκ hv
  | inr w =>
    exact torusPairing_schemeInflation (F := Langlands.Global.FiniteCompletion F w)
      («K» := AlgebraicClosure (Langlands.Global.FiniteCompletion F w))
      (inv := finiteInvariant w)
      (fun _ => rfl) (localTorusFamily_spec hW (.inr w)) X hX x s κ hκ hv

end Langlands.Endoscopy.Rigid.Global
