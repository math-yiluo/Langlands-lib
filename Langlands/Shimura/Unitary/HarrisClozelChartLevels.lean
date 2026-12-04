import Langlands.Shimura.Unitary.AdelicLocalLevel
import Langlands.Shimura.Unitary.HarrisSplitPrimeLevels
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.KottwitzGoodPrimesProof
import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-! # Cofinite independence of the levels in unitary charts -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

open NumberField Filter Topology
open scoped NumberField TensorProduct CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The images of a compact open level are eventually contained in the images of any
open level. Cover the compact level by finitely many translates of the open level. -/
theorem eventually_finiteLocalMap_subgroup_le
    (J : CompactOpenLevel σ.FiniteAdelicPoints) (K : OpenSubgroup σ.FiniteAdelicPoints) :
    ∀ᶠ p : Langlands.Global.FinitePlace ℚ in cofinite,
      J.subgroup.map (σ.finiteLocalMap p).toMonoidHom ≤
        K.toSubgroup.map (σ.finiteLocalMap p).toMonoidHom := by
  classical
  let U (a : σ.FiniteAdelicPoints) : Set σ.FiniteAdelicPoints :=
    (fun g => a⁻¹ * g) ⁻¹' (K : Set σ.FiniteAdelicPoints)
  have hU (a : σ.FiniteAdelicPoints) : IsOpen (U a) :=
    K.isOpen.preimage (continuous_const.mul continuous_id)
  have hcover : (J.subgroup : Set σ.FiniteAdelicPoints) ⊆ ⋃ a, U a := by
    intro a _
    exact Set.mem_iUnion.mpr ⟨a, by change a⁻¹ * a ∈ K; rw [inv_mul_cancel]; exact K.one_mem⟩
  obtain ⟨t, ht⟩ := J.isCompact.elim_finite_subcover U hU hcover
  have hrep : ∀ᶠ p : Langlands.Global.FinitePlace ℚ in cofinite, ∀ a ∈ t,
      σ.finiteLocalMap p a ∈ K.toSubgroup.map (σ.finiteLocalMap p).toMonoidHom :=
    (Filter.eventually_all_finset t).mpr fun a _ => σ.eventually_finiteLocalMap_mem_map K a
  filter_upwards [hrep] with p hp
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨a, ha, hag⟩ := Set.mem_iUnion₂.mp (ht hg)
  have hk : σ.finiteLocalMap p (a⁻¹ * g) ∈ K.toSubgroup.map (σ.finiteLocalMap p).toMonoidHom :=
    ⟨a⁻¹ * g, hag, rfl⟩
  have h := (K.toSubgroup.map (σ.finiteLocalMap p).toMonoidHom).mul_mem (hp a ha) hk
  rw [← _root_.map_mul, mul_inv_cancel_left] at h
  exact h

/-- Any two compact open levels of the similitude group have the same local images
outside a finite set. -/
theorem eventually_finiteLocalMap_subgroup_eq (J K : CompactOpenLevel σ.FiniteAdelicPoints) :
    ∀ᶠ p : Langlands.Global.FinitePlace ℚ in cofinite,
      J.subgroup.map (σ.finiteLocalMap p).toMonoidHom =
        K.subgroup.map (σ.finiteLocalMap p).toMonoidHom := by
  filter_upwards [σ.eventually_finiteLocalMap_subgroup_le J K.openSubgroup,
    σ.eventually_finiteLocalMap_subgroup_le K J.openSubgroup] with p h₁ h₂
  exact le_antisymm h₁ h₂

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzUnramified

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) [Module.Finite ℚ A]


section Prime

variable (p : ℕ) [Fact p.Prime]


/-- The chart's level is the local component in the adelic product at the rational prime. -/
def IsChartLevelComponent (K : CompactOpenLevel ((D.rationalInvolution)).FiniteAdelicPoints)
    (ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) : Prop :=
  ∃ Kaway : Subgroup (((D.rationalInvolution)).PrimeToPoints p),
    K.subgroup.map (((D.rationalInvolution)).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (ch.level.comap (((D.rationalInvolution)).dividingLocalMap p ((⟨(rationalPrimePlace p), natCast_mem_rationalPrimePlace p⟩ : {w : Langlands.Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ w.asIdeal}))).toMonoidHom).prod Kaway

omit [IsScalarTower E F A] in
/-- A chart compatible with the adelic product describes the image of the level under
actual local evaluation. -/
theorem chartLevel_eq_map_finiteLocalMap (K : CompactOpenLevel ((D.rationalInvolution)).FiniteAdelicPoints)
    (ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) (h : D.IsChartLevelComponent p K ch) :
    ch.level = K.subgroup.map (((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p)).toMonoidHom := by
  obtain ⟨Kaway, hK⟩ := h
  let hp := (Fact.out : p.Prime)
  let split := ((D.rationalInvolution)).finiteAdelicPointsSplit p hp.ne_zero
  let localEquiv := ((D.rationalInvolution)).dividingPrimePointsEquiv p hp ((⟨(rationalPrimePlace p), natCast_mem_rationalPrimePlace p⟩ : {w : Langlands.Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ w.asIdeal}))
  have hlocal (g : ((D.rationalInvolution)).FiniteAdelicPoints) : localEquiv (split g).1 = ((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p) g :=
    ((D.rationalInvolution)).dividingLocalMap_finiteAdelicPointsSplit p hp.ne_zero ((⟨(rationalPrimePlace p), natCast_mem_rationalPrimePlace p⟩ : {w : Langlands.Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ w.asIdeal})) g
  ext x
  constructor
  · intro hx
    let a := localEquiv.symm x
    let g := split.symm (a, 1)
    have he : split g = (a, 1) := split.apply_symm_apply _
    have hsplit : split g ∈ K.subgroup.map split.toMulEquiv.toMonoidHom := by
      rw [hK, he]
      change localEquiv a ∈ ch.level ∧ (1 : ((D.rationalInvolution)).PrimeToPoints p) ∈ Kaway
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact ⟨hx, Kaway.one_mem⟩
    obtain ⟨u, hu, hgu⟩ := hsplit
    have hgu' : u = g := split.injective hgu
    refine ⟨g, hgu' ▸ hu, ?_⟩
    show ((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p) g = x
    rw [← hlocal, he]
    exact localEquiv.apply_symm_apply x
  · rintro ⟨g, hg, rfl⟩
    have hh : split g ∈ K.subgroup.map split.toMulEquiv.toMonoidHom := ⟨g, hg, rfl⟩
    rw [hK] at hh
    show ((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p) g ∈ ch.level
    rw [← hlocal]
    exact hh.1

omit [IsScalarTower E F A] in
/-- Any two compatible charts give the same unitary level. -/
theorem unitaryLevel_eq_of_isChartLevelComponent
    {J K : CompactOpenLevel ((D.rationalInvolution)).FiniteAdelicPoints}
    {c ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    (hc : D.IsChartLevelComponent p J c) (hch : D.IsChartLevelComponent p K ch)
    (h : J.subgroup.map (((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p)).toMonoidHom =
      K.subgroup.map (((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p)).toMonoidHom) :
    unitaryLevel c = unitaryLevel ch := by
  unfold unitaryLevel
  rw [D.chartLevel_eq_map_finiteLocalMap p J c hc, D.chartLevel_eq_map_finiteLocalMap p K ch hch, h]

end Prime

/-- Fix a reference compact open level. Away from a finite set depending on the
other level, every chart compatible with it gives the unitary level of a chart
compatible with the reference level. -/
theorem cofinite_unitaryLevel_eq_reference
    (J K : CompactOpenLevel ((D.rationalInvolution)).FiniteAdelicPoints) :
    ∃ B : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ B →
      IsUnramifiedAt (rationalPrimePlace p) F ∧
      ∃ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n,
        D.IsChartLevelComponent p J c ∧
        ∀ ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n,
          D.IsChartLevelComponent p K ch → unitaryLevel c = unitaryLevel ch := by
  classical
  obtain ⟨S, hS⟩ := kottwitzGoodPrimesCofinite D J
  have hlevels := ((D.rationalInvolution)).eventually_finiteLocalMap_subgroup_eq J K
  let bad := (eventually_cofinite.mp hlevels).toFinset
  let e : Langlands.Global.FinitePlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  refine ⟨S ∪ bad.image (fun v => (e v).1), fun p _ hp => ?_⟩
  have hS' : p ∉ S := fun h => hp (Finset.mem_union_left _ h)
  have hbad : rationalPrimePlace p ∉ bad := by
    intro h
    apply hp
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨rationalPrimePlace p, h,
      congrArg Subtype.val (e.apply_symm_apply ⟨p, Fact.out⟩)⟩
  have hEq : J.subgroup.map (((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p)).toMonoidHom =
      K.subgroup.map (((D.rationalInvolution)).finiteLocalMap (rationalPrimePlace p)).toMonoidHom :=
    not_not.mp fun h => hbad ((Set.Finite.mem_toFinset _).mpr h)
  obtain ⟨v, _, Kp, Kaway, hKp, hprod⟩ := hS p Fact.out hS'
  have hv : v = ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ :=
    Subtype.ext (eq_rationalPrimePlace p v.2)
  subst v
  obtain ⟨hunram, c, rfl⟩ := hKp
  have hc : D.IsChartLevelComponent p J c := ⟨Kaway, hprod⟩
  exact ⟨hunram, c, hc, fun ch hch => D.unitaryLevel_eq_of_isChartLevelComponent p hc hch hEq⟩

end Langlands.Shimura.CentralSimpleUnitaryData
