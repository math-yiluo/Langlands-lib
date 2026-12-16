import Langlands.Covering.KazhdanPatterson.KPLeviCompactCorrection
import Langlands.Covering.KazhdanPatterson.KPFiniteIntegralTransport
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock

/-! # Preservation of split integral levels by the Levi power map -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open _root_.Matrix.SpecialLinearGroup (toGL)
open NormalizedTwoCocycle.Extension (projection)
open ProductDetection (powerBlockHom)
open ValuativeRel
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r s n : ℕ} (B : BlockShape r)

theorem leviEmbedding_mem_integral_iff (R : Subring F) (g : B.Levi F) :
    B.leviEmbedding F g ∈ integralSubgroup (Fin r) R ↔
      ∀ i, g i ∈ integralSubgroup (Fin (B.size i)) R := by
  have he (x : B.Levi F) : (∀ i j, B.leviEmbedding F x i j ∈ R) ↔ ∀ i j k, x i j k ∈ R := by
    constructor
    · intro h i j k
      rw [← B.leviEmbedding_apply_same]
      exact h _ _
    · intro h a b
      obtain ⟨⟨i,j⟩,rfl⟩ := B.indexEquiv.surjective a
      obtain ⟨⟨l,k⟩,rfl⟩ := B.indexEquiv.surjective b
      change B.leviEmbedding F x (B.index i j) (B.index l k) ∈ R
      by_cases e : i = l
      · subst l
        rw [B.leviEmbedding_apply_same]
        exact h _ _ _
      · rw [B.leviEmbedding_apply_ne _ _ _ _ e]
        exact R.zero_mem
  simp only [GeneralLinearGroup.mem_integralSubgroup,← map_inv,he,Pi.inv_apply,forall_and]

theorem ambientBlock_mem_integral (R : Subring F) (i : Fin B.length)
    {g : GeneralLinear (B.size i) F} (hg : g ∈ integralSubgroup (Fin (B.size i)) R) :
    ambientBlock B i g ∈ integralSubgroup (Fin r) R := by
  rw [ambientBlock,MonoidHom.comp_apply,leviEmbedding_mem_integral_iff]
  intro j
  change (Pi.mulSingle i g : B.Levi F) j ∈ _
  by_cases h : j = i
  · subst j; rw [Pi.mulSingle_eq_same]; exact hg
  · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _

variable [ValuativeRel F]
local notation "O" => FML.ringOfIntegers F
local notation "K" s:arg => integralSubgroup (Fin s) (FML.ringOfIntegers F)

/-- Tame lifts over the same linear homomorphism agree at all integral
matrices of power determinant. -/
theorem eq_of_integral_power_splittings {W G : Type} [Group W] [Group G]
    (hs : 0 < s) (q : W →* G) (p : GeneralLinear s F →* G)
    (hn : IsUnit (n : O)) (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ n = 1)
    {f g : K s →* W} (hf : ∀ x, q (f x) = p x.val) (hg : ∀ x, q (g x) = p x.val)
    (x : K s) (hx : x.val ∈ determinantPowerSubgroup n s F) : f x = g x := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let incl : integralSpecialLinear (s+1) O →* K (s+1) :=
    (toGL.comp (integralSpecialLinear (s+1) O).subtype).codRestrict _ fun a => a.property
  have hsl : f.comp incl = g.comp incl :=
    eq_of_integralSpecialLinear_splittings O q (p.comp toGL) n hn hc hk
      (fun a => hf (incl a)) (fun a => hg (incl a))
  rw [mem_determinantPowerSubgroup] at hx
  obtain ⟨b,hb⟩ := hx
  have hn' : n ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hn
    exact hn.ne_zero rfl
  have hu : b ∈ FML.unitGroup F := by
    apply mem_unitGroup_of_pow_mem hn'
    rw [hb]
    exact (mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup _ x.property)
  let t : Fin (s+1) → Fˣ := Pi.mulSingle 0 b
  have ht : diagonalUnits t ∈ K (s+1) := by
    rw [diagonalUnits_mem_integralSubgroup_iff]
    intro j
    by_cases h : j = 0
    · subst j; simpa [t] using hu
    · simp [t,Pi.mulSingle_eq_of_ne h]
  let z : K (s+1) := ⟨_,ht⟩
  have hz : determinant z.val = b := by
    change determinant (diagonalUnits (Pi.mulSingle 0 b : Fin (s+1) → Fˣ)) = _
    rw [determinant_diagonalUnits,diagonalDeterminant_apply,Fintype.prod_pi_mulSingle']
  have he : f (z ^ n) = g (z ^ n) := by
    rw [map_pow,map_pow]
    exact pow_eq_of_map_eq_of_central_kernel n q hc hk ((hf z).trans (hg z).symm)
  let y := x * (z ^ n)⁻¹
  have hy : determinant y.val = 1 := by
    simp only [y,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_pow,map_mul,map_inv,map_pow,hz,hb,mul_inv_cancel]
  let a : _root_.Matrix.SpecialLinearGroup (Fin (s+1)) F := ⟨y.val.val,congrArg Units.val hy⟩
  have ha : toGL a = y.val := Units.ext rfl
  let a' : integralSpecialLinear (s+1) O := ⟨a,show toGL a ∈ K (s+1) from ha.symm ▸ y.property⟩
  have hfg : f y = g y := by
    rw [← show incl a' = y from Subtype.ext ha]
    exact DFunLike.congr_fun hsl a'
  calc f x = f (y * z ^ n) := by rw [show y * z ^ n = x from inv_mul_cancel_right _ _]
       _ = g (y * z ^ n) := by rw [map_mul f y,map_mul g y,hfg,he]
       _ = g x := by rw [show y * z ^ n = x from inv_mul_cancel_right _ _]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {D : LocalSplitData (projection σ)}

/-- The lift along a linear homomorphism preserving integral matrices. -/
def kpIntegralLiftAlong (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (p : GeneralLinear s F →* GeneralLinear r F) (hp : ∀ x ∈ K s, p x ∈ K r) :
    K s →* σ.Extension :=
  D.lift.comp ((p.comp (K s).subtype).codRestrict D.base.toSubgroup fun x => by
    rw [hD.1]; exact hp _ x.property)

theorem kpIntegralLiftAlong_projection (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (p : GeneralLinear s F →* GeneralLinear r F) (hp : ∀ x ∈ K s, p x ∈ K r) (x : K s) :
    projection σ (kpIntegralLiftAlong hD p hp x) = p x.val := by
  unfold kpIntegralLiftAlong
  rw [MonoidHom.comp_apply,D.projects]
  rfl

theorem kpIntegralLiftAlong_mem (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (p : GeneralLinear s F →* GeneralLinear r F) (hp : ∀ x ∈ K s, p x ∈ K r) (x : K s) :
    kpIntegralLiftAlong hD p hp x ∈ D.lift.range := ⟨_,rfl⟩

/-- On matrices of power determinant, a homomorphism of covers lying above
an integral linear homomorphism preserves the given split levels. -/
theorem kp_mem_lift_range_of_power (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hn1 : IsUnit (n : O)) (hs : 0 < s)
    {τ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {d : LocalSplitData (projection τ)} (hd : IsKPNormalizedIntegralSplitData τ d hn)
    (p : GeneralLinear s F →* GeneralLinear r F) (hp : ∀ x ∈ K s, p x ∈ K r)
    (f : τ.Extension →* σ.Extension) (hf : ∀ x, projection σ (f x) = p (projection τ x))
    {x : τ.Extension} (hx : x ∈ d.lift.range)
    (hpow : projection τ x ∈ determinantPowerSubgroup n s F) : f x ∈ D.lift.range := by
  obtain ⟨k,rfl⟩ := hx
  have hk : k.val ∈ K s := by rw [← hd.1]; exact k.property
  let g := kpIntegralLiftAlong hd (MonoidHom.id _) (fun _ h => h)
  let y : K s := ⟨k.val,hk⟩
  have hy : g y = d.lift k := by
    apply kp_projection_injOn_lift_range d (kpIntegralLiftAlong_mem _ _ _ _) ⟨k,rfl⟩
    rw [d.projects]
    exact kpIntegralLiftAlong_projection hd (MonoidHom.id _) (fun _ h => h) y
  have hg (z) : projection σ ((f.comp g) z) = p z.val := by
    rw [MonoidHom.comp_apply,hf]
    exact congrArg p (kpIntegralLiftAlong_projection hd (MonoidHom.id _) (fun _ h => h) z)
  rw [d.projects] at hpow
  have he := eq_of_integral_power_splittings hs (projection σ) p hn1 σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) hg (kpIntegralLiftAlong_projection hD p hp) y hpow
  rw [MonoidHom.comp_apply,hy] at he
  rw [he]
  exact kpIntegralLiftAlong_mem _ _ _ _

variable {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))}
  (hB : 0 < B.length)
local notation "C" => twistedBlockCocycle B κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB

/-- At a tame place the common power map preserves the lifted integral levels,
independently of the cochain in the Levi comparison. -/
theorem powerBlockHom_isKPBlockLevelMap (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn) : IsKPBlockLevelMap d D φ := by
  have hnO : IsUnit (n : O) := by
    let a := Units.mk0 (n : F) hn
    have ha : a ∈ FML.unitGroup F := by
      rw [← Plancherel.fieldNormUnits_ker F,MonoidHom.mem_ker]
      exact Units.ext (NNReal.eq ((Plancherel.fieldNormUnits_val F a).trans hn1))
    exact (Valuation.integer.integers (valuation F)).isUnit_of_one'
      ((Valuation.mem_unitGroup_iff F (valuation F) a).mp ha)
  intro x hx
  let e := blockCoverPowerCoordinates B n κ H c
  let P := (leviPreimage B σ).subtype.comp ((φ).comp e.symm.toMonoidHom)
  change e x ∈ D.lift.range.comap P
  refine Subgroup.pi_mem_of_mulSingle_mem _ fun i => ?_
  let z := e x i
  change (coveredLeviPowerEquiv B n σ
    ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection (Pi.mulSingle i z))).val.val ∈ D.lift.range
  rw [coveredLeviPowerEquiv_projection_mulSingle]
  exact kp_mem_lift_range_of_power hD hnO (B.positive i) (hd i) (ambientBlock B i)
    (fun _ hg => ambientBlock_mem_integral B O i hg)
    ((leviPreimage B σ).subtype.comp (coveredLeviBlockInclusion B σ κ H c m i))
    (fun _ => rfl) (hx i) z.property

end Langlands.KazhdanPatterson
