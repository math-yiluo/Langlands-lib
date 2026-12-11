import Langlands.Analysis.Local.QuotientFiberMass
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Global.SimilitudeRealTwistTraceBoxes

/-! # Kernel fibers of real slice trace boxes -/

noncomputable section

open Function Langlands.LinearLieGroup Langlands.QuotientIntegration Metric Set
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

private theorem rightCosetFiber_mul_section {G T : Type*} [Group G] [Group T]
    (p : G →* T) {U : Set p.ker} {Z : Set G} (hZ : InjOn p Z)
    {g : G} (hg : g ∈ (Subtype.val '' U) * Z) :
    ∃ j : p.ker, rightCosetFiber p.ker ((Subtype.val '' U) * Z) g =
      (fun h : p.ker => h * j) ⁻¹' U := by
  obtain ⟨_, ⟨j, _, rfl⟩, z, hz, rfl⟩ := Set.mem_mul.mp hg
  refine ⟨j, Set.ext fun k => ?_⟩
  change k.val * (j.val * z) ∈ (Subtype.val '' U) * Z ↔ k * j ∈ U
  constructor
  · intro hm
    obtain ⟨_, ⟨l, hl, rfl⟩, y, hy, heq⟩ := Set.mem_mul.mp hm
    have hk (x : p.ker) : p x.val = 1 := x.property
    have hfy : p y = p z := by
      simpa only [_root_.map_mul, hk, one_mul] using congrArg p heq
    obtain rfl := hZ hy hz hfy
    have hkj : k * j = l :=
      Subtype.ext (mul_right_cancel ((mul_assoc _ _ _).trans heq.symm))
    exact hkj.symm ▸ hl
  · intro hm
    exact Set.mem_mul.mpr ⟨(k * j).val, ⟨k * j, hm, rfl⟩, z, hz, mul_assoc _ _ _⟩

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

local notation "A" => ℝ ⊗[ℚ] B
local notation "Z" ρ:max => AlgebraInvolution.realCentralSkew ρ
local notation "S" ρ:max => Submodule.baseChange ℝ (AlgebraInvolution.rationalSpecialUnitaryLie ρ)
local notation "T" => AlgebraInvolution.rationalNormMultiplierTarget σ hσ ℝ
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

private def realSliceKernelUnitsEquiv (ρ : AlgebraInvolution ℚ B) (p : ρ.realSlice →* T)
    (hp : ∀ g : ρ.realSlice, ρ.realSliceUnit g ∈ σ.realSpecialUnitaryUnits ρ ↔ g ∈ p.ker) :
    p.ker ≃ₜ* σ.realSpecialUnitaryUnits ρ := by
  let U := σ.realSpecialUnitaryUnits ρ
  have hU : U ≤ ρ.realSliceUnits := fun u hu =>
    (ρ.mem_realSliceUnits_iff u).mpr (.inl ((σ.mem_realSpecialUnitaryUnits_iff ρ u).mp hu).1)
  exact (subgroupContinuousMulEquiv ρ.realSliceUnitsEquiv p.ker
    (U.subgroupOf ρ.realSliceUnits) hp).trans (Subgroup.subgroupOfContinuousMulEquivOfLe hU)

/-- The kernel in the real slice identifies with the norm-one unitary subgroup
by taking the underlying unit. -/
def rationalNormMultiplierRealKernelEquiv :
    (pI).ker ≃ₜ* σ.realSpecialUnitaryUnits σ :=
  σ.realSliceKernelUnitsEquiv hσ σ pI fun g =>
    σ.mem_realSpecialUnitaryUnits_underlyingUnit_iff hσ g.val

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))

/-- For a hermitian twist, the real kernel identifies with the special
unitary subgroup formed using the original fixed field. -/
def rationalTwistNormMultiplierRealKernelEquiv :
    (qI).ker ≃ₜ* σ.realSpecialUnitaryUnits τ :=
  σ.realSliceKernelUnitsEquiv hσ τ qI fun g =>
    σ.mem_realSpecialUnitaryUnits_twist_underlyingUnit_iff hσ a ha g.val

set_option maxHeartbeats 850000 in
private theorem rightCosetFiber_realSliceExponentialBox_aux
    (ρ : AlgebraInvolution ℚ B) (p : ρ.realSlice →* T)
    (E : p.ker ≃ₜ* σ.realSpecialUnitaryUnits ρ)
    (hE : ∀ k : p.ker, (E k).val = ρ.realSliceUnit k.val)
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z ρ)) (bS : Module.Basis (Fin e) ℝ (S ρ))
    {ε : ℝ} (hε : 0 < ε) (hZ : InjOn p (ρ.realCentralTraceBox bZ ε))
    {g : ρ.realSlice}
    (hg : g ∈ ρ.realSliceExponentialBox
      (((bZ.prod bS).map ρ.realSkewSumEquiv).reindex finSumFinEquiv) ε) :
    ∃ j : p.ker, rightCosetFiber p.ker (ρ.realSliceExponentialBox
      (((bZ.prod bS).map ρ.realSkewSumEquiv).reindex finSumFinEquiv) ε) g =
      (fun k : p.ker => E (k * j)) ⁻¹'
        (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exponentialBox bS ε := by
  let C := ρ.realCentralTraceBox bZ ε
  let H := σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ
  let U := E ⁻¹' H.exponentialBox bS ε
  let W : Set (S ρ) := {x | ∀ i, |bS.repr x i| < ε}
  have hW (x : S ρ) : x ∈ W ↔ bS.equivFun x ∈ ball 0 ε := by
    simp only [W, mem_ofPred_eq, mem_ball, dist_zero_right, pi_norm_lt_iff hε,
      Module.Basis.equivFun_apply, Real.norm_eq_abs]
  have hunit (k : p.ker) (x : S ρ) (hx : E k = H.expG x) :
      k.val = ρ.realSpecialUnitarySliceExp x := by
    apply ρ.realSliceUnitsEquiv.injective
    exact Subtype.ext ((hE k).symm.trans (congrArg Subtype.val hx))
  have hU : Subtype.val '' U = ρ.realSpecialUnitarySliceExp '' W := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨v, hv, he⟩ := hk
      exact ⟨bS.equivFun.symm v, (hW _).mpr (by simpa only [LinearEquiv.apply_symm_apply]
        using hv), (hunit k _ he.symm).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := E.surjective (H.expG x)
      refine ⟨k, ⟨bS.equivFun x, (hW x).mp hx, ?_⟩, hunit k x hk⟩
      exact (congrArg H.expG (bS.equivFun.symm_apply_apply x)).trans hk.symm
  have hcomm (z : Z ρ) (x : S ρ) :
      ρ.realCentralExp z * ρ.realSpecialUnitarySliceExp x =
        ρ.realSpecialUnitarySliceExp x * ρ.realCentralExp z := by
    let z' := Submodule.inclusion (le_sup_left.trans ρ.realCentralSkew_sup_specialUnitaryLie.le) z
    let x' := Submodule.inclusion (le_sup_right.trans ρ.realCentralSkew_sup_specialUnitaryLie.le) x
    have hc : Commute (z' : A) (x' : A) := ρ.commute_of_mem_realCentralSkew z.property x
    exact (ρ.realSliceExp_add_of_commute z' x' hc).symm.trans
      ((congrArg ρ.realSliceExp (add_comm z' x')).trans
        (ρ.realSliceExp_add_of_commute x' z' hc.symm))
  have hprod : C * (ρ.realSpecialUnitarySliceExp '' W) =
      (ρ.realSpecialUnitarySliceExp '' W) * C := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_mul.mp hy
      exact Set.mem_mul.mpr ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, (hcomm z x).symm⟩
    · intro hy
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := Set.mem_mul.mp hy
      exact Set.mem_mul.mpr ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, hcomm z x⟩
  rw [ρ.realSliceExponentialBox_prod bZ bS hε] at hg ⊢
  change g ∈ C * (ρ.realSpecialUnitarySliceExp '' W) at hg
  change ∃ j : p.ker, rightCosetFiber p.ker (C * (ρ.realSpecialUnitarySliceExp '' W)) g = _
  rw [hprod, ← hU] at hg ⊢
  exact rightCosetFiber_mul_section p hZ hg

set_option maxHeartbeats 850000 in
/-- Each fiber of a split real slice box is a right translate of its special
unitary exponential box in kernel coordinates. -/
theorem rightCosetFiber_realSliceExponentialBox
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z σ)) (bS : Module.Basis (Fin e) ℝ (S σ))
    {ε : ℝ} (hε : 0 < ε) (hZ : InjOn pI (σ.realCentralTraceBox bZ ε))
    {g : σ.realSlice}
    (hg : g ∈ σ.realSliceExponentialBox
      (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε) :
    ∃ j : (pI).ker, rightCosetFiber (pI).ker (σ.realSliceExponentialBox
      (((bZ.prod bS).map σ.realSkewSumEquiv).reindex finSumFinEquiv) ε) g =
      (fun k : (pI).ker => σ.rationalNormMultiplierRealKernelEquiv hσ (k * j)) ⁻¹'
        (σ.isExpLieAlgebra_realSpecialUnitaryUnits σ).exponentialBox bS ε :=
  σ.rightCosetFiber_realSliceExponentialBox_aux hσ σ pI
    (σ.rationalNormMultiplierRealKernelEquiv hσ) (fun _ => rfl) bZ bS hε hZ hg

set_option maxHeartbeats 850000 in
/-- The same real fiber description using the twisted special unitary
exponential box. -/
theorem rightCosetFiber_realSliceExponentialBox_twist
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ (Z (τ))) (bS : Module.Basis (Fin e) ℝ (S (τ)))
    {ε : ℝ} (hε : 0 < ε) (hZ : InjOn qI ((τ).realCentralTraceBox bZ ε))
    {g : (τ).realSlice}
    (hg : g ∈ (τ).realSliceExponentialBox
      (((bZ.prod bS).map (τ).realSkewSumEquiv).reindex finSumFinEquiv) ε) :
    ∃ j : (qI).ker, rightCosetFiber (qI).ker ((τ).realSliceExponentialBox
      (((bZ.prod bS).map (τ).realSkewSumEquiv).reindex finSumFinEquiv) ε) g =
      (fun k : (qI).ker => σ.rationalTwistNormMultiplierRealKernelEquiv hσ a ha (k * j)) ⁻¹'
        (σ.isExpLieAlgebra_realSpecialUnitaryUnits τ).exponentialBox bS ε :=
  σ.rightCosetFiber_realSliceExponentialBox_aux hσ τ qI
    (σ.rationalTwistNormMultiplierRealKernelEquiv hσ a ha) (fun _ => rfl) bZ bS hε hZ hg

end Langlands.Shimura.AlgebraInvolution
