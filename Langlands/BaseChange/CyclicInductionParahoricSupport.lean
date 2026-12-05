import Langlands.BaseChange.CyclicInductionCuspidalSupport
import Langlands.BaseChange.SubfieldParahoricFactorization

/-! # The lemma of Waldspurger VI 3

Let `F` be a finite extension of `ℚ_p` with uniformizer `π`, `E/F` a finite extension with
ramification index `e` prime to `p` and residue degree `f`, acting `F`-linearly on `F^n` so that
`E^×` normalizes the composition chain of the shape `(f, …, f)`. Let `δ ∈ E^×` be `E/F`-cuspidal,
`γ'` an element of the positive Iwahori subgroup `I^1` of `GL_n(F)` commuting with `δ`, and
`γ = δ γ'`. If `g^{-1} γ g ∈ ζ^{ν n / e} I_{α^e}` for a block shape `α` of `n / e`, where `ν` is
the valuation of `δ`, then `f` divides every block size of `α` and `g = g' u` with `g'`
`E`-linear and `u ∈ I_{α^e}`. -/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel IsLocalRing Langlands.BushnellKutzko Langlands.Unramified Langlands.GeneralLinear
open Langlands.BushnellKutzko.SplitTypeJacquet

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

namespace CyclicInductionParahoricSupport

section Shifts

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type v} [AddCommGroup V] [Module F V]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating a unit that shifts a lattice chain by `d` gives a unit that shifts the image
chain by `d`. -/
theorem shifts_mapUnit_conj (L : LatticeChain 𝒪[F] F V) (P x : (Module.End F V)ˣ) {d : ℤ}
    (hx : CriticalDerived.Shifts L d x) :
    CriticalDerived.Shifts (L.mapUnit P) d (P * x * P⁻¹) := by
  have key : ∀ (y : (Module.End F V)ˣ) (k : ℤ), (y : Module.End F V) ∈ L.endFiltration k →
      ((P * y * P⁻¹ : (Module.End F V)ˣ) : Module.End F V) ∈ (L.mapUnit P).endFiltration k := by
    intro y k hy i v hv
    rw [LatticeChain.mem_mapUnit_lattice] at hv ⊢
    have h := hy i _ hv
    have hval : ((P⁻¹ : (Module.End F V)ˣ) : Module.End F V)
        (((P * y * P⁻¹ : (Module.End F V)ˣ) : Module.End F V) v) =
        (y : Module.End F V) (((P⁻¹ : (Module.End F V)ˣ) : Module.End F V) v) := by
      rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
        ← Module.End.mul_apply ((P⁻¹ : (Module.End F V)ˣ) : Module.End F V) (P : Module.End F V),
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
    rw [hval]
    exact h
  refine ⟨key x d hx.1, ?_⟩
  have h := key x⁻¹ (-d) hx.2
  rwa [show P * x⁻¹ * P⁻¹ = (P * x * P⁻¹)⁻¹ by group] at h

variable {m : ℕ} {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

/-- If `s ≤ n` and `B` is shift-periodic with translation `s` and block shift `t`, then `ζ^s`
shifts the composition chain of `B` by `t`. -/
theorem shifts_rotationUnit_pow (B : BlockShape (m + 1)) {s t : ℕ} (hs : s ≤ m + 1)
    (hper : IsShiftPeriodic B s t) :
    CriticalDerived.Shifts (compositionChain hϖ B) t (rotationUnit hϖ m ^ s) := by
  refine ⟨fun i v hv => (rotationUnit_pow_mem_compositionChain_iff hϖ B hs hper i v).2 hv,
    fun i v hv => ?_⟩
  have h := rotationUnit_pow_mem_compositionChain_iff hϖ B hs hper (i + -(t : ℤ))
    ((((rotationUnit hϖ m ^ s)⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) :
      Module.End F (Fin (m + 1) → F)) v)
  rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Module.End.one_apply, neg_add_cancel_right] at h
  exact h.1 hv

/-- An element of the parahoric subgroup `J0 F (blkOf B)` stabilizes every lattice of the
composition chain of `B`. -/
theorem shifts_toLin_of_mem_J0 (B : BlockShape (m + 1)) {u : GL (Fin (m + 1)) F}
    (hu : u ∈ J0 F (blkOf B)) :
    CriticalDerived.Shifts (compositionChain hϖ B) 0 (Matrix.GeneralLinearGroup.toLin u) := by
  have h := (LatticeChain.mem_unitFiltration_zero _).1
    ((toLin_mem_unitFiltration_zero_compositionChain_iff hϖ B u).2 hu)
  exact ⟨h.1, by rw [neg_zero]; exact h.2⟩

end Shifts

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}
  (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
  [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]

local notation "K" => F.Carrier
local notation "O" => F.canonicalTopologicalData.Integers
local notation "S" => subfieldIntegers F.Carrier E
local notation "V" => (Fin (r + 1) → F.Carrier)
local notation "M" => subfieldUnits K E V

/-- Waldspurger VI 3. Let `E^×` normalize the composition chain of the shape `D = (f, …, f)`, let
`δ = b ϖ_E^ν ∈ E^×` with `gcd(ν, e) = 1` such that the residue of the unit `δ^e π^{-ν}`
generates the residue field of `E` over that of `F`, let `p ∤ e`, and let `γ'` be an integral
matrix with entries below the diagonal in `𝔭` and diagonal entries `≡ 1 mod 𝔭` commuting with
`δ`. If `g ∈ GL_n(F)` satisfies `ζ^{-ν s} g^{-1} (δ γ') g ∈ J0 F (blkOf α^e)` for a block shape `α`
of `s` with `e s = n`, then `f` divides every block size of `α` and `g = g' u` with `g'`
`E`-linear and `u ∈ J0 F (blkOf α^e)`. -/
theorem dvd_and_exists_linearEquiv_mul_mem_J0_of_conj_mem
    {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (δ : Eˣ) (ν : ℤ) (b a : Sˣ)
    (hδ : δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (ha : δ ^ (subfieldRamificationIndex K E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
      subfieldIntegerUnits E a)
    (haRes : Algebra.adjoin O {residue S (a : S)} = ⊤)
    (hCop : Int.gcd ν (subfieldRamificationIndex K E : ℤ) = 1)
    (hTame : Nat.Coprime p (subfieldRamificationIndex K E))
    (γ' : GeneralLinear (r + 1) O)
    (hLower : ∀ i j : Fin (r + 1), j < i → γ'.val i j ∈ maximalIdeal O)
    (hDiagonal : ∀ i, γ'.val i i - 1 ∈ maximalIdeal O)
    (hComm : Commute (M δ)
      (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')))
    (D : BlockShape (r + 1)) (hD : ∀ j, D.size j = subfieldResidueDegree K E)
    (hDE : ∀ x : Eˣ, M x ∈ (compositionChain hπ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex K E * s = r + 1)
    (g : GL (Fin (r + 1)) K)
    (hg : (iwahoriRotation hπ r ^ (ν * s))⁻¹ * (g⁻¹ *
        Matrix.GeneralLinearGroup.toLin.symm (M δ *
          Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) * g) ∈
      J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN))) :
    (∀ i, subfieldResidueDegree K E ∣ α.size i) ∧
      ∃ (g' : V ≃ₗ[E] V) (u : GL (Fin (r + 1)) K),
        u ∈ J0 K (blkOf (repeatShape α (subfieldRamificationIndex K E) (r + 1) hN)) ∧
        Matrix.GeneralLinearGroup.toLin g =
          LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars K) *
            Matrix.GeneralLinearGroup.toLin u := by
  set e := subfieldRamificationIndex K E with he
  set C := repeatShape α e (r + 1) hN with hC
  set γ₀ := Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')
  set ζ := iwahoriRotation hπ r
  set x := g⁻¹ * Matrix.GeneralLinearGroup.toLin.symm (M δ * γ₀) * g with hx
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have hs : s ≤ r + 1 := by
    rw [← hN]
    exact Nat.le_mul_of_pos_left s he0
  -- `ζ^{ν s}` shifts the chain of `α^e` by `ν t`, and `x = ζ^{ν s} u` with `u ∈ J0`
  have hz : CriticalDerived.Shifts (compositionChain hπ C) (α.length : ℤ)
      (rotationUnit hπ r ^ s) :=
    shifts_rotationUnit_pow hπ C hs (isShiftPeriodic_repeatShape α e hN)
  have hzν : CriticalDerived.Shifts (compositionChain hπ C) (ν * α.length)
      (Matrix.GeneralLinearGroup.toLin (ζ ^ (ν * s))) := by
    have h := hz.zpow ν
    rwa [← zpow_natCast, ← zpow_mul, mul_comm (s : ℤ) ν, ← toLin_iwahoriRotation hπ r,
      ← map_zpow] at h
  have hu := shifts_toLin_of_mem_J0 hπ C hg
  have hxs : CriticalDerived.Shifts (compositionChain hπ C) (ν * α.length)
      (Matrix.GeneralLinearGroup.toLin x) := by
    have h := hzν.mul hu
    rwa [add_zero, ← map_mul, mul_inv_cancel_left] at h
  -- conjugating back, `δ γ'` shifts the image chain `g L^{α^e}` by `ν t`
  set L := (compositionChain hπ C).mapUnit (Matrix.GeneralLinearGroup.toLin g)
  have hL : CriticalDerived.Shifts L (ν * α.length) (M δ * γ₀) := by
    have h := shifts_mapUnit_conj (compositionChain hπ C) (Matrix.GeneralLinearGroup.toLin g)
      (Matrix.GeneralLinearGroup.toLin x) hxs
    have hconj : g * x * g⁻¹ = Matrix.GeneralLinearGroup.toLin.symm (M δ * γ₀) := by
      rw [hx]
      group
    rwa [← map_mul, ← map_inv, ← map_mul, hconj, MulEquiv.apply_symm_apply] at h
  have hper : (L.period : ℤ) = e * α.length := by
    rw [LatticeChain.period_mapUnit, period_compositionChain, hC, repeatShape_length]
    push_cast
    ring
  obtain ⟨c, hc⟩ := baseUniformizer_factorization K E hπ hϖ
  have hnorm := subfield_normalizes_of_cuspidal_mul_positiveIwahori F E L hπ hϖ δ e ν
    (ν * α.length) b c a hδ hc ha haRes hCop hTame γ' hLower hDiagonal hComm hL
    (by rw [hper]; ring)
  exact SubfieldParahoricFactorization.dvd_and_exists_linearEquiv_mul_mem_J0 hπ D hD hDE α hN g
    hnorm

end CyclicInductionParahoricSupport

open CyclicInductionParahoricSupport

/-- The lemma of Waldspurger VI 3, for a finite extension `F` of `ℚ_p` with uniformizer `π` and
a finite extension `E/F` with ramification index `e` prime to `p` and residue degree `f`, acting
`F`-linearly on `F^n` (`n = r + 1`) so that `E^×` normalizes the composition chain of a shape
`D = (f, …, f)`. Let `δ = b ϖ_E^ν ∈ E^×` (`b` a unit, `ϖ_E` a uniformizer of `E`) with
`gcd(ν, e) = 1` and `δ^e π^{-ν} = a` a unit whose residue generates the residue field of `E` over
that of `F`. Let `γ'` be an integral matrix with entries below the diagonal in the maximal ideal
and diagonal entries `≡ 1`, commuting with `δ`. If `g ∈ GL_n(F)` and the block shape `α` of `s`,
`e s = n`, satisfy `ζ^{-ν s} g^{-1} (δ γ') g ∈ J0 F (blkOf α^e)`, then `f` divides every block
size of `α`, and `g = g' u` with `g'` an `E`-linear automorphism of `F^n` and
`u ∈ J0 F (blkOf α^e)`. -/
def CyclicInductionParahoricSupportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
    [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]
    (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
    (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
    (δ : Eˣ) (ν : ℤ) (b a : (subfieldIntegers F.Carrier E)ˣ),
    δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
    δ ^ (subfieldRamificationIndex F.Carrier E : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) =
      subfieldIntegerUnits E a →
    Algebra.adjoin F.canonicalTopologicalData.Integers
      {residue (subfieldIntegers F.Carrier E) (a : subfieldIntegers F.Carrier E)} = ⊤ →
    Int.gcd ν (subfieldRamificationIndex F.Carrier E : ℤ) = 1 →
    Nat.Coprime p (subfieldRamificationIndex F.Carrier E) →
    ∀ (γ' : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
    (∀ i j : Fin (r + 1), j < i →
      γ'.val i j ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
    (∀ i, γ'.val i i - 1 ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
    Commute (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ)
      (Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) →
    ∀ (D : BlockShape (r + 1)), (∀ j, D.size j = subfieldResidueDegree F.Carrier E) →
    (∀ x : Eˣ, subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) x ∈
      (compositionChain hπ D).stabilizer) →
    ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F.Carrier E * s = r + 1)
      (g : GL (Fin (r + 1)) F.Carrier),
    (iwahoriRotation hπ r ^ (ν * s))⁻¹ * (g⁻¹ *
        Matrix.GeneralLinearGroup.toLin.symm
          (subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier) δ *
            Matrix.GeneralLinearGroup.toLin
              (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype γ')) *
        g) ∈
      J0 F.Carrier (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)) →
    (∀ i, subfieldResidueDegree F.Carrier E ∣ α.size i) ∧
      ∃ (g' : (Fin (r + 1) → F.Carrier) ≃ₗ[E] (Fin (r + 1) → F.Carrier))
        (u : GL (Fin (r + 1)) F.Carrier),
        u ∈ J0 F.Carrier
          (blkOf (repeatShape α (subfieldRamificationIndex F.Carrier E) (r + 1) hN)) ∧
        Matrix.GeneralLinearGroup.toLin g =
          LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F.Carrier) *
            Matrix.GeneralLinearGroup.toLin u

theorem cyclicInductionParahoricSupport : CyclicInductionParahoricSupportStatement.{u, v} := by
  intro p _ F r E _ _ _ _ _ π hπ ϖ hϖ δ ν b a hδ ha haRes hCop hTame γ' hLower hDiagonal hComm
    D hD hDE s α hN g hg
  exact dvd_and_exists_linearEquiv_mul_mem_J0_of_conj_mem F E hπ hϖ δ ν b a hδ ha haRes hCop
    hTame γ' hLower hDiagonal hComm D hD hDE α hN g hg

end Langlands.BaseChange
