import Langlands.AbelianScheme.Tate.PrimeLevelMonodromyPGroup
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.Tate.RestrictedProductProof
import Langlands.Galois.Local.CoprimeInertiaGenerator
import Mathlib.GroupTheory.Perm.Support

/-!
# A single element detects rational Tate invariants
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Padic

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale

universe u

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S) (hfin : ∀ Y : Cover S, Finite (Fiber s Y))
  (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

local notation "ρ[" n "]" =>
  levelMonodromyHom s hfin A (pow_pos (Nat.Prime.pos (Fact.out : p.Prime)) n) (hu n)
local notation "Vact" => rationalMonodromy s hfin torsionFiniteEtale A p hu

/-- The monodromy of `g` has the same fixed vectors as the whole image of `φ`. -/
def HasCommonFixedVectors {G : Type*} [Group G]
    (φ : G →* FundamentalGroup s hfin) (g : G) : Prop :=
  ∀ v : Rational A (Over.mk s) p, Vact (φ g) v = v ↔ ∀ h : G, Vact (φ h) v = v

/-- An element generating each finite torsion image detects the common fixed
vectors in the rational Tate module. -/
theorem rationalMonodromy_fixed_iff_of_generates_levels {G : Type*} [Group G]
    (φ : G →* FundamentalGroup s hfin) (g : G)
    (hgen : ∀ (n : ℕ) (h : G), ∃ k : ℤ, ρ[n] (φ (g ^ k)) = ρ[n] (φ h))
    (v : Rational A (Over.mk s) p) :
    Vact (φ g) v = v ↔ ∀ h : G, Vact (φ h) v = v := by
  refine ⟨?_, fun h => h g⟩
  intro hv h
  obtain ⟨m, t, ht⟩ :=
    GroupScheme.Tate.PrimeAdic.exists_prime_pow_nsmul_mem_integralImage A.toGrp (Over.mk s) p v
  have hg : monodromy s hfin torsionFiniteEtale A p hu (φ g) t = t := by
    apply GroupScheme.Tate.PrimeAdic.toRational_injective A.toGrp (Over.mk s) p
    rw [toRational_monodromy, ht, map_nsmul, hv]
  have hh : monodromy s hfin torsionFiniteEtale A p hu (φ h) t = t := by
    apply Subtype.ext
    funext n
    let M := GroupScheme.Tate.Level A.toGrp (Over.mk s) (p ^ n)
    let perm := MulAction.toPermHom (M ≃ₗ[ZMod (p ^ n)] M) M
    let x := evaluation A (Over.mk s) p n t
    have hgx : perm (ρ[n] (φ g)) x = x := congrArg (evaluation A (Over.mk s) p n) hg
    obtain ⟨k, hk⟩ := hgen n h
    change (ρ[n] (φ h)) x = x
    rw [← hk]
    change perm (ρ[n] (φ (g ^ k))) x = x
    rw [map_zpow, map_zpow, map_zpow]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hgx k
  have hscaled := congrArg (toRational A (Over.mk s) p) hh
  rw [toRational_monodromy, ht, map_nsmul] at hscaled
  exact smul_right_injective _
    (pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0))
    (by simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hscaled)

open IsLocalRing ValuativeRel LocalGalois.SepClosed

/-- Inertia at residue characteristic prime to `p` has a single element
detecting rational Tate invariants when its finite actions are `p`-groups. -/
theorem exists_inertia_rationalMonodromy_fixed_iff
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L] [IsSepClosure K L]
    (hp : (ringChar 𝓀[K]).Coprime p)
    (φ : absoluteInertia K L →* FundamentalGroup s hfin) (hφ : Continuous φ)
    (hpGroup : ∀ n : ℕ, IsPGroup p ((ρ[n]).comp φ).range) :
    ∃ g : absoluteInertia K L, HasCommonFixedVectors s hfin A p hu φ g := by
  let H (n : ℕ) :=
    GroupScheme.Tate.Level A.toGrp (Over.mk s) (p ^ n) ≃ₗ[ZMod (p ^ n)]
      GroupScheme.Tate.Level A.toGrp (Over.mk s) (p ^ n)
  let (n : ℕ) : TopologicalSpace (H n) := ⊥
  let (n : ℕ) : DiscreteTopology (H n) := ⟨rfl⟩
  let τ (n : ℕ) : absoluteInertia K L →* H n := (ρ[n]).comp φ
  have hτ (n : ℕ) : Continuous (τ n) :=
    (continuous_levelMonodromyHom s hfin A _ (hu n)).comp hφ
  have hker (n : ℕ) : (τ (n + 1)).ker ≤ (τ n).ker := by
    intro g hg
    have hg' := MonoidHom.mem_ker.mp hg
    apply MonoidHom.mem_ker.mpr
    apply LinearEquiv.ext
    intro x
    let d : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
    let inc := GroupScheme.Tate.levelInclusionOfDvd A.toGrp (Over.mk s) d
    have hinc : Function.Injective inc := by
      intro y z hyz
      apply GroupScheme.Tate.toSection_injective A.toGrp (Over.mk s) (p ^ n)
      exact congrArg (GroupScheme.Tate.toSection A.toGrp (Over.mk s) (p ^ (n + 1))) hyz
    apply hinc
    change inc (levelMonodromy s hfin torsionFiniteEtale A (p ^ n)
      (pow_pos (Fact.out : p.Prime).pos n) (hu n) (φ g) x) = inc x
    rw [← levelMonodromy_inclusion s hfin A (pow_pos (Fact.out : p.Prime).pos n)
      (pow_pos (Fact.out : p.Prime).pos (n + 1)) (hu n) (hu (n + 1)) d (φ g) x]
    exact congrArg (fun e : H (n + 1) => e (inc x)) hg'
  obtain ⟨g, hg⟩ := GaloisCohomology.Local.exists_generator_inertia_ranges
    K L hp τ hτ hpGroup hker
  exact ⟨g, rationalMonodromy_fixed_iff_of_generates_levels s hfin A p hu φ g hg⟩

end Langlands.AbelianScheme.Tate.PrimeAdic
