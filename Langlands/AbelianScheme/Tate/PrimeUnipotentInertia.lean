import Langlands.AbelianScheme.AlgClosedPointDivisibility
import Langlands.AbelianScheme.Tate.GeometricTorsionReduction
import Langlands.AbelianScheme.Tate.PrimeAdicSeparation
import Langlands.AbelianScheme.Tate.PrimeInertiaGenerator

/-!
# Finite torsion images of square-zero monodromy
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
local notation "Tact" => monodromy s hfin torsionFiniteEtale A p hu
local notation "ι" => toRational A (Over.mk s) p

/-- Every monodromy operator in the image of `φ`, after subtracting the
identity, has square zero on the rational Tate module. -/
def HasSquareZeroMonodromy {G : Type*} [Group G]
    (φ : G →* FundamentalGroup s hfin) : Prop :=
  ∀ g : G, ((Vact (φ g)).toLinearMap - 1) ^ 2 = 0

/-- Rational square-zero monodromy gives a prime-power order bound at every
finite torsion level. -/
theorem isPGroup_levelMonodromy_range_of_hasSquareZeroMonodromy [IsAlgClosed Ω]
    {G : Type*} [Group G] (φ : G →* FundamentalGroup s hfin)
    (hsq : HasSquareZeroMonodromy s hfin A p hu φ) (n : ℕ) :
    IsPGroup p ((ρ[n]).comp φ).range := by
  have hp := natCast_ne_zero_at_point p (by simpa only [pow_one] using hu 1) s
  have hdiv (x : Over.mk s ⟶ A.toGrp.X) : ∃ y, y ^ p = x :=
    algClosedPointDivisibility S A Ω s p hp x
  let ev := evaluation A (Over.mk s) p n
  have hev : Function.Surjective ev :=
    GroupScheme.Tate.PrimeAdic.evaluation_surjective_of_pow A.toGrp (Over.mk s) p hdiv n
  rw [isPGroup_iff_pow_pow_eq_one]
  rintro ⟨e, g, hg⟩
  subst e
  let e := ρ[n] (φ g)
  refine ⟨n, Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  change (e ^ (p ^ n)) x = x
  let T := Tact (φ g)
  let V := Vact (φ g)
  have hT (t : Integral A (Over.mk s) p) : T (T t - t) = T t - t := by
    have hV : V (V (ι t) - ι t) = V (ι t) - ι t := by
      have h := LinearMap.congr_fun (hsq g) (ι t)
      rw [pow_two] at h
      exact sub_eq_zero.mp h
    apply GroupScheme.Tate.PrimeAdic.toRational_injective A.toGrp (Over.mk s) p
    change ι (T (T t - t)) = ι (T t - t)
    have hι (z : Integral A (Over.mk s) p) : ι (T z) = V (ι z) :=
      toRational_monodromy s hfin torsionFiniteEtale A p hu (φ g) z
    simpa only [hι, map_sub] using hV
  have hex : e (e x - x) = e x - x := by
    obtain ⟨t, rfl⟩ := hev x
    have hact (z : Integral A (Over.mk s) p) : ev (T z) = e (ev z) :=
      evaluation_monodromyMap s hfin torsionFiniteEtale A p hu (φ g) n z
    simpa only [hact, map_sub] using congrArg ev (hT t)
  have hiter (k : ℕ) : (e ^ k) x = x + k • (e x - x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, _root_.map_add, map_nsmul, hex, succ_nsmul]
      abel
  rw [hiter, GroupScheme.Tate.level_nsmul_eq_zero A.toGrp (Over.mk s) (p ^ n), add_zero]

open IsLocalRing ValuativeRel LocalGalois.SepClosed

/-- With square-zero rational monodromy and residue characteristic prime to
`p`, one inertia element has exactly the common fixed vectors. -/
theorem exists_inertia_fixedVectors_of_hasSquareZeroMonodromy [IsAlgClosed Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L] [IsSepClosure K L]
    (hp : (ringChar 𝓀[K]).Coprime p)
    (φ : absoluteInertia K L →* FundamentalGroup s hfin) (hφ : Continuous φ)
    (hsq : HasSquareZeroMonodromy s hfin A p hu φ) :
    ∃ g : absoluteInertia K L, HasCommonFixedVectors s hfin A p hu φ g :=
  exists_inertia_rationalMonodromy_fixed_iff s hfin A p hu K L hp φ hφ
    (isPGroup_levelMonodromy_range_of_hasSquareZeroMonodromy s hfin A p hu φ hsq)

end Langlands.AbelianScheme.Tate.PrimeAdic
