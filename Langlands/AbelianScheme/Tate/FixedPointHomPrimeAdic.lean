import Langlands.AbelianScheme.Tate.PointHomPrimeAdic
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.Tate.RestrictedProductProof

/-! # Monodromy-fixed rational Tate vectors from fixed torsion points -/

set_option maxHeartbeats 800000

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianScheme.Tate.PrimeAdic
universe u v
open Langlands.AlgebraicGeometry.FiniteEtale
open GroupScheme.Tate.PrimeAdic (pointMap rationalPointMap evaluation_pointMap
  rationalPointMap_tmul rationalPointMap_injective mem_range_pointMap)

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S) (hfin : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
variable {S' : Scheme.{v}} {G : Grp (Over S')} [IsCommMonObj G.X] {T : Over S'}

/-- The subspace of the rational prime-adic Tate module fixed by the whole étale fundamental
group at `s`. -/
def rationalFixed : Submodule ℚ_[p] (Rational A (Over.mk s) p) :=
  ⨅ g : FundamentalGroup s hfin,
    LinearMap.ker ((rationalMonodromyRepresentation s hfin htor A p hu g).toLinearMap - 1)

lemma mem_rationalFixed (v : Rational A (Over.mk s) p) :
    v ∈ rationalFixed s hfin htor A p hu ↔
      ∀ g : FundamentalGroup s hfin, rationalMonodromy s hfin htor A p hu g v = v := by
  simp only [rationalFixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero]
  rfl

variable {s hfin htor A p hu}

/-- Suppose a homomorphism of point groups lands in the points of `A` at `s`, is injective,
and its image meets each prime-power torsion level exactly in the torsion points fixed by
the monodromy action on the fibre at `s`. Then the rational Tate map it induces has image
the fixed subspace. -/
theorem range_rationalPointMap_eq_rationalFixed
    {φ : (T ⟶ G.X) →* (Over.mk s ⟶ A.X)} (hφ : Function.Injective φ)
    (hfix : ∀ (n : ℕ) (y : Level A (Over.mk s) p n),
      (∀ g : FundamentalGroup s hfin,
        levelMonodromy s hfin htor A (p ^ n) (pow_pos (Fact.out : p.Prime).pos n) (hu n) g y =
          y) ↔
        ∃ x : T ⟶ G.X, φ x = (Additive.toMul y).val) :
    LinearMap.range (rationalPointMap p φ) = rationalFixed s hfin htor A p hu := by
  have hint : ∀ y : Integral A (Over.mk s) p,
      (∀ g, monodromy s hfin htor A p hu g y = y) ↔
        y ∈ LinearMap.range (pointMap p φ) := by
    intro y
    constructor
    · intro hy
      apply mem_range_pointMap p hφ
      intro n
      apply (hfix n _).mp
      intro g
      exact congrArg (fun z => evaluation A (Over.mk s) p n z) (hy g)
    · rintro ⟨x, rfl⟩ g
      apply Subtype.ext
      funext n
      exact (hfix n _).mpr ⟨_, rfl⟩ g
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [mem_rationalFixed]
    intro g
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      rw [rationalPointMap_tmul]
      exact (rationalMonodromyMap_tmul s hfin htor A p hu g a _).trans
        (congrArg (a ⊗ₜ[ℤ_[p]] ·) ((hint _).mpr ⟨x, rfl⟩ g))
    | add w₁ w₂ h₁ h₂ =>
      have e := _root_.map_add (rationalPointMap p φ) w₁ w₂
      exact (congrArg (rationalMonodromy s hfin htor A p hu g) e).trans
        ((_root_.map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans e.symm))
  · intro v hv
    rw [mem_rationalFixed] at hv
    obtain ⟨k, y, hy⟩ :=
      GroupScheme.Tate.PrimeAdic.exists_prime_pow_nsmul_mem_integralImage A.toGrp
        (Over.mk s) p v
    have hyfix : ∀ g, monodromy s hfin htor A p hu g y = y := by
      intro g
      apply GroupScheme.Tate.PrimeAdic.toRational_injective A.toGrp (Over.mk s) p
      rw [toRational_monodromy]
      change rationalMonodromy s hfin htor A p hu g
        (GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) p y) = _
      rw [hy, map_nsmul, hv g]
    obtain ⟨x, hx⟩ := (hint y).mp hyfix
    have hpk : ((p ^ k : ℕ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (pow_pos (Fact.out : p.Prime).pos k).ne'
    refine ⟨((p ^ k : ℕ) : ℚ_[p])⁻¹ ⊗ₜ[ℤ_[p]] x, ?_⟩
    rw [rationalPointMap_tmul, hx]
    have hv' : v = ((p ^ k : ℕ) : ℚ_[p])⁻¹ • (p ^ k • v) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, inv_mul_cancel₀ hpk, one_smul]
    rw [hv', ← hy, GroupScheme.Tate.PrimeAdic.toRational_apply]
    symm
    exact (TensorProduct.smul_tmul' _ _ _).trans (by rw [smul_eq_mul, mul_one])

/-- Under the hypotheses of `range_rationalPointMap_eq_rationalFixed`, the fixed subspace is
linearly isomorphic to the rational prime-adic Tate module of the source. -/
def rationalFixedEquiv
    {φ : (T ⟶ G.X) →* (Over.mk s ⟶ A.X)} (hφ : Function.Injective φ)
    (hfix : ∀ (n : ℕ) (y : Level A (Over.mk s) p n),
      (∀ g : FundamentalGroup s hfin,
        levelMonodromy s hfin htor A (p ^ n) (pow_pos (Fact.out : p.Prime).pos n) (hu n) g y =
          y) ↔
        ∃ x : T ⟶ G.X, φ x = (Additive.toMul y).val) :
    rationalFixed s hfin htor A p hu ≃ₗ[ℚ_[p]] GroupScheme.Tate.PrimeAdic.Rational G T p :=
  ((LinearEquiv.ofInjective (rationalPointMap p φ) (rationalPointMap_injective p hφ)).trans
    (LinearEquiv.ofEq _ _ (range_rationalPointMap_eq_rationalFixed hφ hfix))).symm

end Langlands.AbelianScheme.Tate.PrimeAdic
