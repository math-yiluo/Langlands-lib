import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.AbelianScheme.Tate.RestrictedProductProof
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Prime-local homomorphisms on the integral Tate lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Langlands.PrimeLocalIntegers

variable (p : ℕ) [Fact p.Prime]

/-- Every inverted integer in `ℤ_(p)` is a unit in `ℤ_p`, giving the canonical
map from the localization to the completion. -/
def toPadicInt : PrimeLocalIntegers p →+* ℤ_[p] :=
  lift fun _ hn => GroupScheme.Tate.PrimeAdic.isUnit_natCast_of_not_dvd p
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hn.symm)

theorem algebraMap_toPadicInt (a : PrimeLocalIntegers p) :
    algebraMap ℤ_[p] ℚ_[p] (toPadicInt p a) = algebraMap ℚ ℚ_[p] (toRat p a) :=
  DFunLike.congr_fun
    (ringHom_ext ((algebraMap ℤ_[p] ℚ_[p]).comp (toPadicInt p))
      ((algebraMap ℚ ℚ_[p]).comp (toRat p))) a

end Langlands.PrimeLocalIntegers

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime]

/-- Prime-local abelian-scheme homomorphisms inject into the rational Hom
group when all positive integers are invertible on the base. -/
theorem homPToHom0_injective
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    (A B : AbelianScheme S) : Function.Injective (homPToHom0 p A B) := by
  let _ : Module.IsTorsionFree ℤ (A ⟶ B) := .of_smul_eq_zero (by
    intro n f hf
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      apply Tate.hom_nsmul_injective hu (Int.natAbs_pos.mpr hn)
      change n.natAbs • f = n.natAbs • (0 : A ⟶ B)
      rw [nsmul_zero]
      exact natAbs_nsmul_eq_zero.mpr hf)
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (PrimeLocalIntegers.toRat p).toAddMonoidHom.toIntLinearMap
    (PrimeLocalIntegers.toRat_injective (p := p))

/-- The prime-local endomorphism algebra embeds in the rational endomorphism
algebra under the same base hypothesis. -/
theorem endPToEnd0_injective
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    (A : AbelianScheme S) : Function.Injective (endPToEnd0 p A) := by
  intro f g h
  exact congrArg CategoryTheory.End.of <|
    homPToHom0_injective p hu A A (congrArg CategoryTheory.End.asHom h)

namespace Tate.PrimeAdic

/-- A prime-local homomorphism sends the integral `p`-adic Tate lattice into
the target integral lattice at every test object. -/
theorem homPToHom0_preserves_prime_image (T : Over S) {A B : AbelianScheme S}
    (f : HomP p A B) (x : Integral A T p) :
    ∃ y : Integral B T p, rationalHomMap T p (homPToHom0 p A B f) (toRational A T p x) =
      toRational B T p y := by
  induction f using TensorProduct.inductionOn with
  | tmul a f =>
    refine ⟨PrimeLocalIntegers.toPadicInt p a • map T p f x, ?_⟩
    have hf : rationalMap T p f (toRational A T p x) =
        toRational B T p (map T p f x) := rationalMap_tmul T p f 1 x
    rw [homPToHom0_tmul, rationalHomMap_tmul, LinearMap.smul_apply, hf, map_smul,
      ← algebraMap_smul ℚ_[p] (PrimeLocalIntegers.toRat p a),
      ← algebraMap_smul ℚ_[p] (PrimeLocalIntegers.toPadicInt p a),
      PrimeLocalIntegers.algebraMap_toPadicInt]
  | add f g hf hg =>
    obtain ⟨y, hy⟩ := hf
    obtain ⟨z, hz⟩ := hg
    exact ⟨y + z, by rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, hy, hz,
      _root_.map_add]⟩

end Tate.PrimeAdic
end Langlands.AbelianScheme
