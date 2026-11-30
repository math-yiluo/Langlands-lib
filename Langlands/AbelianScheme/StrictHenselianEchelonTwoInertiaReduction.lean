import Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaStatement
import Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoStatement
import Langlands.AbelianScheme.StrictHenselianPotentialSemiabelianCoverStatement
import Langlands.AbelianScheme.Tate.PrimeBaseChange
import Langlands.AbelianScheme.Tate.GeometricTorsionReduction
import Langlands.AbelianScheme.Tate.PointedMonodromyBaseChangeProof
import Langlands.AlgebraicGeometry.FiniteEtale.CoverPowerLift
import Langlands.AlgebraicGeometry.FiniteEtale.CoverStabilizerLift
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure
import WeilConjectures.RingTheory.HenselianDVRExtension
import Mathlib.Topology.Algebra.MulAction

/-! # Inertia of echelon two from semiabelian reduction of a Tate cover

`StrictHenselianEchelonTwoInertiaReductionStatement` says that the Galois criterion in the
direction from semiabelian reduction to inertia of echelon two
(`StrictHenselianSemiabelianEchelonTwoStatement`) and the existence of Tate covers with
potentially semiabelian reduction (`StrictHenselianPotentialSemiabelianCoverStatement`)
imply that an open subgroup of inertia acts unipotently of echelon two on the rational
`ℓ`-adic Tate module (`StrictHenselianEchelonTwoInertiaStatement`), at the same universe.
The module proves it, together with the equivariance of the prime-adic Tate base change
comparison and the descent of the echelon-two identity along equivariant surjections.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale
open scoped TensorProduct

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S S' : Scheme.{u}} (b : S' ⟶ S) {Ω : Type u} [Field Ω]
  (t : Spec (.of Ω) ⟶ S')
  (ht : ∀ Y : Cover S', Finite (Fiber t Y))
  (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime]
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  (hu' : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S', ⊤)))

/-- The integral prime-adic Tate base change comparison intertwines the monodromy of the
base change at `t` with the monodromy at `t ≫ b` through the induced map of fundamental
groups. -/
theorem integralBaseChange_monodromy (g : FundamentalGroup t ht)
    (x : Integral ((AbelianScheme.baseChange b).obj A) (Over.mk t) p) :
    integralBaseChange b A (Over.mk t) p
      (monodromy t ht htor ((AbelianScheme.baseChange b).obj A) p hu' g x) =
    monodromy (t ≫ b) hs htor A p hu
      (fundamentalGroupMap b t (t ≫ b) rfl ht hs g)
      (integralBaseChange b A (Over.mk t) p x) := by
  apply Subtype.ext
  funext n
  exact Tate.levelBaseChange_monodromy b t ht hs htor A (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n) (hu n) (hu' n) g (x.val n)

/-- The rational prime-adic Tate base change comparison intertwines the rational monodromy
of the base change at `t` with the rational monodromy at `t ≫ b`. -/
theorem rationalBaseChange_monodromy (g : FundamentalGroup t ht)
    (x : Rational ((AbelianScheme.baseChange b).obj A) (Over.mk t) p) :
    rationalBaseChange b A (Over.mk t) p
      (rationalMonodromy t ht htor ((AbelianScheme.baseChange b).obj A) p hu' g x) =
    rationalMonodromy (t ≫ b) hs htor A p hu
      (fundamentalGroupMap b t (t ≫ b) rfl ht hs g)
      (rationalBaseChange b A (Over.mk t) p x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    change q ⊗ₜ[ℤ_[p]] integralBaseChange b A (Over.mk t) p
      (monodromy t ht htor ((AbelianScheme.baseChange b).obj A) p hu' g x) =
      q ⊗ₜ[ℤ_[p]] monodromy (t ≫ b) hs htor A p hu
        (fundamentalGroupMap b t (t ≫ b) rfl ht hs g)
        (integralBaseChange b A (Over.mk t) p x)
    rw [integralBaseChange_monodromy]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

/-- If a surjective linear map `q : M → N` intertwines `a` with `a'` and `b` with `b'`, then
`(a - 1) (b - 1) = 0` on `M` implies `(a' - 1) (b' - 1) = 0` on `N`. -/
theorem sub_one_mul_sub_one_eq_zero_of_surjective
    {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (q : M →ₗ[R] N) (hq : Function.Surjective q)
    {a b : Module.End R M} {a' b' : Module.End R N}
    (ha : ∀ x, a' (q x) = q (a x)) (hb : ∀ x, b' (q x) = q (b x))
    (h : (a - 1) * (b - 1) = 0) :
    (a' - 1) * (b' - 1) = 0 := by
  have ha' (x : M) : (a' - 1) (q x) = q ((a - 1) x) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, ha]
  have hb' (x : M) : (b' - 1) (q x) = q ((b - 1) x) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hb]
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  calc
    ((a' - 1) * (b' - 1)) (q x) = q (((a - 1) * (b - 1)) x) := by
      simp only [Module.End.mul_apply, hb', ha']
    _ = (0 : Module.End R N) (q x) := by rw [h]; simp

/-- The Galois criterion from semiabelian reduction to inertia of echelon two, together
with Tate covers having potentially semiabelian reduction, gives an open subgroup of
inertia acting unipotently of echelon two on the rational `ℓ`-adic Tate module, over a
strictly Henselian trait. -/
def StrictHenselianEchelonTwoInertiaReductionStatement : Prop :=
  StrictHenselianSemiabelianEchelonTwoStatement.{u} →
    StrictHenselianPotentialSemiabelianCoverStatement.{u} →
      StrictHenselianEchelonTwoInertiaStatement.{u}

open Tate.PrimeAdic in
/-- Proof of `StrictHenselianEchelonTwoInertiaReductionStatement`. The open subgroup is the
stabilizer of a lift of the geometric point to the finite separable extension `L'`. Its
elements come from the fundamental group of `Spec L'`, where the Tate cover `J` acquires
semiabelian reduction over the integral closure of `W`; the echelon-two identity for the
base change of `J` passes to `J` by the base change comparison and to `A` along the
surjection of rational Tate modules. -/
theorem strictHenselianEchelonTwoInertiaReduction :
    StrictHenselianEchelonTwoInertiaReductionStatement.{u} := by
  intro h35 hcover W L _ _ _ _ _ _ _ _ A ℓ _ hℓ Ω _ _ s hu
  obtain ⟨J, f, hsurj, L', _, _, hfin, hsep, hN⟩ := hcover W L A
  let b : Spec (.of L') ⟶ Spec (.of L) := Spec.algebraMap L L'
  obtain ⟨t, rfl⟩ : ∃ t : Spec (.of Ω) ⟶ Spec (.of L'), t ≫ b = s :=
    ⟨(fieldExtensionCoverPoint L L' s).left, Over.w (fieldExtensionCoverPoint L L' s)⟩
  let Z := fieldExtensionCover L L'
  let x : Fiber (t ≫ b) Z := Over.homMk t rfl
  refine ⟨⟨MulAction.stabilizer _ x, stabilizer_isOpen _ x⟩, ?_⟩
  let : Algebra W L' := ((algebraMap L L').comp (algebraMap W L)).toAlgebra
  have : IsScalarTower W L L' := IsScalarTower.of_algebraMap_eq' rfl
  let W₁ := integralClosure W L'
  have : IsDiscreteValuationRing W₁ :=
    IsDiscreteValuationRing.isDiscreteValuationRing_integralClosure W L L'
  have : HenselianLocalRing W₁ := IsDiscreteValuationRing.henselianLocalRing_integralClosure W L L'
  have : IsFractionRing W₁ L' :=
    Stacks.DiscreteValuationRing.Ramification.isFractionRing_integralClosure W L L'
  have : IsLocalHom (algebraMap W W₁) :=
    IsDiscreteValuationRing.isLocalHom_algebraMap_integralClosure W L L'
  have := Algebra.IsAlgebraic.residueField_of_isIntegral (R := W) (S := W₁)
  have : IsSepClosed (ResidueField W₁) := Algebra.IsAlgebraic.isSepClosed (F := ResidueField W)
  have hℓ₁ : IsUnit (ℓ : W₁) := by simpa using hℓ.map (algebraMap W W₁)
  obtain ⟨N, hNs⟩ := hN W₁
  let hu' (m : ℕ) : IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L'), ⊤)) :=
    Tate.isUnit_natCast_pullback b (ℓ ^ m) (hu m)
  let hs := geometricFiberFinite (t ≫ b)
  let ht := geometricFiberFinite t
  intro g hg h hh
  obtain ⟨σ, hσ⟩ := (exists_fundamentalGroupMap_eq_iff (t ≫ b) hs Z x ht g).mpr
    (MulAction.mem_stabilizer_iff.mp hg)
  obtain ⟨τ, hτ⟩ := (exists_fundamentalGroupMap_eq_iff (t ≫ b) hs Z x ht h).mpr
    (MulAction.mem_stabilizer_iff.mp hh)
  have hJ' := h35 W₁ L' ((AbelianScheme.baseChange b).obj J) N ℓ hℓ₁ hNs Ω t hu' σ τ
  have hJ :
      ((rationalMonodromyRepresentation (t ≫ b) hs torsionFiniteEtale J ℓ hu g).toLinearMap -
          1) *
        ((rationalMonodromyRepresentation (t ≫ b) hs torsionFiniteEtale J ℓ hu h).toLinearMap -
          1) = 0 := by
    subst hσ hτ
    exact sub_one_mul_sub_one_eq_zero_of_surjective
      (Tate.PrimeAdic.rationalBaseChange b J (Over.mk t) ℓ).toLinearMap
      (Tate.PrimeAdic.rationalBaseChange b J (Over.mk t) ℓ).surjective
      (fun y => (Tate.PrimeAdic.rationalBaseChange_monodromy b t ht hs torsionFiniteEtale J ℓ
        hu hu' σ y).symm)
      (fun y => (Tate.PrimeAdic.rationalBaseChange_monodromy b t ht hs torsionFiniteEtale J ℓ
        hu hu' τ y).symm)
      hJ'
  exact sub_one_mul_sub_one_eq_zero_of_surjective (Tate.PrimeAdic.rationalMap (Over.mk (t ≫ b)) ℓ f)
    (hsurj ℓ hℓ Ω (t ≫ b))
    (fun y => Tate.PrimeAdic.rationalMonodromy_map (t ≫ b) hs torsionFiniteEtale ℓ hu f g y)
    (fun y => Tate.PrimeAdic.rationalMonodromy_map (t ≫ b) hs torsionFiniteEtale ℓ hu f h y) hJ

end Langlands.AbelianScheme
