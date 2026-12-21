import Langlands.Endoscopy.Weighted.DiagramInversions
import Langlands.Endoscopy.Weighted.DiagramShift

/-! # The two pinned expressions for the geometric cochain -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramRootChart

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] {Ω : Type} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  {s : D.Y →+ Additive ℂˣ}

namespace CorootSystem
open FoldedLift TwistedConjugacy
variable (b : R.CorootSystem hp reg Q s z) (a : ∀ i, (R.rootField i)ˣ)

/-- Values on positive indivisible roots. On a negative embedding of
an asymmetric orbit we take the negative of the transported value. -/
def positiveData (k : R.Place Ω) : Ωˣ :=
  if h : R.Symmetric k.1 then Units.map k.2.toMonoidHom (a k.1)
  else if k.2 ∈ b.positive k.1 h then Units.map k.2.toMonoidHom (a k.1)
  else -Units.map k.2.toMonoidHom (a k.1)

/-- The grouped ambient product with special data, or equivalently
the product with twice the coroot on multipliable orbits. -/
def special (σ : Gal(Ω/F)) : U :=
  b.product (b.positiveData a) σ * ∏ k ∈ b.doubleInversions σ, b.coroot k (b.positiveData a k)

variable [CharZero Ω]

/-- Group the ambient inversion product by indivisible restrictions.
On the doubled root the parameter is divided by two. -/
def mwProduct (σ : Gal(Ω/F)) : U :=
  b.product (b.positiveData a) σ *
    ∏ k ∈ b.doubleInversions σ, b.coroot k (b.positiveData a k / Units.mk0 2 two_ne_zero)

omit [CharZero Ω] in
theorem special_eq (σ : Gal(Ω/F)) : b.special a σ =
    ∏ k ∈ b.inversions σ, b.coroot k (b.positiveData a k) ^
      (if (R.orbit k.1).Multipliable then 2 else 1 : ℕ) := by
  rw [special, product, doubleInversions, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : (R.orbit k.1).Multipliable <;> simp [h, pow_two]

variable [CharZero K]

theorem restore (σ : Gal(Ω/F)) :
    (b.change R.typeThreeRatios).val σ * b.mwProduct a σ = b.special a σ := by
  simp only [b.typeThree_apply, mwProduct, map_div, Finset.prod_div_distrib, special]
  rw [← mul_div_assoc, mul_comm, div_mul_cancel]

variable {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)

/-- Pinning coordinates using the Mœglin–Waldspurger data and ambient word. -/
structure PinnedWord where
  sign : ∀ i (h : R.Symmetric i), h.signAut (a i) = -(a i : R.rootField i)
  expression : ∀ σ, b.Expression t.sc σ
  ambient_eq : ∀ σ, ambient (expression σ).word = t.n σ
  coroot_eq : ∀ σ, t.r σ = b.mwProduct a σ

namespace PinnedWord
variable {b a t} (d : b.PinnedWord a t)

theorem folded_eq (σ : Gal(Ω/F)) :
    t.sc (t.r σ) * t.n σ = t.sc (b.special a σ) * folded (d.expression σ).word := by
  rw [Expression.compare, d.ambient_eq, ← b.restore, ← d.coroot_eq, mul_comm _ (t.r σ), map_mul]
  group

theorem coord (σ : Gal(Ω/F)) :
    t.sc (t.v σ) = t.sc (b.special a σ) * folded (d.expression σ).word * (t.g⁻¹ * σ • t.g) := by
  rw [t.coord, d.folded_eq]

include d in
theorem shift_r (hl : IsLocallyConstant t.v) :
    (t.shift reg hl (b.change R.typeThreeRatios)).r = b.special a := by
  funext σ
  change (b.change R.typeThreeRatios).val σ * t.r σ = _
  rw [d.coroot_eq, b.restore]

theorem shift_coord (hl : IsLocallyConstant t.v) (σ : Gal(Ω/F)) :
    t.sc ((t.shift reg hl (b.change R.typeThreeRatios)).v σ) =
      t.sc (b.special a σ) * ambient (d.expression σ).word * (t.g⁻¹ * σ • t.g) := by
  rw [d.ambient_eq, ← d.shift_r hl]
  exact (t.shift reg hl _).coord σ

end PinnedWord
end CorootSystem
end DiagramRootChart
end Langlands.Endoscopy.Weighted
