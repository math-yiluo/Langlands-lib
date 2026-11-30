import Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateStatement
import Langlands.AbelianScheme.NeronModelSpecialPoints
import Langlands.AbelianScheme.Tate.FixedPointHomPrimeAdic
import Langlands.AbelianScheme.Tate.FixedTorsionRationalPoints
import Langlands.GroupScheme.QuasiCompactComponentPowers
import Langlands.GroupScheme.Rational.QuasiSplitRegularClassRationalReduction

/-! # Inertia invariants of the rational Tate module are the Tate module of the special
identity component -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.NeronModel

open GroupScheme.Tate.PrimeAdic (pointMap rationalPointMap rationalPointMap_tmul
  rationalPointMapEquiv rationalPointMapEquivOfLevel)

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)
  {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L))

/-- Integral points of the Néron model restricted to the generic fibre and then to the
geometric point `s`. -/
def geometricPointsHom :
    (Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) →* (Over.mk s ⟶ A.toGrp.X) :=
  (Tate.pointRestriction s A.toGrp).comp N.genericPointsHom

lemma geometricPointsHom_injective : Function.Injective (N.geometricPointsHom s) := by
  have := GroupScheme.epi_spec_field s
  exact (Tate.pointRestriction_injective s A.toGrp).comp N.genericPointsHom_bijective.1

/-- A torsion point of `A` at the geometric point `s` is fixed by the whole fundamental group
exactly when it comes from an integral point of the Néron model. -/
theorem levelMonodromy_fixed_iff_exists [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤))) (n : ℕ)
    (y : GroupScheme.Tate.Level A.toGrp (Over.mk s) (ℓ ^ n)) :
    (∀ g : FundamentalGroup s (geometricFiberFinite s),
        Tate.levelMonodromy s (geometricFiberFinite s) torsionFiniteEtale A (ℓ ^ n)
          (pow_pos (Fact.out : ℓ.Prime).pos n) (hu n) g y = y) ↔
      ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X,
        N.geometricPointsHom s x = (Additive.toMul y).val := by
  have := GroupScheme.epi_spec_field s
  rw [Tate.levelMonodromy_fixed_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := N.genericPointsHom_bijective.2 x
    exact ⟨z, hx⟩
  · rintro ⟨z, hz⟩
    exact ⟨N.genericPointsHom z, hz⟩

/-- Postcomposition with an open immersion of group schemes is injective on points. -/
lemma postcompPoints_injective_of_isOpenImmersion {S : Scheme.{u}} {G H : GroupScheme S}
    (f : H ⟶ G) [IsOpenImmersion f.hom.hom.left] (T : Over S) :
    Function.Injective (GroupScheme.postcompPoints T f) := by
  intro x y h
  apply Over.OverMorphism.ext
  exact (cancel_mono f.hom.hom.left).mp (congrArg CommaMorphism.left h)

/-- The fixed subspace of the rational Tate module at `s` is linearly isomorphic to the
rational Tate module of the integral points of the Néron model, through the rational Tate
map of `geometricPointsHom`. -/
def fixedTateEquiv [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤))) :
    Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
        (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ :=
  Tate.PrimeAdic.rationalFixedEquiv (N.geometricPointsHom_injective s)
    (N.levelMonodromy_fixed_iff_exists s ℓ hu)

lemma fixedTateEquiv_apply [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (w : GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ)
    (hw : rationalPointMap ℓ (N.geometricPointsHom s) w ∈
      Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu) :
    N.fixedTateEquiv s ℓ hu ⟨_, hw⟩ = w := by
  rw [fixedTateEquiv, Tate.PrimeAdic.rationalFixedEquiv, LinearEquiv.symm_apply_eq]
  rfl

/-- The rational Tate module of a relative identity component `J` of the geometric special
fibre is linearly isomorphic to that of the geometric special fibre, through the rational
Tate map of the inclusion of points. -/
def identityComponentTateEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) :
    GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.geometricSpecialFibre.toGrp (Over.mk (𝟙 _)) ℓ :=
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hi.isOpenImmersion
  have : Smooth N.geometricSpecialFibre.toGrp.X.hom :=
    have : Smooth N.group.X.hom := N.property.smooth
    inferInstanceAs (Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W)))
  have : QuasiCompact N.geometricSpecialFibre.toGrp.X.hom :=
    have : QuasiCompact N.group.X.hom := N.property.quasiCompact
    inferInstanceAs (QuasiCompact (pullback.snd N.group.X.hom (geometricSpecialPoint W)))
  have hpow := GroupScheme.IdentityComponent.exists_pos_pow_lift_of_isOpenImmersion
    N.geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i)
  rationalPointMapEquiv ℓ
    (postcompPoints_injective_of_isOpenImmersion (CommGroupScheme.groupHom i) _)
    hpow.choose_spec.1 hpow.choose_spec.2

lemma identityComponentTateEquiv_apply (ℓ : ℕ) [Fact ℓ.Prime]
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (v : GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ) :
    N.identityComponentTateEquiv ℓ i hi v =
      rationalPointMap ℓ (GroupScheme.postcompPoints _ (CommGroupScheme.groupHom i)) v :=
  rfl

variable [HenselianLocalRing W] [IsSepClosed (ResidueField W)]

/-- Over a strictly Henselian discrete valuation ring in which `ℓ` is invertible, the rational
Tate module of the integral points of the Néron model is linearly isomorphic to that of its
geometric special fibre, through the rational Tate map of reduction. -/
def specialTateEquiv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W)) :
    GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
        (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.geometricSpecialFibre.toGrp (Over.mk (𝟙 _)) ℓ :=
  rationalPointMapEquivOfLevel ℓ (N.specialPointsHom_level_bijective hℓ)

lemma specialTateEquiv_apply (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
    (w : GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ) :
    N.specialTateEquiv ℓ hℓ w = rationalPointMap ℓ N.specialPointsHom w :=
  rfl

/-- **The inertia-invariant part of the rational Tate module** (SGA 7, IX, 2.2.5). Over a
strictly Henselian discrete valuation ring `W` in which the prime `ℓ` is invertible, the
subspace of the rational `ℓ`-adic Tate module of `A` at a geometric point `s` fixed by the
fundamental group of the generic point is linearly isomorphic to the rational `ℓ`-adic Tate
module of any relative identity component `J` of the geometric special fibre of the Néron
model.

The equivalence is `fixedTateEquiv`, then `specialTateEquiv`, then the inverse of
`identityComponentTateEquiv`. -/
def inertiaInvariantTateEquiv [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) :
    Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ :=
  ((N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)).trans
    (N.identityComponentTateEquiv ℓ i hi).symm

/-- The equivalence `inertiaInvariantTateEquiv` on the image of a vector `w` of the rational
Tate module of the integral points of the Néron model: followed by the rational Tate map of
the inclusion of the points of `J`, it is the rational Tate map of reduction to the geometric
special fibre. -/
theorem rationalPointMap_inertiaInvariantTateEquiv [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (w : GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ)
    (hw : rationalPointMap ℓ (N.geometricPointsHom s) w ∈
      Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu) :
    rationalPointMap ℓ (GroupScheme.postcompPoints _ (CommGroupScheme.groupHom i))
        (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi ⟨_, hw⟩) =
      rationalPointMap ℓ N.specialPointsHom w := by
  rw [← identityComponentTateEquiv_apply N ℓ i hi, inertiaInvariantTateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    fixedTateEquiv_apply, specialTateEquiv_apply]

/-- The pure-tensor form of `rationalPointMap_inertiaInvariantTateEquiv`: on `a ⊗ x` with `x`
in the integral Tate module of the integral points of the Néron model. -/
theorem rationalPointMap_inertiaInvariantTateEquiv_tmul [IsAlgClosed Ω] (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    (a : ℚ_[ℓ]) (x : GroupScheme.Tate.PrimeAdic.Integral N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ)
    (hx : a ⊗ₜ[ℤ_[ℓ]] pointMap ℓ (N.geometricPointsHom s) x ∈
      Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu) :
    rationalPointMap ℓ (GroupScheme.postcompPoints _ (CommGroupScheme.groupHom i))
        (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi ⟨_, hx⟩) =
      a ⊗ₜ[ℤ_[ℓ]] pointMap ℓ N.specialPointsHom x := by
  have hx' : rationalPointMap ℓ (N.geometricPointsHom s) (a ⊗ₜ[ℤ_[ℓ]] x) ∈
      Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu := by
    rw [rationalPointMap_tmul]
    exact hx
  have e : (⟨_, hx⟩ : Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s)
      torsionFiniteEtale A ℓ hu) = ⟨_, hx'⟩ :=
    Subtype.ext (rationalPointMap_tmul ℓ _ a x).symm
  rw [e, N.rationalPointMap_inertiaInvariantTateEquiv s ℓ hℓ hu i hi (a ⊗ₜ[ℤ_[ℓ]] x) hx',
    rationalPointMap_tmul]

end Langlands.AbelianScheme.NeronModel

namespace Langlands.AbelianScheme

/-- Proof of `StrictHenselianInertiaInvariantTateStatement`, by the equivalence
`NeronModel.inertiaInvariantTateEquiv`. -/
theorem strictHenselianInertiaInvariantTate : StrictHenselianInertiaInvariantTateStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ N ℓ _ hℓ _ _ _ s hu _ i hi =>
    ⟨N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi⟩

end Langlands.AbelianScheme
