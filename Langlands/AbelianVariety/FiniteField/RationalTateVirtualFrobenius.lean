import Langlands.AbelianVariety.FiniteField.RationalTateGenuinePower
import Langlands.AbelianVariety.FiniteField.RationalTateInjective
import Langlands.AbelianScheme.GenuineFrobeniusInAdjoin

/-! # The rational Tate comparison for virtual Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

universe u

namespace Langlands.AbelianScheme

open Tate.PrimeAdic AbelianVariety

section Intertwiners

variable {S : Scheme.{u}} {A B : AbelianScheme S}
variable (x : End0 A) (y : End0 B)

private def rationalDifference : Module.End ℚ (Hom0 A B) :=
  end0PostAction A B y - end0PreAction A B x

/-- The rational homomorphisms intertwining two rational endomorphisms. -/
def rationalIntertwiners : Submodule ℚ (Hom0 A B) :=
  (rationalDifference x y).ker

theorem mem_rationalIntertwiners_iff {f : Hom0 A B} :
    f ∈ rationalIntertwiners x y ↔
      comp0 A A B x.asHom f = comp0 A B B f y.asHom := by
  change comp0 A B B f y.asHom - comp0 A A B x.asHom f = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

variable (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "VA" => Rational A T ℓ
local notation "VB" => Rational B T ℓ

private def tateDifference : Module.End ℚ_[ℓ] (VA →ₗ[ℚ_[ℓ]] VB) :=
  LinearMap.llcomp ℚ_[ℓ] VA VB VB (rationalEndAction T ℓ B y) -
    LinearMap.lcomp ℚ_[ℓ] VB (rationalEndAction T ℓ A x)

private theorem tateDifference_naturality :
    (extendRationalTateHomMapAt A B ℓ T).comp ((rationalDifference x y).baseChange ℚ_[ℓ]) =
      (tateDifference x y T ℓ).comp (extendRationalTateHomMapAt A B ℓ T) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c f
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, extendRationalTateHomMapAt,
    LinearMap.liftBaseChange_tmul, map_smul]
  congr 1
  change rationalHomMap T ℓ
    (Rationalization.comp _ _ _ f y.asHom - Rationalization.comp _ _ _ x.asHom f) =
    (rationalHomMap T ℓ y.asHom).comp (rationalHomMap T ℓ f) -
      (rationalHomMap T ℓ f).comp (rationalHomMap T ℓ x.asHom)
  simp only [map_sub, rationalHomMap_comp]

private def extendOnDifferenceKernel :
    ((rationalDifference x y).baseChange ℚ_[ℓ]).ker →ₗ[ℚ_[ℓ]]
      linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) :=
  ((extendRationalTateHomMapAt A B ℓ T).comp
    ((rationalDifference x y).baseChange ℚ_[ℓ]).ker.subtype).codRestrict _ (fun z => by
      change tateDifference x y T ℓ (extendRationalTateHomMapAt A B ℓ T z) = 0
      rw [← LinearMap.comp_apply, ← tateDifference_naturality, LinearMap.comp_apply,
        LinearMap.mem_ker.mp z.property, map_zero])

/-- Scalar extension of rational intertwiners maps to Tate intertwiners. -/
def extendRationalTateIntertwiners :
    ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners x y →ₗ[ℚ_[ℓ]]
      linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) :=
  (extendOnDifferenceKernel x y T ℓ).comp
    ((rationalDifference x y).tensorKerEquiv ℚ_[ℓ] ℚ_[ℓ]).toLinearMap

@[simp]
theorem extendRationalTateIntertwiners_tmul (c : ℚ_[ℓ]) (f : rationalIntertwiners x y) :
    (extendRationalTateIntertwiners x y T ℓ (c ⊗ₜ[ℚ] f)).1 = c • rationalHomMap T ℓ f.1 :=
  rfl

/-- Injectivity of the ambient Tate map and existence of ambient preimages
for all intertwiners give the Tate equivalence on the intertwiner space. -/
def rationalTateIntertwinersEquivOfRange
    (hinj : Function.Injective (extendRationalTateHomMapAt A B ℓ T))
    (hrange : linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) ≤
      (extendRationalTateHomMapAt A B ℓ T).range) :
    ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners x y ≃ₗ[ℚ_[ℓ]]
      linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) := by
  refine ((rationalDifference x y).tensorKerEquiv ℚ_[ℓ] ℚ_[ℓ]).trans
    (LinearEquiv.ofBijective (extendOnDifferenceKernel x y T ℓ) ⟨?_, ?_⟩)
  · intro z w hzw
    exact Subtype.ext (hinj (congrArg Subtype.val hzw))
  · intro g
    obtain ⟨z, hz⟩ := hrange g.property
    have hdz : (rationalDifference x y).baseChange ℚ_[ℓ] z = 0 := by
      apply hinj
      rw [map_zero, ← LinearMap.comp_apply, tateDifference_naturality, LinearMap.comp_apply, hz]
      exact g.property
    exact ⟨⟨z, LinearMap.mem_ker.mpr hdz⟩, Subtype.ext hz⟩

@[simp]
theorem rationalTateIntertwinersEquivOfRange_apply
    (hinj : Function.Injective (extendRationalTateHomMapAt A B ℓ T))
    (hrange : linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) ≤
      (extendRationalTateHomMapAt A B ℓ T).range)
    (f : ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners x y) :
    rationalTateIntertwinersEquivOfRange x y T ℓ hinj hrange f =
      extendRationalTateIntertwiners x y T ℓ f :=
  rfl

end Intertwiners

private theorem linearIntertwiners_le_aeval {K V W : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    [Module ℚ V] [Module ℚ W] [IsScalarTower ℚ K V] [IsScalarTower ℚ K W]
    [SMulCommClass K ℚ V] [SMulCommClass K ℚ W]
    (a : Module.End K V) (b : Module.End K W) (P : ℚ[X]) :
    linearIntertwiners a b ≤ linearIntertwiners (aeval a P) (aeval b P) := by
  intro f hf
  have h := mem_linearIntertwiners_iff.mp hf
  have hp (n : ℕ) (v : V) : f ((a ^ n) v) = (b ^ n) (f v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  apply mem_linearIntertwiners_iff.mpr
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    intro v
    simp only [_root_.map_add, LinearMap.add_apply, hP v, hQ v]
  | monomial n c =>
    intro v
    simp only [aeval_monomial, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_rat_smul, hp]

section FiniteModel

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k] [IsAlgClosure F k]
variable (A B : AbelianScheme (Spec (.of F))) (ℓ : ℕ) [Fact ℓ.Prime]

set_option quotPrecheck false

local notation "geom" A:max =>
  (baseChange (Spec.map (CommRingCat.ofHom (algebraMap F k)))).obj A
local notation "test" => Over.mk (𝟙 (Spec (.of k)))
local notation "Φ" A:max => baseChangedFieldFrobenius (L := k) A
local notation "π" A:max => endToEnd0 (geom A) (Φ A)

omit [IsAlgClosure F k] in
private theorem rationalEndAction_genuinePower (d : ℕ) :
    rationalEndAction (test) ℓ (geom A) ((π A) ^ d) = rationalMap (test) ℓ ((Φ A) ^ d).asHom := by
  rw [← (endToEnd0 _).map_pow, rationalEndAction_apply, endToEnd0_apply]
  exact rationalHomMap_ofHom (test) ℓ ((Φ A) ^ d).asHom

private theorem geometricVirtualIntertwiners_le_range (x₀ : End0 (geom A))
    (y₀ : End0 (geom B)) (hℓ : (ℓ : F) ≠ 0) {d : ℕ}
    (hd : 0 < d) {P : ℚ[X]} (hA : aeval x₀ P = (π A) ^ d) (hB : aeval y₀ P = (π B) ^ d) :
    linearIntertwiners (rationalEndAction (test) ℓ (geom A) x₀)
        (rationalEndAction (test) ℓ (geom B) y₀) ≤
      (extendRationalTateHomMapAt (geom A) (geom B) ℓ (test)).range := by
  let a := rationalEndAction (test) ℓ (geom A)
  let b := rationalEndAction (test) ℓ (geom B)
  have h := linearIntertwiners_le_aeval (K := ℚ_[ℓ]) (a x₀) (b y₀) P
  rw [aeval_algHom_apply a, aeval_algHom_apply b, hA, hB] at h
  change _ ≤ linearIntertwiners (rationalEndAction (test) ℓ (geom A) ((π A) ^ d))
    (rationalEndAction (test) ℓ (geom B) ((π B) ^ d)) at h
  rw [rationalEndAction_genuinePower A ℓ, rationalEndAction_genuinePower B ℓ] at h
  exact h.trans (linearIntertwiners_genuinePower_le_range A B ℓ hℓ hd)

/-- One rational polynomial in the given endomorphisms gives the same
positive genuine Frobenius power on their two geometric fibres. -/
def HasCommonGenuinePowerInAdjoin (x : End0 (geom A)) (y : End0 (geom B)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ P : ℚ[X],
    aeval (A := End0 (geom A)) x P = (π A) ^ d ∧
      aeval (A := End0 (geom B)) y P = (π B) ^ d

set_option backward.isDefEq.respectTransparency.types false in
/-- The Tate comparison for two virtual Frobenii whose common polynomial
gives a genuine Frobenius power on both geometric fibres. -/
def rationalTateVirtualFrobeniusEquiv (x : End0 (geom A)) (y : End0 (geom B)) (hℓ : (ℓ : F) ≠ 0)
    (h : HasCommonGenuinePowerInAdjoin (k := k) A B x y) :
    ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners (A := geom A) (B := geom B) x y ≃ₗ[ℚ_[ℓ]]
      linearIntertwiners (rationalEndAction (test) ℓ (geom A) x)
        (rationalEndAction (test) ℓ (geom B) y) := by
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have hℓk : (ℓ : k) ≠ 0 := by
    rw [← map_natCast (algebraMap F k), map_ne_zero_iff _ (algebraMap F k).injective]
    exact hℓ
  exact rationalTateIntertwinersEquivOfRange (A := geom A) (B := geom B) x y (test) ℓ
    (extendRationalTateHomMapAt_injective_at_identity (geom A) (geom B) ℓ hℓk)
    (by
      obtain ⟨d, hd, P, hA, hB⟩ := h
      exact geometricVirtualIntertwiners_le_range A B ℓ x y hℓ hd hA hB)

@[simp]
theorem rationalTateVirtualFrobeniusEquiv_apply (x : End0 (geom A)) (y : End0 (geom B))
    (hℓ : (ℓ : F) ≠ 0) (h : HasCommonGenuinePowerInAdjoin (k := k) A B x y)
    (f : ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners (A := geom A) (B := geom B) x y) :
    rationalTateVirtualFrobeniusEquiv (k := k) A B ℓ x y hℓ h f =
      extendRationalTateIntertwiners (A := geom A) (B := geom B) x y (test) ℓ f :=
  rfl

end FiniteModel

section Centralizer

variable {F k : Type} [Field F] [Finite F] [Field k] [Algebra F k] [IsAlgClosure F k]
variable (A : AbelianScheme (Spec (.of F))) (ℓ : ℕ) [Fact ℓ.Prime]

set_option quotPrecheck false

local notation "geom" =>
  (baseChange (Spec.map (CommRingCat.ofHom (algebraMap F k)))).obj A
local notation "test" => Over.mk (𝟙 (Spec (.of k)))

set_option backward.isDefEq.respectTransparency.types false in
/-- For one virtual Frobenius, its generated rational algebra containing
a genuine power suffices for the centralizer comparison. -/
def rationalTateVirtualFrobeniusCentralizerEquiv (x : End0 (geom)) (hℓ : (ℓ : F) ≠ 0)
    (hx : HasGenuinePowerInAdjoin (k := k) A x) :
    ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners (A := geom) (B := geom) x x ≃ₗ[ℚ_[ℓ]]
      linearIntertwiners (rationalEndAction (test) ℓ (geom) x)
        (rationalEndAction (test) ℓ (geom) x) := by
  refine rationalTateVirtualFrobeniusEquiv (k := k) A A ℓ x x hℓ ?_
  obtain ⟨d, hd, hx⟩ := hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨P, hP⟩ := hx
  exact ⟨d, hd, P, hP, hP⟩

@[simp]
theorem rationalTateVirtualFrobeniusCentralizerEquiv_apply (x : End0 (geom))
    (hℓ : (ℓ : F) ≠ 0) (hx : HasGenuinePowerInAdjoin (k := k) A x)
    (f : ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners (A := geom) (B := geom) x x) :
    rationalTateVirtualFrobeniusCentralizerEquiv (k := k) A ℓ x hℓ hx f =
      extendRationalTateIntertwiners (A := geom) (B := geom) x x (test) ℓ f :=
  rfl

end Centralizer

end Langlands.AbelianScheme
