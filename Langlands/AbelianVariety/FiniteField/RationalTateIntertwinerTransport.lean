import Langlands.AbelianVariety.FiniteField.RationalTateVirtualFrobenius

/-! # Transport of Tate intertwiner comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Langlands.AbelianScheme

open Tate.PrimeAdic AbelianVariety

variable {S : Scheme.{u}} {A B A' B' : AbelianScheme S}
variable (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Surjectivity on intertwiners places the local intertwiner space in the
image of the ambient scalar-extended Tate map. -/
theorem linearIntertwiners_le_range_of_surjective (x : End0 A) (y : End0 B)
    (h : Function.Surjective (extendRationalTateIntertwiners x y T ℓ)) :
    linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) ≤
      (extendRationalTateHomMapAt A B ℓ T).range := by
  intro g hg
  obtain ⟨z, hz⟩ := h ⟨g, hg⟩
  have he (f : ℚ_[ℓ] ⊗[ℚ] rationalIntertwiners x y) :
      (extendRationalTateIntertwiners x y T ℓ f).1 =
      extendRationalTateHomMapAt A B ℓ T (((rationalIntertwiners x y).subtype.baseChange ℚ_[ℓ]) f) := by
    induction f using TensorProduct.inductionOn with
    | tmul c f => rfl
    | add f f' hf hf' => simp only [_root_.map_add, Submodule.coe_add, hf, hf']
  exact ⟨_, (he z).symm.trans (congrArg Subtype.val hz)⟩

private theorem rationalSchemeIso_conj (i : A ≅ A') (x : End0 A) (v : Rational A T ℓ) :
    rationalSchemeIso ℓ T i (rationalEndAction T ℓ A x v) =
      rationalEndAction T ℓ A' (((rationalization S).mapIso i).conj x)
        (rationalSchemeIso ℓ T i v) := by
  let j : Rationalization.of A ≅ Rationalization.of A' := (rationalization S).mapIso i
  have h : x.asHom ≫ j.hom = j.hom ≫ (j.conj x).asHom := by
    simp [Iso.conj_apply_asHom]
  change Rationalization.comp A A A' x.asHom (Rationalization.ofHom i.hom) =
    Rationalization.comp A A' A' (Rationalization.ofHom i.hom) (j.conj x).asHom at h
  have ht := congrArg (fun q => rationalHomMap T ℓ q v) h
  change rationalMap T ℓ i.hom (rationalHomMap T ℓ x.asHom v) =
    rationalHomMap T ℓ (j.conj x).asHom (rationalMap T ℓ i.hom v)
  simpa only [rationalHomMap_comp, LinearMap.comp_apply, rationalHomMap_ofHom] using ht

/-- The Tate range inclusion for a pair of conjugate rational endomorphisms
transports back along the corresponding scheme isomorphisms. -/
theorem linearIntertwiners_le_range_of_conj (i : A ≅ A') (j : B ≅ B') (x : End0 A) (y : End0 B)
    (h : linearIntertwiners (rationalEndAction T ℓ A' (((rationalization S).mapIso i).conj x))
        (rationalEndAction T ℓ B' (((rationalization S).mapIso j).conj y)) ≤
      (extendRationalTateHomMapAt A' B' ℓ T).range) :
    linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) ≤
      (extendRationalTateHomMapAt A B ℓ T).range := by
  let e := rationalSchemeIso ℓ T i
  let f := rationalSchemeIso ℓ T j
  let C : (Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ) ≃ₗ[ℚ_[ℓ]]
      (Rational A' T ℓ →ₗ[ℚ_[ℓ]] Rational B' T ℓ) := LinearEquiv.arrowCongr e f
  intro g hg
  have hCg : C g ∈ linearIntertwiners
      (rationalEndAction T ℓ A' (((rationalization S).mapIso i).conj x))
      (rationalEndAction T ℓ B' (((rationalization S).mapIso j).conj y)) := by
    apply mem_linearIntertwiners_iff.mpr
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    change f (g (e.symm (rationalEndAction T ℓ A' (((rationalization S).mapIso i).conj x) (e v)))) =
      rationalEndAction T ℓ B' (((rationalization S).mapIso j).conj y) (f (g (e.symm (e v))))
    rw [← rationalSchemeIso_conj T ℓ i x v, e.symm_apply_apply, e.symm_apply_apply,
      mem_linearIntertwiners_iff.mp hg, rationalSchemeIso_conj]
  obtain ⟨z, hz⟩ := h hCg
  have he := extendRationalTateHomMapAt_congr_scheme ℓ T i.symm j.symm z
  refine ⟨_, he.symm.trans ?_⟩
  change C.symm (extendRationalTateHomMapAt A' B' ℓ T z) = g
  rw [hz, C.symm_apply_apply]

private theorem endPToEnd0_isoConj (p : ℕ) [Fact p.Prime] (i : A ≅ A') (x : EndP p A) :
    endPToEnd0 p A' (((CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso i).conj x) =
      ((rationalization S).mapIso i).conj (endPToEnd0 p A x) := by
  apply End.ext
  change homPToHom0 p A' A'
      (compP p A' A A' (homToHomP p i.inv) (compP p A A A' x.asHom (homToHomP p i.hom))) =
    comp0 A' A A' (homToHom0 i.inv) (comp0 A A A' (homPToHom0 p A A x.asHom) (homToHom0 i.hom))
  simp only [homPToHom0_compP, homPToHom0_homToHomP]

section FiniteModel

variable {F k : Type} [Field F] [Finite F] [Field k] [Algebra F k] [IsAlgClosure F k]

set_option quotPrecheck false

local notation "geom" B:max =>
  (baseChange (Spec.map (CommRingCat.ofHom (algebraMap F k)))).obj B
local notation "test" => Over.mk (𝟙 (Spec (.of k)))

set_option backward.isDefEq.respectTransparency.types false in
/-- A central genuine power factorization on a finite model gives the
Tate range inclusion for the virtual Frobenius on the original scheme. -/
theorem linearIntertwiners_le_range_of_central_genuine_factor
    (p : ℕ) [Fact p.Prime] (X : AbelianScheme (Spec (.of k)))
    (B : AbelianScheme (Spec (.of F))) (i : X ≅ (geom B))
    (x : EndP p X) (hx : IsUnit (endPToEnd0 p X x))
    (hpF : ringChar F = p) (hℓ : (ℓ : k) ≠ 0)
    (hmodel : HasCentralGenuinePowerFactor (p := p) (k := k) B
      (((CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso i).conj x)) :
    linearIntertwiners (rationalEndAction (test) ℓ X (endPToEnd0 p X x))
        (rationalEndAction (test) ℓ X (endPToEnd0 p X x)) ≤
      (extendRationalTateHomMapAt X X ℓ (test)).range := by
  let xP := (((CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso i).conj x)
  let x₀ := endPToEnd0 p (geom B) xP
  have he : x₀ = ((rationalization (Spec (.of k))).mapIso i).conj (endPToEnd0 p X x) :=
    endPToEnd0_isoConj p i x
  have hx₀ : IsUnit x₀ :=
    he.symm ▸ hx.map ((rationalization (Spec (.of k))).mapIso i).conj.toMonoidHom
  have hpres := hasGenuinePowerInAdjoin_of_central_factor B xP hx₀ hpF hmodel
  have hℓF : (ℓ : F) ≠ 0 := by
    intro hzero
    exact hℓ (by rw [← map_natCast (algebraMap F k), hzero, map_zero])
  let e := rationalTateVirtualFrobeniusCentralizerEquiv (k := k) B ℓ x₀ hℓF hpres
  have hs : Function.Surjective (extendRationalTateIntertwiners x₀ x₀ (test) ℓ) :=
    fun g => by
      obtain ⟨z, hz⟩ := e.surjective g
      exact ⟨z, (rationalTateVirtualFrobeniusCentralizerEquiv_apply B ℓ x₀ hℓF hpres z).symm.trans hz⟩
  have hrange := linearIntertwiners_le_range_of_surjective (test) ℓ x₀ x₀ hs
  apply linearIntertwiners_le_range_of_conj (test) ℓ i i (endPToEnd0 p X x) (endPToEnd0 p X x)
  simpa only [he] using hrange

end FiniteModel

end Langlands.AbelianScheme
