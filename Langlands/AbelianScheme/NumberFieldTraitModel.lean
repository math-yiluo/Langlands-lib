import Langlands.AbelianScheme.NumberFieldAbelianModelStatement
import Langlands.AbelianScheme.BaseChangeCoherence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Models over the localizations of a number field

Given smooth proper number-field models carrying an abelian scheme
(`NumberFieldAbelianModelStatement`), a smooth proper scheme `X` over a number field `K` with an
abelian scheme `A` over it has, for every finite place `v` outside a finite set `S`, a smooth
proper model over the localization `O_(v)` of the integers of `K` at `v`, with generic fibre `X`
(a pullback square), carrying an abelian scheme whose base change to `X` is `A`. The model is the
base change of the model over the `S`-integers along `O_{K,S} ⊆ O_(v)`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain
open Langlands.Global

namespace Langlands.AbelianScheme

variable {K : Type u} [Field K] [NumberField K]

/-- The `S`-integers of `K` lie in the localization at every finite place outside `S`. -/
theorem mem_valuationSubringAtPrime_of_mem_integer {S : Set (FinitePlace K)}
    {v : FinitePlace K} (hv : v ∉ S) {x : K} (hx : x ∈ S.integer K) :
    x ∈ v.valuationSubringAtPrime K := by
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact (Valuation.mem_valuationSubring_iff _ _).2 (hx v hv)

/-- The inclusion of the `S`-integers of `K` into the localization at a place outside `S`. -/
def integerToValuationSubringAtPrime (S : Set (FinitePlace K)) (v : FinitePlace K)
    (hv : v ∉ S) : S.integer K →+* v.valuationSubringAtPrime K :=
  (S.integer K).toSubring.subtype.codRestrict (v.valuationSubringAtPrime K)
    fun x => mem_valuationSubringAtPrime_of_mem_integer hv x.2

/-- The inclusion of the `S`-integers into the localization, followed by the inclusion of the
localization into `K`, is the inclusion of the `S`-integers into `K`. -/
theorem algebraMap_comp_integerToValuationSubringAtPrime (S : Set (FinitePlace K))
    (v : FinitePlace K) (hv : v ∉ S) :
    (algebraMap (v.valuationSubringAtPrime K) K).comp
        (integerToValuationSubringAtPrime S v hv) = (S.integer K).toSubring.subtype :=
  RingHom.ext fun _ => rfl

/-- **Models over the localizations of a number field.** Assume smooth proper number-field
models carrying an abelian scheme exist. Let `X` be a smooth proper scheme over a number field
`K` and `A` an abelian scheme over `X`. There is a finite set `S` of finite places of `K` such
that for every finite place `v ∉ S` there are a smooth proper scheme `f : 𝒳 ⟶ Spec O_(v)` over
the localization `O_(v)` at `v`, a morphism `j : X ⟶ 𝒳` exhibiting `X` as the generic fibre of
`f` (a pullback square over `Spec K ⟶ Spec O_(v)`), and an abelian scheme `B` over `𝒳` whose base
change along `j` is isomorphic to `A`. -/
theorem exists_valuationSubringAtPrime_models (hmodel : NumberFieldAbelianModelStatement.{u})
    (X : Over (Spec (CommRingCat.of K))) [Smooth X.hom] [IsProper X.hom]
    (A : AbelianScheme X.left) :
    ∃ S : Finset (FinitePlace K), ∀ v : FinitePlace K, v ∉ S →
      ∃ (𝒳 : Scheme.{u}) (f : 𝒳 ⟶ Spec (CommRingCat.of (v.valuationSubringAtPrime K)))
        (j : X.left ⟶ 𝒳) (B : AbelianScheme 𝒳),
        Smooth f ∧ IsProper f ∧
        IsPullback j X.hom f (Spec.map (CommRingCat.ofHom
          (algebraMap (v.valuationSubringAtPrime K) K))) ∧
        Nonempty ((baseChange j).obj B ≅ A) := by
  obtain ⟨S, M, e, B, hsm, hpr, ⟨eA⟩⟩ := hmodel K X A
  refine ⟨S, fun v hv => ?_⟩
  let ι := integerToValuationSubringAtPrime (S : Set (FinitePlace K)) v hv
  let σ : Spec (CommRingCat.of K) ⟶
      Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K)) :=
    Spec.map (CommRingCat.ofHom ((S : Set (FinitePlace K)).integer K).toSubring.subtype)
  let η : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (v.valuationSubringAtPrime K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (v.valuationSubringAtPrime K) K))
  let g : Spec (CommRingCat.of (v.valuationSubringAtPrime K)) ⟶
      Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K)) :=
    Spec.map (CommRingCat.ofHom ι)
  have hηg : η ≫ g = σ := by
    simp only [η, g, σ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [algebraMap_comp_integerToValuationSubringAtPrime]
  let e₁ : pullback M.hom σ ≅ X.left := (Over.forget _).mapIso e
  have hX : e₁.inv ≫ pullback.snd M.hom σ = X.hom := Over.w e.inv
  have hj : (e₁.inv ≫ pullback.fst M.hom σ) ≫ M.hom = (X.hom ≫ η) ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hX, Category.assoc, hηg]
  let j : X.left ⟶ pullback M.hom g := pullback.lift _ _ hj
  have hjfst : j ≫ pullback.fst M.hom g = e₁.inv ≫ pullback.fst M.hom σ :=
    pullback.lift_fst _ _ hj
  have hjsnd : j ≫ pullback.snd M.hom g = X.hom ≫ η := pullback.lift_snd _ _ hj
  have hs : IsPullback (e₁.inv ≫ pullback.fst M.hom σ) X.hom M.hom σ := by
    refine (IsPullback.of_hasPullback M.hom σ).of_iso e₁
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, e₁.hom_inv_id_assoc]
    · rw [Iso.refl_hom, Category.comp_id]
      exact (Over.w e.hom).symm
  have hsq : IsPullback j X.hom (pullback.snd M.hom g) η := by
    refine IsPullback.of_right (h₁₂ := pullback.fst M.hom g) (h₂₂ := g) ?_ hjsnd
      (IsPullback.of_hasPullback M.hom g)
    rw [hjfst, hηg]
    exact hs
  refine ⟨pullback M.hom g, pullback.snd M.hom g, j,
    (baseChange (pullback.fst M.hom g)).obj B, inferInstance, inferInstance, hsq, ⟨?_⟩⟩
  refine (baseChangeCompIso _ _ B).symm ≪≫ eqToIso ?_ ≪≫ eA
  rw [hjfst]
  rfl

end Langlands.AbelianScheme
