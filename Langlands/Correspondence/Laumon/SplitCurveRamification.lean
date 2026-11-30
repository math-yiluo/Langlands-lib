import Langlands.Correspondence.Laumon.CurveSemilocalRing
import Langlands.CommutativeAlgebra.SplitEmbeddingsRamificationIndex

/-!
# Ramification index one for points of curve covers

Let `f : Y ⟶ X` be a finite generically separable morphism of smooth curves over a field `κ` and
`y` a closed point of `Y`.

* `ramificationIndex_eq_one_of_forall_algHom_mem_range`: suppose a local homomorphism
  `φ : 𝒪_{X,f(y)} → H` to a discrete valuation ring `H` with fraction field `F`, embedded in an
  algebraically closed field `Ω`, sends a uniformizer to a uniformizer, and that for every
  `κ(X)`-algebra structure on `Ω` extending `𝒪_{X,f(y)} → H → F → Ω` every `κ(X)`-embedding of
  `κ(Y)` into `Ω` takes values in `F`. Then `f` has ramification index `1` at `y`
  (`Langlands.CommutativeAlgebra.ramificationIdx_eq_one_of_forall_algHom_mem_range` for the prime
  `curvePrime f y`, through `ramificationIndex_eq_ramificationIdx`).
* `ramificationIndex_eq_one_of_map_maximalIdeal_eq`: if `𝔪_{f(y)} 𝒪_{Y,y} = 𝔪_y`, `f` has
  ramification index `1` at `y`.
-/

noncomputable section

universe u

open AlgebraicGeometry IsLocalRing

namespace Langlands.Henniart.Laumon

attribute [local instance] curveStalkFunctionFieldAlgebra

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}} [X.Over (Spec (.of κ))]
  [Y.Over (Spec (.of κ))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of κ))] [IsIntegral X]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))] [IsIntegral Y]
  (f : Y ⟶ X) [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
  (hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.functionField Y.functionField)
  (y : Y) (hy : IsClosed {y}) [IsLocallyNoetherian Y]

/-- A local homomorphism from a discrete valuation ring to a domain is injective unless it kills
the maximal ideal. -/
theorem injective_of_not_map_maximalIdeal_le {A H : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing H] [IsDomain H] [IsLocalRing H] (φ : A →+* H)
    (hφ : ¬ (maximalIdeal A).map φ ≤ maximalIdeal H ^ 2) : Function.Injective φ := by
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  by_contra hninj
  have hne : RingHom.ker φ ≠ ⊥ := fun h ↦ hninj ((RingHom.injective_iff_ker_eq_bot φ).mpr h)
  have hmax : (RingHom.ker φ).IsMaximal := IsPrime.to_maximal_ideal hne
  have heq : RingHom.ker φ = maximalIdeal A := IsLocalRing.eq_maximalIdeal hmax
  apply hφ
  rw [← heq, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
  exact zero_mem _

/-- An element `c` of the fraction field `F` of an integrally closed domain `H` whose image under
an injective `ιF : F → Ω` is a root of a monic polynomial over `R`, mapped to `Ω` through a ring
map `R → H`, lies in `H`. -/
theorem exists_algebraMap_eq_of_eval₂_eq_zero {R H F Ω : Type*} [CommRing R] [CommRing H]
    [IsDomain H] [IsIntegrallyClosed H] [Field F] [Algebra H F] [IsFractionRing H F] [Field Ω]
    (φ : R →+* H) (ιF : F →+* Ω) (c : F) {p : Polynomial R} (hp : p.Monic)
    (hz : p.eval₂ (ιF.comp ((algebraMap H F).comp φ)) (ιF c) = 0) :
    ∃ h : H, algebraMap H F h = c := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨p.map φ, hp.map φ, ?_⟩
  apply ιF.injective
  rw [map_zero, ← hz, Polynomial.eval₂_map, Polynomial.hom_eval₂]

include κ hsep hy in
/-- **Ramification index `1` from split embeddings.** Let `H` be a discrete valuation ring with
fraction field `F` embedded in an algebraically closed field `Ω` by `ιF`, and let
`φ : 𝒪_{X,x} → H`, `x = f(y)`, be a local homomorphism mapping the maximal ideal outside
`𝔪_H ^ 2`. Suppose that for every `κ(X)`-algebra structure on `Ω` extending
`𝒪_{X,x} → H → F → Ω`, every `κ(X)`-embedding of `κ(Y)` into `Ω` takes values in `ιF(F)`.
Then `f` has ramification index `1` at `y`. -/
theorem ramificationIndex_eq_one_of_forall_algHom_mem_range {Ω H F : Type u} [Field Ω]
    [IsAlgClosed Ω] [CommRing H] [IsDomain H] [IsDiscreteValuationRing H] [Field F] [Algebra H F]
    [IsFractionRing H F] (ιF : F →+* Ω) {x : X} (hx : f y = x) (φ : X.presheaf.stalk x →+* H)
    [IsLocalHom φ] (hφ2 : ¬ (maximalIdeal (X.presheaf.stalk x)).map φ ≤ maximalIdeal H ^ 2)
    (hsplit : ∀ _alg : Algebra X.functionField Ω,
      (∀ a, algebraMap X.functionField Ω (algebraMap (X.presheaf.stalk x) X.functionField a) =
        ιF (algebraMap H F (φ a))) →
      letI := (f.functionFieldMap hgen).hom.toAlgebra
      ∀ τ : Y.functionField →ₐ[X.functionField] Ω, ∀ b, τ b ∈ ιF.range) :
    f.ramificationIndex y = 1 := by
  subst hx
  have := isDiscreteValuationRing_stalk_apply κ f y hy
  let ι := ιF.comp (algebraMap H F)
  have hι : Function.Injective ι := ιF.injective.comp (IsFractionRing.injective H F)
  have hinj : Function.Injective (ι.comp φ) :=
    hι.comp (injective_of_not_map_maximalIdeal_le φ hφ2)
  let := (f.functionFieldMap hgen).hom.toAlgebra
  let alg := (IsFractionRing.lift hinj : X.functionField →+* Ω).toAlgebra
  have hcompat : ∀ a, algebraMap X.functionField Ω (algebraMap (X.presheaf.stalk (f y))
      X.functionField a) = ι (φ a) := fun a ↦ IsFractionRing.lift_algebraMap hinj a
  have := isScalarTower_functionField f hgen y
  have : FiniteDimensional X.functionField Y.functionField := f.finiteDimensional_functionField hgen
  have : Algebra.IsSeparable X.functionField Y.functionField := hsep
  have := (isMaximal_curvePrime κ f hgen hsep y hy).isPrime
  have := curvePrime_liesOver κ f y
  have hsplitH : ∀ τ : Y.functionField →ₐ[X.functionField] Ω, ∀ b ∈ curveSemilocalRing f y,
      τ b ∈ ι.range := by
    intro τ b hb
    obtain ⟨c, hc⟩ := hsplit alg hcompat τ b
    obtain ⟨p, hp, hpb⟩ := hb
    have hcomp : τ.toRingHom.comp (algebraMap (X.presheaf.stalk (f y)) Y.functionField) =
        ιF.comp ((algebraMap H F).comp φ) := by
      ext a
      change τ (algebraMap _ Y.functionField a) = ι (φ a)
      rw [IsScalarTower.algebraMap_apply _ X.functionField, τ.commutes, hcompat]
    obtain ⟨h, rfl⟩ := exists_algebraMap_eq_of_eval₂_eq_zero φ ιF c hp (by
      rw [← hcomp, hc]
      have := Polynomial.hom_eval₂ p (algebraMap (X.presheaf.stalk (f y)) Y.functionField)
        (τ : Y.functionField →+* Ω) b
      rw [hpb, map_zero] at this
      exact this.symm)
    exact ⟨h, hc⟩
  have h := Langlands.CommutativeAlgebra.ramificationIdx_eq_one_of_forall_algHom_mem_range
    (K := X.functionField) (L := Y.functionField) ι hι φ
    (fun a ↦ (hcompat a).symm) hφ2 hsplitH (curvePrime f y)
  rw [ramificationIndex_eq_ramificationIdx κ f hgen hsep y hy, h]
  rfl

include κ hy in
/-- **Ramification index `1` where the maximal ideal generates.** If the maximal ideal of
`𝒪_{X,f(y)}` generates the maximal ideal of `𝒪_{Y,y}` (for instance where `f` is étale), then
`f` has ramification index `1` at the closed point `y`: the image of a uniformizer is a
uniformizer. -/
theorem ramificationIndex_eq_one_of_map_maximalIdeal_eq
    (h : (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y)) :
    f.ramificationIndex y = 1 := by
  have := isDiscreteValuationRing_stalk κ hy
  have := isDiscreteValuationRing_stalk_apply κ f y hy
  have hcoh : Order.coheight y = 1 := Scheme.coheight_eq_one_of_isClosed (Y ↘ Spec (.of κ)) hy
  have hex : ∃ t, maximalIdeal (X.presheaf.stalk (f y)) = Ideal.span {t} :=
    ⟨_, ((IsPrincipalIdealRing.principal (maximalIdeal _)).span_singleton_generator).symm⟩
  set t := Classical.epsilon fun t ↦ maximalIdeal (X.presheaf.stalk (f y)) = Ideal.span {t}
    with ht_def
  have ht : maximalIdeal (X.presheaf.stalk (f y)) = Ideal.span {t} := Classical.epsilon_spec hex
  have hspan : maximalIdeal (Y.presheaf.stalk y) = Ideal.span {(f.stalkMap y).hom t} := by
    rw [← h, ht, Ideal.map_span, Set.image_singleton]
  have hirr : Irreducible ((f.stalkMap y).hom t) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hspan
  rw [Scheme.Hom.ramificationIndex, ← ht_def]
  change Y.ord (algebraMap (Y.presheaf.stalk y) Y.functionField ((f.stalkMap y).hom t)) y = _
  rw [Scheme.ord_algebraMap_stalk hcoh hirr.ne_zero, Ring.ord_eq_addVal,
    IsDiscreteValuationRing.addVal_uniformizer hirr]
  rfl

end Langlands.Henniart.Laumon
