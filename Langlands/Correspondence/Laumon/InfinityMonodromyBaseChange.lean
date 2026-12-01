import Langlands.Correspondence.Laumon.LaurentConstantExtension
import Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import Langlands.Correspondence.Laumon.InfinityEndLisseProof

/-!
# The local monodromy at `∞` under a finite extension of the constants

For finite fields `k ⊆ k₁`, the local monodromy at `∞` of the pullback `K_{k₁}` of a complex `K`
on the affine line is the restriction of the local monodromy of `K` along `laurentGaloisMap k k₁`
(`nonempty_equiv_infinityMonodromy_baseChange`). The pullback of the sheaf `𝓗ⁿK_{k₁}` to the
punctured trait at `∞` over `k₁` is the pullback of the corresponding sheaf over `k` along the
base change of the end fields, and the field monodromy of such a pullback is a restriction
(`fieldMonodromyEquivRestrict`); the restriction of `laurentSepClosureEquiv k k₁` to the separable
generic closures makes the restrictions to the completions compatible.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Restrict

variable {K K₁ Ω Ω₁ : Type*} [Field K] [Field K₁] [Field Ω] [Field Ω₁] [Algebra K Ω]
  [Algebra K₁ Ω₁] [IsSepClosure K Ω] (j : K →+* K₁) (ι : Ω →+* Ω₁)
  (hι : ∀ a : K, ι (algebraMap K Ω a) = algebraMap K₁ Ω₁ (j a))

/-- The restriction `Gal(Ω₁/K₁) → Gal(Ω/K)` along an embedding `ι : Ω → Ω₁` of separable closures
over `j : K → K₁`: an automorphism of `Ω₁` over `K₁` preserves the image of the normal extension
`Ω/K`. -/
def galoisRestrictAlong : Gal(Ω₁/K₁) →* Gal(Ω/K) :=
  letI : Algebra K K₁ := j.toAlgebra
  letI : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  haveI : IsScalarTower K K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra Ω Ω₁ := ι.toAlgebra
  haveI : IsScalarTower K Ω Ω₁ := IsScalarTower.of_algebraMap_eq fun a => (hι a).symm
  haveI : Normal K Ω := IsGalois.to_normal (self := IsSepClosure.isGalois)
  (AlgEquiv.restrictNormalHom Ω).comp (AlgEquiv.restrictScalarsHom K)

theorem galoisRestrictAlong_apply (τ : Gal(Ω₁/K₁)) (a : Ω) :
    ι (galoisRestrictAlong j ι hι τ a) = τ (ι a) := by
  let _ : Algebra K K₁ := j.toAlgebra
  let _ : Algebra K Ω₁ := ((algebraMap K₁ Ω₁).comp j).toAlgebra
  have _ : IsScalarTower K K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra Ω Ω₁ := ι.toAlgebra
  have _ : IsScalarTower K Ω Ω₁ := IsScalarTower.of_algebraMap_eq fun a => (hι a).symm
  have _ : Normal K Ω := IsGalois.to_normal (self := IsSepClosure.isGalois)
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) Ω a

end Restrict

/-- Restrictions of a representation along two factorizations `ψ₁ ∘ φ₁ = ψ₂ ∘ φ₂` of the same
homomorphism are equivalent, by the identity of the common carrier. -/
def _root_.Langlands.FiniteRepresentation.restrictRestrictCongr {E G H₁ H₂ H : Type*} [Field E]
    [Monoid G] [Monoid H₁] [Monoid H₂] [Monoid H] (A : FiniteRepresentation E G)
    {φ₁ : H →* H₁} {ψ₁ : H₁ →* G} {φ₂ : H →* H₂} {ψ₂ : H₂ →* G}
    (h : ∀ x, ψ₁ (φ₁ x) = ψ₂ (φ₂ x)) :
    FiniteRepresentation.Equiv ((A.restrict ψ₁).restrict φ₁) ((A.restrict ψ₂).restrict φ₂) :=
  Representation.Equiv.mk (LinearEquiv.refl _ _) fun x => LinearMap.ext fun v =>
    congrArg (fun g => A.representation g v) (h x)

section EndClosure

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]

attribute [local instance] laurentSeriesAlgebra

theorem laurentSepClosureEquiv_algebraMap_endField (a : endField k) :
    laurentSepClosureEquiv k k₁
        (algebraMap (endField k) (SeparableClosure (LaurentSeries k)) a) =
      algebraMap (endField k₁) (SeparableClosure (LaurentSeries k₁)) (endFieldMap k k₁ a) :=
  laurentSepClosureEquiv_algebraMap k k₁ a

/-- `laurentSepClosureEquiv k k₁` carries the separable generic closure over `k` into the
separable generic closure over `k₁`: an element separable over `endField k` is sent to a root of
the image of its minimal polynomial, which is separable over `endField k₁`. -/
theorem laurentSepClosureEquiv_mem_endGenericClosure (x : endGenericClosure k) :
    laurentSepClosureEquiv k k₁ x ∈ endGenericClosure k₁ := by
  have hx : (minpoly (endField k) (x : SeparableClosure (LaurentSeries k))).Separable :=
    mem_separableClosure_iff.mp x.2
  rw [mem_separableClosure_iff]
  let f : SeparableClosure (LaurentSeries k) →+* SeparableClosure (LaurentSeries k₁) :=
    (laurentSepClosureEquiv k k₁).toAlgHom.toRingHom
  have hcomp : (algebraMap (endField k₁) (SeparableClosure (LaurentSeries k₁))).comp
      (endFieldMap k k₁) = f.comp (algebraMap (endField k) (SeparableClosure (LaurentSeries k))) :=
    RingHom.ext fun a => (laurentSepClosureEquiv_algebraMap_endField k k₁ a).symm
  have hroot : aeval (f x)
      ((minpoly (endField k) (x : SeparableClosure (LaurentSeries k))).map
        (endFieldMap k k₁)) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map hx).of_dvd (minpoly.dvd _ _ hroot)

/-- The embedding of separable generic closures given by `laurentSepClosureEquiv k k₁`. -/
def laurentEndClosureMap : endGenericClosure k →+* endGenericClosure k₁ :=
  (((laurentSepClosureEquiv k k₁).toAlgHom.toRingHom).comp
    (endGenericClosure k).val.toRingHom).codRestrict (endGenericClosure k₁)
    (laurentSepClosureEquiv_mem_endGenericClosure k k₁)

@[simp]
theorem coe_laurentEndClosureMap (x : endGenericClosure k) :
    (laurentEndClosureMap k k₁ x : SeparableClosure (LaurentSeries k₁)) =
      laurentSepClosureEquiv k k₁ x :=
  rfl

theorem laurentEndClosureMap_algebraMap (a : endField k) :
    laurentEndClosureMap k k₁ (algebraMap (endField k) (endGenericClosure k) a) =
      algebraMap (endField k₁) (endGenericClosure k₁) (endFieldMap k k₁ a) :=
  Subtype.ext (laurentSepClosureEquiv_algebraMap_endField k k₁ a)

/-- The restriction of automorphisms of the separable generic closure over `k₁` along
`laurentEndClosureMap k k₁`. -/
abbrev laurentEndGaloisRestrict :
    Gal(endGenericClosure k₁/endField k₁) →* Gal(endGenericClosure k/endField k) :=
  galoisRestrictAlong (endFieldMap k k₁) (laurentEndClosureMap k k₁)
    (laurentEndClosureMap_algebraMap k k₁)

omit [Fintype k] in
theorem coe_completionRestriction_apply
    (σ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)) (x : endGenericClosure k) :
    (completionRestriction k σ x : SeparableClosure (LaurentSeries k)) = σ x :=
  AlgEquiv.restrictNormalHom_apply (endGenericClosure k) _ x

/-- **Compatibility of the restrictions.** Restricting along `laurentGaloisMap k k₁` and then to
the separable generic closure over `k` is restricting to the separable generic closure over
`k₁` and then along `laurentEndClosureMap k k₁`. -/
theorem laurentEndGaloisRestrict_completionRestriction
    (σ : Gal(SeparableClosure (LaurentSeries k₁)/LaurentSeries k₁)) :
    laurentEndGaloisRestrict k k₁ (completionRestriction k₁ σ) =
      completionRestriction k (laurentGaloisMap k k₁ σ) := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  have h := galoisRestrictAlong_apply (endFieldMap k k₁) (laurentEndClosureMap k k₁)
    (laurentEndClosureMap_algebraMap k k₁) (completionRestriction k₁ σ) x
  apply (laurentSepClosureEquiv k k₁).injective
  rw [← coe_laurentEndClosureMap, h, coe_completionRestriction_apply, coe_laurentEndClosureMap,
    coe_completionRestriction_apply, laurentSepClosureEquiv_laurentGaloisMap]

end EndClosure

section Monodromy

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] (k₁ : Type u) [Field k₁]
  [Fintype k₁] [Algebra k k₁]

/-- The base change map `A_{k₁} → A` of the affine line, as a morphism of schemes over `k`. -/
abbrev fourierLineBaseChangeOver : restrictBase k k₁ (fourierLine k₁) ⟶ fourierLine k :=
  Over.homMk (fourierLineBaseChange k k₁) (AffineSpace.map_over _)

omit [Fintype k] [Fintype k₁] in
/-- **The punctured end traits and the base change of the line.** The square formed by the
punctured end traits at `e` over `k` and over `k₁`, the base change of the end fields and the base
change of the affine line commutes. -/
theorem puncturedEndToLine_comp_fourierLineBaseChange (e : FourierEnd) :
    puncturedEndToLine k₁ e ≫ fourierLineBaseChange k k₁ =
      Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) ≫ puncturedEndToLine k e := by
  have h₁ : puncturedEndToLine k₁ e = puncturedEndToGm k₁ e ≫ (gmOpen k₁).ι := by
    rw [puncturedEndToGm, IsOpenImmersion.lift_fac]
  have h : puncturedEndToLine k e = puncturedEndToGm k e ≫ (gmOpen k).ι := by
    rw [puncturedEndToGm, IsOpenImmersion.lift_fac]
  have key : puncturedEndToLine k₁ e ≫ lineBaseChange k k₁ =
      Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) ≫ puncturedEndToLine k e := by
    rw [h₁, h, Category.assoc, ← gmBaseChange_ι, ← Category.assoc,
      puncturedEndToGm_comp_gmBaseChange, Category.assoc]
  exact key

variable [Fact (ringChar k ≠ ℓ)]

/-- The pullback to the punctured trait at `∞` over `k₁` of the `n`-th cohomology sheaf of the
pullback `K_{k₁}` of `K` is the pullback along the base change of the end fields of the
corresponding sheaf over `k`. -/
def infinityEndSheafBaseChangeIso
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    infinityEndSheaf k₁ ℓ (fourierBaseChange k ℓ k₁ K) n ≅
      (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))^*ᵃ[ℓ].obj (infinityEndSheaf k ℓ K n) :=
  letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  (puncturedEndToLine k₁ .infinity)^*ᵃ[ℓ].mapIso
      (curveCohomologySheafUpperStarIso ℓ (fourierLineBaseChangeOver k k₁) K n).symm ≪≫
    (ProEtale.adicUpperStarCompIso ℓ
      (puncturedEndToLine_comp_fourierLineBaseChange k k₁ .infinity)).app _

/-- The pullback `infinityEndSheaf k ℓ K n` of the `n`-th cohomology sheaf of `K` to the punctured
trait at `∞`, as a lisse sheaf (`infinityEndLisse`). -/
abbrev infinityEndLisseSheaf (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) : ProEtale.LisseSheaf ℓ (Spec (.of (endField k))) :=
  ⟨infinityEndSheaf k ℓ K n, infinityEndLisse k ℓ K n⟩

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The local monodromy at `∞` of a lisse pullback is its field monodromy restricted along
`completionRestriction k`. -/
theorem infinityMonodromy_eq_of_isAdicLisseSheaf
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (h : IsAdicLisseSheaf (infinityEndSheaf k ℓ K n)) :
    infinityMonodromy k ℓ K n =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) ⟨_, h⟩).restrict
        (completionRestriction k) :=
  dite_eq_left h

/-- The pullback of the lisse sheaf at `∞` along a finite extension of the constants. -/
def infinityEndLisseSheafBaseChangeIso [Fact (ringChar k₁ ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    infinityEndLisseSheaf k₁ ℓ (fourierBaseChange k ℓ k₁ K) n ≅
      (infinityEndLisseSheaf k ℓ K n).upperStar ℓ
        (Spec.map (CommRingCat.ofHom (endFieldMap k k₁))) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso (infinityEndSheafBaseChangeIso k ℓ k₁ K n)

/-- The field monodromy of the pullback of a lisse sheaf on the punctured trait at `∞` along the
base change of the end fields, restricted along `completionRestriction k₁`, is the field
monodromy restricted along `completionRestriction k` and then along `laurentGaloisMap k k₁`. -/
def fieldMonodromyEquivLaurentRestrict (G : ProEtale.LisseSheaf ℓ (Spec (.of (endField k)))) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation ℓ (endField k₁) (endGenericClosure k₁)
        (G.upperStar ℓ (Spec.map (CommRingCat.ofHom (endFieldMap k k₁))))).restrict
          (completionRestriction k₁))
      (((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G).restrict
        (completionRestriction k)).restrict (laurentGaloisMap k k₁)) :=
  (FiniteRepresentation.Equiv.restrict (completionRestriction k₁)
    (fieldMonodromyEquivRestrict ℓ (endFieldMap k k₁) (laurentEndClosureMap k k₁)
      (laurentEndClosureMap_algebraMap k k₁) (laurentEndGaloisRestrict k k₁)
      (galoisRestrictAlong_apply _ _ (laurentEndClosureMap_algebraMap k k₁)) G).symm).trans
    (FiniteRepresentation.restrictRestrictCongr _
      (laurentEndGaloisRestrict_completionRestriction k k₁))

/-- **The local monodromy at `∞` under a finite extension of the constants.** The local monodromy
at `∞` of the pullback `K_{k₁}` of `K` to the line over `k₁` is the restriction of the local
monodromy of `K` along `laurentGaloisMap k k₁`. -/
theorem nonempty_equiv_infinityMonodromy_baseChange
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    Nonempty (FiniteRepresentation.Equiv (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n)
      ((infinityMonodromy k ℓ K n).restrict (laurentGaloisMap k k₁))) := by
  have : Fact (ringChar k₁ ≠ ℓ) := ⟨by rw [← Algebra.ringChar_eq k k₁]; exact Fact.out⟩
  rw [infinityMonodromy_eq_of_isAdicLisseSheaf k ℓ K n (infinityEndLisse k ℓ K n),
    infinityMonodromy_eq_of_isAdicLisseSheaf k₁ ℓ _ n (infinityEndLisse k₁ ℓ _ n)]
  exact ⟨(FiniteRepresentation.Equiv.restrict (completionRestriction k₁)
    (FiniteRepresentation.equivOfIso
      ((fieldMonodromyFunctor ℓ (endField k₁) (endGenericClosure k₁)).mapIso
        (infinityEndLisseSheafBaseChangeIso k ℓ k₁ K n)))).trans
    (fieldMonodromyEquivLaurentRestrict k ℓ k₁ _)⟩

end Monodromy

end Langlands.Henniart.Laumon
