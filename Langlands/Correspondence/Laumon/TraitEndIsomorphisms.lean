import Langlands.Correspondence.Laumon.LocalFourierBaseChange

/-!
# Invertibility of the maps induced by an automorphism of the end trait

For a chart endomorphism `g` lying over `Spec ν` and bijective compatible extensions `νs`, `νK`,
`νΩ`, `τ` of `ν`, the induced endomorphisms of the strict chart, its special fibre, its generic
fibre over `K^nr` and its geometric generic fibre are isomorphisms when `g` is, and the pullback
exchange of nearby cycles along the induced endomorphism of the nearby-cycles model is an
isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The spectrum of a bijective ring homomorphism is an isomorphism. -/
theorem isIso_spec_map_ofHom_of_bijective {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Bijective φ) : IsIso (Spec.map (CommRingCat.ofHom φ)) := by
  have : IsIso (CommRingCat.ofHom φ) := (RingEquiv.ofBijective φ hφ).toCommRingCatIso.isIso_hom
  infer_instance

section Reflection

variable {k : Type u} [Field k] (ν : endRing k →+* endRing k)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (g : X ⟶ X)
  (hg : g ≫ f = f ≫ Spec.map (CommRingCat.ofHom ν))

/-- The endomorphism `g × Spec νs` of the strict chart is an isomorphism. -/
theorem isIso_traitEndStrictChart [IsIso g] (hν : Function.Bijective ν)
    (hνs : Function.Bijective νs) : IsIso (traitEndStrictChart ν νs hs f g hg) := by
  have := isIso_spec_map_ofHom_of_bijective ν hν
  have := isIso_spec_map_ofHom_of_bijective νs hνs
  unfold traitEndStrictChart
  infer_instance

/-- The induced endomorphism of the strict special fibre is an isomorphism. -/
theorem isIso_traitEndSpecial [IsIso g] (hν : Function.Bijective ν)
    (hνs : Function.Bijective νs) (hτb : Function.Bijective τ) :
    IsIso (traitEndSpecial ν νs τ hs hτ f g hg) := by
  have := isIso_traitEndStrictChart ν νs hs f g hg hν hνs
  have := isIso_spec_map_ofHom_of_bijective νs hνs
  have := isIso_spec_map_ofHom_of_bijective τ hτb
  unfold traitEndSpecial
  apply pullback.map_isIso

/-- The induced endomorphism of the generic fibre over `K^nr` is an isomorphism. -/
theorem isIso_traitEndGeneric [IsIso g] (hν : Function.Bijective ν)
    (hνs : Function.Bijective νs) (hνK : Function.Bijective νK) :
    IsIso (traitEndGeneric ν νs νK hs hK f g hg) := by
  have := isIso_traitEndStrictChart ν νs hs f g hg hν hνs
  have := isIso_spec_map_ofHom_of_bijective νs hνs
  have := isIso_spec_map_ofHom_of_bijective νK hνK
  unfold traitEndGeneric
  apply pullback.map_isIso

/-- The induced endomorphism of the geometric generic fibre is an isomorphism. -/
theorem isIso_traitEndGeometricGeneric [IsIso g] (hν : Function.Bijective ν)
    (hνs : Function.Bijective νs) (hνK : Function.Bijective νK) (hνΩ : Function.Bijective νΩ) :
    IsIso (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg) := by
  have := isIso_traitEndGeneric ν νs νK hs hK f g hg hν hνs hνK
  have := isIso_spec_map_ofHom_of_bijective νK hνK
  have := isIso_spec_map_ofHom_of_bijective νΩ hνΩ
  unfold traitEndGeometricGeneric
  apply pullback.map_isIso

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The pullback exchange of nearby cycles along the endomorphism of the nearby-cycles model
induced by an automorphism is an isomorphism: the model endomorphism is an isomorphism of total
spaces and of geometric generic fibres, so its square of generic fibres is cartesian. -/
theorem isIso_traitEndModelHom_pullbackExchange [IsIso g] (hν : Function.Bijective ν)
    (hνs : Function.Bijective νs) (hνK : Function.Bijective νK) (hνΩ : Function.Bijective νΩ) :
    IsIso ((traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).pullbackExchange Λ) := by
  have := isIso_traitEndStrictChart ν νs hs f g hg hν hνs
  have := isIso_traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg hν hνs hνK hνΩ
  have hT : IsIso (traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).total :=
    inferInstanceAs (IsIso (traitEndStrictChart ν νs hs f g hg))
  have hG : IsIso (traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).generic :=
    inferInstanceAs (IsIso (traitEndGeometricGeneric ν νs νK νΩ hs hK hΩ f g hg))
  exact NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isOpenImmersion Λ _
    (IsPullback.of_horiz_isIso ⟨(traitEndModelHom ν νs νK νΩ τ hs hK hΩ hτ f g hg).comm_j⟩)

end Reflection

section Negation

variable (k : Type u) [Field k]

/-- The automorphism `ν × ν` of the product of the two end traits is an isomorphism when `ν` is
bijective. -/
theorem isIso_localFourierProductMap (ν : endRing k →+* endRing k)
    (hν : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c) (hb : Function.Bijective ν) :
    IsIso (localFourierProductMap k ν hν) := by
  have := isIso_spec_map_ofHom_of_bijective ν hb
  unfold localFourierProductMap
  infer_instance

end Negation

end Langlands.Henniart.Laumon
