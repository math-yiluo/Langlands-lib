import Langlands.Correspondence.Laumon.TraitEndChartTransport
import Langlands.Correspondence.Laumon.LocalFourierKernelNegation
import Langlands.Correspondence.Laumon.TraitEndRingBijective
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.VanishingCyclesMapsProof
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof

/-!
# Simultaneous negation of both coordinates: the proof

The theorem `localFourierReflection` proves `LocalFourierReflectionStatement`: the local Fourier
transforms commute with the reflection `a : π ↦ −π` of Laumon (1987), printed p. 163, applied to
both coordinates. This compatibility follows from the three phase kernels of (2.4.1)–(2.4.2.3),
printed pp. 162–163, whose coordinates `t/t'`, `t'/t`, `1/(tt')` are invariant under
`(t, t') ↦ (−t, −t')`, with the kernel `Lψ(xx')` invariant under `(x, x') ↦ (−x, −x')`. It is not
Laumon's (2.5.6), printed p. 169, which is the inversion `a^* F_rev(F(V))(1) ≅ V` (for example
`a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V`), where the reverse transform `F_rev` exchanges the roles of the
traits `T` and `T'` and reverses the phase. The system of maps on the
vanishing cycles of the chart `T ×_k T' → T'` is the one transported from the functorial cones of
specialization with the arithmetic action (`chartConeSystem`), completed by the comparison with the
algebraic generic fibre (`exists_isSystem_chartConeSystem`). The natural identification of the
kernels is `nonempty_localFourierKernel_negIso`. The extensions `νs`, `νK`, `νΩ` and `τ` of `ν` are
bijective (`bijective_strict_of_compatible`, `bijective_unramified_of_compatible`,
`bijective_genericClosure_of_compatible`, `bijective_residue_of_compatible`), so the induced
endomorphisms of the strict chart and of its geometric generic fibre are isomorphisms, and
`isChartTraitTransport_of_cone` gives the transport of the vanishing-cycles stalks.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section System

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- **The system of maps transported from the cones of specialization.** For a chart over the
end trait, there is a system of maps on the chosen vanishing cycles whose maps `Φ(v)` and whose
arithmetic action are transported from the functorial cones of specialization
`chartSpecializationCone` and the third components of the action triangles. -/
theorem exists_isSystem_chartConeSystem :
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f, S.IsSystem ∧
      (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        {K K' : DerivedCategory (CategoryTheory.Mod
          (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
            (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))} (v : K ⟶ K'),
        S.map Λ v = (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale.{u}).transportMap
          (chartVanishingTriangle_distinguished Λ f) v) ∧
      ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X))) (σ : Gal(endGenericClosure k/endField k))
        (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
        S.act Λ B σ hσ =
          (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale.{u}).transportHom
            (chartVanishingTriangle_distinguished Λ f)
            (chartSpecializationCone Λ f strictTraitGenericPointsWeaklyEtale.{u})
            (chartVanishingTriangle_distinguished Λ f) L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
            (chartActTriangle Λ f strictTraitGenericPointsWeaklyEtale.{u} B σ hσ).hom₃ := by
  let h := strictTraitGenericPointsWeaklyEtale.{u}
  let C := chartConeSystem (ι := endStrictRingHom k) f h
    (fun a _ K => chartConeCoefficient f h a K)
  have hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ (endStrictRingHom k) f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (chartSpecialization_comp_nearbyGenericFibreComparison Λ f K)
  let S : VanishingCyclesMaps (endStrictRingHom k) f :=
    { map := C.toMaps.map
      act := C.toMaps.act
      coeff := C.toMaps.coeff
      generic := fun Λ _ _ K => (Classical.choose (hθ Λ K)).hom₃ }
  have hF : S.IsFunctorial := C.toMaps_isFunctorial
  have hE : S.IsEquivariant := C.toMaps_isEquivariant (chartConeSystem_isEquivariant f h _)
  have hC : S.IsCoefficientCompatible :=
    C.toMaps_isCoefficientCompatible (chartConeSystem_isCoefficientCompatible f h)
  exact ⟨S, ⟨hF, hE, hC, VanishingCyclesMaps.isGenericCompatible_of
    nearbyGenericFibreComparison_spec S hF hE hC
    (fun Λ _ _ K => ⟨Classical.choose (hθ Λ K), (Classical.choose_spec (hθ Λ K)).1,
      (Classical.choose_spec (hθ Λ K)).2, rfl⟩)⟩, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

end System

/-- **Simultaneous negation of both coordinates**: compatibility of the local Fourier transforms
with the reflection `a` of Laumon (1987), printed p. 163, a consequence of the invariance of the
three phase kernels of (2.4.1)–(2.4.2.3) under `(t, t') ↦ (−t, −t')`. Here `k` is finite, `ℓ` is a
prime different from its characteristic, `ν` is an automorphism of the end ring fixing the
constants with `ν t = −t`, and `νF`, `νs`, `νK`, `νΩ`, `τ` are its given compatible extensions. -/
theorem localFourierReflection : LocalFourierReflectionStatement.{u} := by
  intro k _ _ ℓ _ _ ψ ν hνc hνt νF hνF νs νK νΩ τ hs hK hΩ hτ hF
  obtain ⟨S, hS, hmap, hact⟩ := exists_isSystem_chartConeSystem (localFourierChart k)
  refine ⟨⟨S, hS⟩, fun φ => ?_⟩
  obtain ⟨κ⟩ := nonempty_localFourierKernel_negIso ℓ ψ ν.toRingHom hνc hνt ν.bijective
    νF.toRingHom hνF νF.bijective φ
  refine ⟨κ, ?_⟩
  have hνs := bijective_strict_of_compatible ν hνc νF hνF νs νK νΩ hK hΩ hF
  have hνK := bijective_unramified_of_compatible ν hνc νF hνF νK νΩ hΩ hF
  have hνΩ := bijective_genericClosure_of_compatible νF νK νΩ hΩ hF
  have hτb := bijective_residue_of_compatible ν hνc νF hνF νs νK νΩ τ hs hK hΩ hτ hF hνt
  have := isIso_localFourierProductMap k ν.toRingHom hνc ν.bijective
  have hT : @IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) (localFourierChart k)).total
      (traitNearbyModel (endStrictRingHom k) (localFourierChart k)).total
      (traitEndStrictChart ν.toRingHom νs hs (localFourierChart k)
        (localFourierProductMap k ν.toRingHom hνc) (localFourierProductMap_chart k ν.toRingHom hνc)) :=
    isIso_traitEndStrictChart ν.toRingHom νs hs (localFourierChart k)
      (localFourierProductMap k ν.toRingHom hνc) (localFourierProductMap_chart k ν.toRingHom hνc)
      ν.bijective hνs
  have hG : @IsIso Scheme _ (traitNearbyModel (endStrictRingHom k) (localFourierChart k)).generic
      (traitNearbyModel (endStrictRingHom k) (localFourierChart k)).generic
      (traitEndGeometricGeneric ν.toRingHom νs νK νΩ hs hK hΩ (localFourierChart k)
        (localFourierProductMap k ν.toRingHom hνc) (localFourierProductMap_chart k ν.toRingHom hνc)) :=
    isIso_traitEndGeometricGeneric ν.toRingHom νs νK νΩ hs hK hΩ (localFourierChart k)
      (localFourierProductMap k ν.toRingHom hνc) (localFourierProductMap_chart k ν.toRingHom hνc)
      ν.bijective hνs hνK hνΩ
  exact isChartTraitTransport_of_cone ν.toRingHom νs νK νΩ τ hs hK hΩ hτ (localFourierChart k)
    (localFourierProductMap k ν.toRingHom hνc) (localFourierProductMap_chart k ν.toRingHom hνc)
    (Profinite.padicAlgClRingObj ℓ) strictTraitGenericPointsWeaklyEtale.{u} hτb S hS.1
    (hmap (Profinite.padicAlgClRingObj ℓ)) (hact (Profinite.padicAlgClRingObj ℓ)) _ _
    (fun V => κ.app (localFourierInput ℓ V))

end Langlands.Henniart.Laumon
