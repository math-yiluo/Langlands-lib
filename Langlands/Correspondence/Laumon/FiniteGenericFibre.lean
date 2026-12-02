import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.Curve.DivisorPullback
import WeilConjectures.AlgebraicGeometry.Morphisms.WeaklyEtale
import WeilConjectures.SixFunctors.ProEtale.Adic.BaseChange

/-!
# The generic fibre of a finite morphism of integral schemes

Let `f : Y → X` be a finite morphism of integral schemes mapping the generic point of `Y` to the
generic point of `X`. Its fibre over the generic point `Spec K(X) → X` is `Spec K(Y)`: the square

```
Spec K(Y) ──Spec(f^♯)──> Spec K(X)
    │                        │
    η_Y                      η_X
    v                        v
    Y ─────────f───────────> X
```

is cartesian (`isPullback_specMap_functionFieldMap`). Over an affine open `W = Spec A` of `X`
containing the generic point, `f⁻¹ W = Spec B` with `B` finite over `A`, and `B ⊗_A K(A)` is the
localization of `B` at the nonzero elements of `A`, which is the fraction field of `B` because
every nonzero element of `B` divides a nonzero element of `A` (`B` is integral over `A`). The
morphisms `Spec K(X) → X` from the stalks at generic points are weakly étale
(`weaklyEtale_fromSpecStalk_genericPoint`), so weakly étale base change for `ℓ`-adic sheaves
identifies the pullback to `Spec K(X)` of a direct image `f_* G` with the direct image along
`Spec K(Y) → Spec K(X)` of the pullback of `G` to `Spec K(Y)`
(`genericFibreLowerStarIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

/-- The morphism from the spectrum of the function field of an integral scheme is weakly
étale: over an affine open `W`, it is the spectrum of the localization `Γ(X, W) → K(X)`
followed by an open immersion. -/
theorem weaklyEtale_fromSpecStalk_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    WeaklyEtale (X.fromSpecStalk (genericPoint X)) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have : Nonempty W := ⟨⟨_, hηW⟩⟩
  rw [← hW.fromSpecStalk_eq_fromSpecStalk hηW, IsAffineOpen.fromSpecStalk]
  have := functionField_isFractionRing_of_isAffineOpen X W hW
  have : Algebra.WeaklyEtale Γ(X, W) X.functionField :=
    Algebra.WeaklyEtale.of_isLocalization Γ(X, W) (nonZeroDivisors Γ(X, W)) X.functionField
  have : WeaklyEtale (Spec.map (X.presheaf.germ W (genericPoint X) hηW)) := by
    rw [WeaklyEtale.Spec_iff]
    exact RingHom.weaklyEtale_algebraMap_iff.mpr this
  infer_instance

/-- **The generic fibre of a finite morphism.** For a finite morphism `f : Y ⟶ X` of integral
schemes mapping the generic point to the generic point, `Spec K(Y)` is the fibre product of `Y`
and `Spec K(X)` over `X`. -/
theorem isPullback_specMap_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X) :
    IsPullback (Spec.map (f.functionFieldMap hgen)) (Y.fromSpecStalk (genericPoint Y))
      (X.fromSpecStalk (genericPoint X)) f := by
  classical
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have hW' : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have hηW' : genericPoint Y ∈ f ⁻¹ᵁ W := show f (genericPoint Y) ∈ W from hgen ▸ hηW
  have : Nonempty W := ⟨⟨_, hηW⟩⟩
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨_, hηW'⟩⟩
  let φ : Γ(X, W) ⟶ Γ(Y, f ⁻¹ᵁ W) := f.appLE W (f ⁻¹ᵁ W) le_rfl
  -- the open immersion square
  have h₂ : IsPullback (Spec.map φ) hW'.fromSpec hW.fromSpec f := by
    refine IsOpenImmersion.isPullback _ _ _ _
      (IsAffineOpen.SpecMap_appLE_fromSpec f hW hW' le_rfl).symm ?_
    rw [hW.opensRange_fromSpec, hW'.opensRange_fromSpec]
  -- the square of rings: `K(Y)` is the localization of `Γ(Y, f⁻¹ W)` at the nonzero elements
  -- of `Γ(X, W)`
  have hcomm : (f.functionFieldMap hgen).hom.comp (algebraMap Γ(X, W) X.functionField) =
      (algebraMap Γ(Y, f ⁻¹ᵁ W) Y.functionField).comp φ.hom := by
    ext a
    change f.functionFieldMap hgen (X.presheaf.germ W (genericPoint X) hηW a) =
      Y.presheaf.germ (f ⁻¹ᵁ W) (genericPoint Y) hηW' (f.appLE W (f ⁻¹ᵁ W) le_rfl a)
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.functionFieldMap, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply (X.presheaf.germ W _ hηW), TopCat.Presheaf.germ_stalkSpecializes,
      Scheme.Hom.germ_stalkMap_apply]
  have := functionField_isFractionRing_of_isAffineOpen X W hW
  have := functionField_isFractionRing_of_isAffineOpen Y (f ⁻¹ᵁ W) hW'
  have hφinj : Function.Injective φ.hom := by
    intro a b hab
    apply Scheme.germToFunctionField_injective X W
    apply (f.functionFieldMap hgen).hom.injective
    have h := congrArg (algebraMap Γ(Y, f ⁻¹ᵁ W) Y.functionField) hab
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← hcomm] at h
    exact h
  let : Algebra Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := φ.hom.toAlgebra
  have : Module.Finite Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    have := f.finite_app W hW
    rwa [← Scheme.Hom.appLE_eq_app] at this
  have hloc : IsLocalization ((nonZeroDivisors Γ(X, W)).map φ.hom) Y.functionField := by
    refine (IsLocalization.iff_of_le_of_exists_dvd _ (nonZeroDivisors Γ(Y, f ⁻¹ᵁ W))
      ?_ ?_).mpr inferInstance
    · rintro _ ⟨a, ha, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
      exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (hφinj (h.trans (map_zero _).symm))
    · intro b hb
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hne := Ideal.under_ne_bot_of_integral_mem hb0 (Ideal.mem_span_singleton_self b)
        (Algebra.IsIntegral.isIntegral (R := Γ(X, W)) b)
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨φ.hom a, ⟨a, mem_nonZeroDivisors_of_ne_zero ha0, rfl⟩, ?_⟩
      exact Ideal.mem_span_singleton.mp ha
  have hpush := CommRingCat.isPushout_of_isLocalization φ.hom (f.functionFieldMap hgen).hom
    hcomm (nonZeroDivisors Γ(X, W))
  have h₁ := (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).flip
  have h := h₁.paste_vert h₂
  rw [← hW.fromSpecStalk_eq_fromSpecStalk hηW, ← hW'.fromSpecStalk_eq_fromSpecStalk hηW']
  exact h

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Generic base change for a finite direct image.** For a finite morphism `f : Y ⟶ X` of
integral schemes mapping the generic point to the generic point and an `ℓ`-adic sheaf `G` on
`Y`, the pullback of `f_* G` to `Spec K(X)` is the direct image along `Spec K(Y) → Spec K(X)` of
the pullback of `G` to `Spec K(Y)` (weakly étale base change). -/
def genericFibreLowerStarIso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
    (G : ProEtale.AdicSheaf ℓ Y) :
    (X.fromSpecStalk (genericPoint X))^*ᵃ[ℓ].obj ((f)_*ᵃ[ℓ].obj G) ≅
      (Spec.map (f.functionFieldMap hgen))_*ᵃ[ℓ].obj
        ((Y.fromSpecStalk (genericPoint Y))^*ᵃ[ℓ].obj G) := by
  have := weaklyEtale_fromSpecStalk_genericPoint X
  have := weaklyEtale_fromSpecStalk_genericPoint Y
  have := ProEtale.isIso_adicBaseChangeMap_of_isPullback ℓ
    (isPullback_specMap_functionFieldMap f hgen)
  exact asIso ((ProEtale.adicBaseChangeMap ℓ
    (isPullback_specMap_functionFieldMap f hgen).toCommSq).app G)

end Langlands.Henniart.Laumon
