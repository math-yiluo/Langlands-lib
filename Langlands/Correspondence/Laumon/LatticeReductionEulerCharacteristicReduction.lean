import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk

/-!
# The Euler characteristic of a lattice reduction: proof of the reduction

This module proves `LatticeReductionEulerCharacteristicReductionStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`):
`FiniteLocallyConstantGenericIsoStatement` and `LatticeReductionModelStatement` imply
`LatticeReductionEulerCharacteristicStatement`. Two auxiliary facts are proved on the way:
isomorphic étale sheaves have the same `torsionCompactEulerCharacteristic`, and two
representations with bases in which every group element acts by the same matrix are isomorphic
in `Rep`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **Isomorphic sheaves have the same compact-support Euler characteristic** with finite
coefficients: an isomorphism `G₁ ≅ G₂` of étale sheaves of `Λ`-modules on `Y` induces
isomorphisms `H^i_c(Y_k̄, G₁) ≅ H^i_c(Y_k̄, G₂)` of `Λ`-modules, by functoriality of the pullback
to `Y_k̄`, of the inclusion in degree `0` of the derived category and of compactly supported
cohomology. -/
theorem torsionCompactEulerCharacteristic_eq_of_iso (Λ : Type (u + 1)) [Field Λ]
    {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [HasCompactification f]
    {G₁ G₂ : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (e : G₁ ≅ G₂) :
    torsionCompactEulerCharacteristic Λ f G₁ = torsionCompactEulerCharacteristic Λ f G₂ := by
  unfold torsionCompactEulerCharacteristic
  congr 1
  funext i
  congr 2
  unfold torsionCompactCohomology
  exact LinearEquiv.finrank_eq
    ((Etale.compactlySupportedCohomology (ModuleCat.{u + 1} Λ) f.geometricFiberToAlgebraicClosure
      i).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).mapIso e))).toLinearEquiv

/-- **Representations with the same matrices are isomorphic.** If `V` and `W` are
representations of a group `Γ` over a field `Λ` with bases `bV`, `bW` indexed by `Fin n` such
that every `g ∈ Γ` has the same matrix on `V` in `bV` as on `W` in `bW`, then the linear
isomorphism sending `bV i` to `bW i` is `Γ`-equivariant, so `V ≅ W` in `Rep Λ Γ`. -/
theorem rep_nonempty_iso_of_toMatrix_eq {Λ : Type*} [Field Λ] {Γ : Type*} [Group Γ] {n : ℕ}
    (V W : Rep Λ Γ) (bV : Module.Basis (Fin n) Λ V) (bW : Module.Basis (Fin n) Λ W)
    (h : ∀ g, LinearMap.toMatrix bV bV (V.ρ g) = LinearMap.toMatrix bW bW (W.ρ g)) :
    Nonempty (V ≅ W) := by
  let e : V ≃ₗ[Λ] W := bV.repr.trans bW.repr.symm
  have he : ∀ g, e.toLinearMap ∘ₗ V.ρ g = W.ρ g ∘ₗ e.toLinearMap := by
    intro g
    refine bV.ext fun j ↦ bW.ext_elem fun i ↦ ?_
    have h1 := congrFun (congrFun (h g) i) j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply] at h1
    have hej : e (bV j) = bW j := by simp [e]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hej]
    simpa [e] using h1
  exact ⟨Rep.mkIso (Representation.Equiv.mk e he)⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **Proof of `LatticeReductionEulerCharacteristicReductionStatement`.** Given a finite locally
constant lattice reduction `F₀` of `F` with data `E`, `φ`, `n`, `b`, `b₀`, `A`,
`LatticeReductionModelStatement` gives a finite locally constant `G` with a basis `b₁` of its
generic Galois module on which `g` acts by `φ (A g)`, and `χ_c(U_k̄, G) = χ_c(U_k̄, F)`. The bases
`b₁` and `b₀` identify the generic Galois modules of `G` and `F₀`. The smooth curve `X` is
locally noetherian (locally of finite type over a field) with integrally closed local rings
(`AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk`), so
`FiniteLocallyConstantGenericIsoStatement` gives `G ≅ F₀`, and
`torsionCompactEulerCharacteristic_eq_of_iso` concludes. -/
theorem latticeReductionEulerCharacteristicReduction :
    LatticeReductionEulerCharacteristicReductionStatement.{u} := by
  intro hiso hmodel k _ _ ℓ _ _ X _ _ _ _ _ U _ Λ _ _ F F₀ hF₀ hred
  obtain ⟨E, hE, φ, n, b, b₀, A, hA⟩ := hred
  obtain ⟨G, hG, ⟨b₁, hb₁⟩, hχ⟩ :=
    hmodel k ℓ X U F E n b A (fun g ↦ (hA g).1) Λ φ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let := ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField k)).toField
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hnorm : ∀ x ∈ U, IsIntegrallyClosed (X.left.presheaf.stalk x) := fun x _ ↦
    (Smooth.isDomain_and_isIntegrallyClosed_stalk X.hom x).2
  have hrep : Nonempty (torsionGenericMonodromy Λ U G ≅ torsionGenericMonodromy Λ U F₀) :=
    rep_nonempty_iso_of_toMatrix_eq _ _ b₁ b₀ fun g ↦ by rw [hb₁ g, (hA g).2]
  obtain ⟨e⟩ := hiso X.left U hnorm Λ G F₀ hG hF₀ hrep
  rw [← torsionCompactEulerCharacteristic_eq_of_iso Λ _ e, hχ]

end Langlands.Henniart.Laumon
