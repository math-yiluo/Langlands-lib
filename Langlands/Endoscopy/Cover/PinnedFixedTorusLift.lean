import Langlands.LinearAlgebra.RootPairingInvariantCharacter
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.Endoscopy.Cover.PinnedGeneralLinear

/-! # Fixed torus points with prescribed simple-root values

A pinned automorphism `θ` of a split pinning `p` induces an automorphism of the root datum of `p`
(`SplitPinning.Iso.rootDatumAut`). Over `ℂ`, a torus point whose simple-root values are constant
along the permutations of the simple roots induced by a set `A` of pinned automorphisms has the
same simple-root values as a torus point fixed by every member of `A`
(`SplitPinning.exists_fixed_torusPoint_of_simple`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.GroupScheme

namespace SplitPinning

namespace Iso

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

/-- The automorphism of the root datum of `p` induced by a pinned automorphism `θ`: it acts on
characters by `characterLattice.congr θ.torusIso`, on cocharacters by the inverse of
`cocharacterLattice.congr θ.torusIso`, and on roots by `θ.indexEquiv`. -/
def rootDatumAut (θ : p.Iso p) : RootPairing.Aut p.rootDatum where
  weightMap := (characterLattice.congr θ.torusIso).toIntLinearEquiv.toLinearMap
  coweightMap := (cocharacterLattice.congr θ.torusIso).symm.toIntLinearEquiv.toLinearMap
  indexEquiv := θ.indexEquiv
  weight_coweight_transpose := by
    ext ν χ
    change p.rootDatum.toLinearMap (characterLattice.congr θ.torusIso χ) ν =
      p.rootDatum.toLinearMap χ ((cocharacterLattice.congr θ.torusIso).symm ν)
    rw [p.isRootDatum.1]
    conv_lhs => rw [← (cocharacterLattice.congr θ.torusIso).apply_symm_apply ν]
    exact latticePairing_congr θ.torusIso χ _
  root_weightMap := by
    funext a
    exact θ.root_eq a
  coroot_coweightMap := by
    funext a
    apply (cocharacterLattice.congr θ.torusIso).injective
    change cocharacterLattice.congr θ.torusIso
        ((cocharacterLattice.congr θ.torusIso).symm (p.rootDatum.coroot a)) =
      cocharacterLattice.congr θ.torusIso (p.rootDatum.coroot (θ.indexEquiv.symm a))
    rw [AddEquiv.apply_symm_apply, θ.coroot_eq, Equiv.apply_symm_apply]
  bijective_weightMap := (characterLattice.congr θ.torusIso).bijective
  bijective_coweightMap := (cocharacterLattice.congr θ.torusIso).symm.bijective

@[simp] theorem rootDatumAut_weightMap_apply (θ : p.Iso p) (χ : characterLattice p.torus) :
    θ.rootDatumAut.weightMap χ = characterLattice.congr θ.torusIso χ :=
  rfl

@[simp] theorem rootDatumAut_indexEquiv (θ : p.Iso p) :
    θ.rootDatumAut.indexEquiv = θ.indexEquiv :=
  rfl

end Iso

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]

/-- **Fixed torus points with prescribed simple-root values.** Let `A` be a set of pinned
automorphisms of a complex split pinning `p`, and let `t₀` be a point of the torus of `p` whose
values on the simple roots are constant along the permutations of the simple roots induced by the
members of `A`. Then some torus point `t₁`, fixed by every member of `A`, has the same values as
`t₀` on all simple roots. -/
theorem exists_fixed_torusPoint_of_simple (p : SplitPinning G) (A : Set (p.Iso p))
    (t₀ : rationalPoints p.torus.toGrp)
    (h : ∀ θ ∈ A, ∀ a ∈ p.base.support,
      characterValues t₀ (Multiplicative.ofAdd (p.rootDatum.root (θ.indexEquiv a))) =
        characterValues t₀ (Multiplicative.ofAdd (p.rootDatum.root a))) :
    ∃ t₁ : rationalPoints p.torus.toGrp,
      (∀ θ ∈ A, rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t₁ = t₁) ∧
      ∀ a ∈ p.base.support,
        characterValues t₁ (Multiplicative.ofAdd (p.rootDatum.root a)) =
          characterValues t₀ (Multiplicative.ofAdd (p.rootDatum.root a)) := by
  let u := (characterValues t₀).toHomUnits
  let c : p.rootIndex → ℂˣ := fun a => u (Multiplicative.ofAdd (p.rootDatum.root a))
  obtain ⟨t, ht, htc⟩ := p.rootDatum.exists_invariant_character_of_simple p.base
    (Iso.rootDatumAut '' A)
    (by
      rintro _ ⟨θ, -, rfl⟩ a
      exact θ.simple_iff a)
    c
    (by
      rintro _ ⟨θ, hθ, rfl⟩ a ha
      apply Units.ext
      simp only [c, u, MonoidHom.coe_toHomUnits, Iso.rootDatumAut_indexEquiv]
      exact h θ hθ a ha)
  let t₁ := Langlands.Endoscopy.Cover.PinnedDualGroup.pointOfWeight p.isSplitTorus
    LinearMap.id t
  have ht₁ : ∀ χ : characterLattice p.torus,
      characterValues t₁ (Multiplicative.ofAdd χ) = ((t (Multiplicative.ofAdd χ) : ℂˣ) : ℂ) :=
    fun χ => Langlands.Endoscopy.Cover.PinnedDualGroup.characterValues_pointOfWeight
      p.isSplitTorus LinearMap.id t χ
  refine ⟨t₁, fun θ hθ => ?_, fun a ha => ?_⟩
  · apply p.isSplitTorus.eq_of_characterValues_eq
    intro χ
    rw [characterValues_map_groupHom, ht₁, ht₁]
    have hinv := ht θ.rootDatumAut ⟨θ, hθ, rfl⟩ ((characterLattice.congr θ.torusIso).symm χ)
    rw [Iso.rootDatumAut_weightMap_apply, AddEquiv.apply_symm_apply] at hinv
    rw [hinv]
    rfl
  · rw [ht₁, htc a ha]
    simp only [c, u, MonoidHom.coe_toHomUnits]

end SplitPinning

end Langlands.GroupScheme
