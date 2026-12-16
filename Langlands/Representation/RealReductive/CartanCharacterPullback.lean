import Langlands.Representation.RealReductive.CartanExponentialGerm
import Langlands.Representation.RealReductive.CartanIdentityComponentRoots
import Langlands.Representation.RealReductive.InnerCartanTransport

/-! # Pullback of Cartan characters by real Lie equivalences -/
noncomputable section
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive
open private parameterCharacter_natural from Langlands.Representation.RealReductive.InnerCartanTransport
namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] (S : RealReductiveGroup A M)
  {h : LieSubalgebra ℝ R.lieAlgebra} {t : LieSubalgebra ℝ S.lieAlgebra}

local notation "E(" e ")" => LieEnvelopingEquiv.complex e
local notation "H" => R.complexCartanSubalgebra h
local notation "T" => S.complexCartanSubalgebra t

set_option maxHeartbeats 600000 in
private theorem complexCartan_map (e : R.lieAlgebra ≃ₗ⁅ℝ⁆ S.lieAlgebra) (f : h ≃ₗ⁅ℝ⁆ t)
    (hf : ∀ X : h, e (X : R.lieAlgebra) = (f X : S.lieAlgebra)) :
    (H).map E(e).toLieHom = T := by
  change h.complexification.map E(e).toLieHom = t.complexification
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,z,rfl⟩ := (h.mem_complexification_iff x).mp hx
    refine (t.mem_complexification_iff _).mpr ⟨f y, f z, ?_⟩
    simp only [map_add, ← hf]
    rfl
  · intro x hx
    obtain ⟨y,z,rfl⟩ := (t.mem_complexification_iff x).mp hx
    obtain ⟨y,rfl⟩ := f.surjective y
    obtain ⟨z,rfl⟩ := f.surjective z
    refine ⟨_,(h.mem_complexification_iff _).mpr ⟨y,z,rfl⟩,?_⟩
    change E(e) _ = (1 : ℂ) ⊗ₜ[ℝ] (f y : S.lieAlgebra) + Complex.I ⊗ₜ[ℝ] (f z : S.lieAlgebra)
    rw [map_add, complex_tmul, complex_tmul, hf, hf]

set_option maxHeartbeats 900000 in
/-- The parameter on the source Cartan acts on the center via the map induced
by the complexified equivalence. -/
theorem cartanSliceParameterCharacter_comp_lieEquiv
    (hh : R.IsCartanSubalgebra h) (ht : S.IsCartanSubalgebra t)
    (e : R.lieAlgebra ≃ₗ⁅ℝ⁆ S.lieAlgebra) (f : h ≃ₗ⁅ℝ⁆ t)
    (hf : ∀ X : h, e (X : R.lieAlgebra) = (f X : S.lieAlgebra)) (l : t →ₗ[ℝ] ℂ) :
    R.cartanSliceParameterCharacter hh (R.cartanSliceForm h (l.comp f.toLinearEquiv.toLinearMap)) =
      (S.cartanSliceParameterCharacter ht (S.cartanSliceForm t l)).comp
        (center (enveloping E(e))).toAlgHom := by
  rw [R.cartanSliceParameterCharacter_eq_complex, S.cartanSliceParameterCharacter_eq_complex]
  have hm := R.complexCartan_map S e f hf
  let F := E(e).ofSubalgebras H T hm
  have he : R.complexCartanForm (l.comp f.toLinearEquiv.toLinearMap) =
      (S.complexCartanForm l).comp F.toLinearEquiv.toLinearMap := by
    apply R.complexCartan_ext
    intro X
    have hX : F (R.complexCartanOne X) = S.complexCartanOne (f X) := by
      apply Subtype.ext
      change E(e) (R.complexCartanOne X : R.complexLieAlgebra) = _
      rw [R.coe_complexCartanOne, S.coe_complexCartanOne, complex_tmul, hf]
    rw [R.complexCartanForm_one]
    change l (f X) = S.complexCartanForm l (F (R.complexCartanOne X))
    rw [hX, S.complexCartanForm_one]
  rw [he]
  apply AlgHom.ext
  intro z
  exact (parameterCharacter_natural E(e) hm
    (R.isSplitCartan_complexified splitCartanOfReductive h hh)
    (S.isSplitCartan_complexified splitCartanOfReductive t ht) _ _ (fun _ => rfl) z).symm

variable {R S} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}

set_option maxHeartbeats 900000 in
theorem RepresentsCartanCharacter.conj (hR : R.IsInnerType)
    {t : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    {ht : R.IsCartanSubalgebra t} {k : G} (hk : R.conjSubalgebra k h = t)
    {l : t →ₗ[ℝ] ℂ} (hl : R.RepresentsCartanCharacter ht ξ l) :
    R.RepresentsCartanCharacter hh ξ (l.comp (R.cartanConjLieEquiv hk).toLinearEquiv.toLinearMap) := by
  unfold RepresentsCartanCharacter at *
  rw [R.cartanSliceParameterCharacter_comp_lieEquiv R hh ht (R.adjointLie k)
    (R.cartanConjLieEquiv hk) (fun X => (R.coe_cartanConjLieEquiv hk X).symm), hl]
  apply AlgHom.ext
  intro z
  apply congrArg ξ
  apply Subtype.ext
  exact innerTypeEnvelopingCenter A G R hR k z.val z.property

variable (R)

/-- Pull a central character on the identity component back to the full group
through their common Lie algebra. -/
def componentCharacterPullback (η : R.identityComponent.envelopingCenter →ₐ[ℂ] ℂ) :
    R.envelopingCenter →ₐ[ℂ] ℂ :=
  η.comp (center (enveloping E(R.lieEquivToIdentityComponent))).toAlgHom

theorem representsCartanCharacter_identityComponent (hh : R.IsCartanSubalgebra h)
    {η : R.identityComponent.envelopingCenter →ₐ[ℂ] ℂ}
    {l : R.identityComponentCartanSubalgebra h →ₗ[ℝ] ℂ}
    (hl : R.identityComponent.RepresentsCartanCharacter
      (R.isCartanSubalgebra_identityComponentCartanSubalgebra hh) η l) :
    R.RepresentsCartanCharacter hh (R.componentCharacterPullback η)
      (l.comp (R.identityComponentCartanEquiv h).toLinearEquiv.toLinearMap) := by
  unfold RepresentsCartanCharacter at *
  rw [R.cartanSliceParameterCharacter_comp_lieEquiv R.identityComponent hh
    (R.isCartanSubalgebra_identityComponentCartanSubalgebra hh) R.lieEquivToIdentityComponent
    (R.identityComponentCartanEquiv h) (fun _ => rfl), hl]
  rfl

end RealReductiveGroup
end Langlands.RealReductive
