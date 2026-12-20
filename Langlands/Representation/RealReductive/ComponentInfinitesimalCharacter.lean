import Langlands.Representation.RealReductive.CartanCharacterPullback
import Langlands.Representation.RealReductive.IdentityComponentLevi
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.KFiniteAnalytic

/-! # Infinitesimal character from a single identity component constituent -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.Algebra Langlands.LinearLieGroup
open scoped Classical TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent
local notation "E" => LieEnvelopingEquiv.complex R.lieEquivToIdentityComponent
variable {σ : HilbertRepresentation.{v,i} (Subgroup.connectedComponentOfOne G)}
  {π : HilbertRepresentation.{v,w} G}
  (j : σ.Space →L[ℂ] π.Space) (hj : ∀ (g : Subgroup.connectedComponentOfOne G) x, j (σ.action g x) = π.action g (j x))
  (ha : IsAdmissibleLC π.action R.maximalCompact)
local notation "V" => harishChandraSpace (D) σ.toFrechet
local notation "W" => harishChandraSpace R π.toFrechet
local notation "dσ" => harishChandraLieAction (D) σ.toFrechet
local notation "dπ" => harishChandraLieAction R π.toFrechet

include hj in
/-- A compact orbit is covered by finitely many translates of the orbit for
the compact subgroup of the identity component. -/
theorem map_mem_kFiniteVectors_of_component {x : σ.Space}
    (hx : x ∈ kFiniteVectors σ.toFrechet.linearRepresentation (D).maximalCompact) :
    j x ∈ kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact := by
  rw [mem_kFiniteVectors_iff] at hx ⊢
  let U (k : R.maximalCompact) := {g : G | (k : G)⁻¹ * g ∈ H}
  have ho (k : R.maximalCompact) : IsOpen (U k) :=
    R.isOpen_connectedComponentOfOne.preimage (continuous_const.mul continuous_id)
  obtain ⟨s, hs⟩ := R.isCompact_maximalCompact.elim_finite_subcover U ho (by
    intro k hk
    refine Set.mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩
    change k⁻¹ * k ∈ H
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _)
  let T := Submodule.span ℂ (Set.range (fun a : (D).maximalCompact => σ.action a x))
  let : FiniteDimensional ℂ T := hx
  let f (k : s) := (π.action (k.val : G)).toLinearMap.comp j.toLinearMap
  have hfin : FiniteDimensional ℂ (⨆ k : s, T.map (f k) : Submodule ℂ π.Space) :=
    Submodule.finiteDimensional_iSup _
  refine Submodule.finiteDimensional_of_le (S₂ := (⨆ k : s, T.map (f k) : Submodule ℂ π.Space)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k,rfl⟩
  obtain ⟨r, hr, hkr⟩ := Set.mem_iUnion₂.mp (hs k.property)
  let a : H := ⟨(r : G)⁻¹ * k, hkr⟩
  have ha' : a ∈ (D).maximalCompact := (R.mem_identityComponent_maximalCompact_iff a).mpr
    (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem r.property) k.property)
  apply Submodule.mem_iSup_of_mem (⟨r,hr⟩ : s)
  refine ⟨σ.action a x, Submodule.subset_span ⟨⟨a, ha'⟩, rfl⟩, ?_⟩
  change π.action (r : G) (j (σ.action a x)) = π.action (k : G) (j x)
  rw [hj, ← mul_apply_eq_comp, ← map_mul, show (r : G) * a = (k : G) from mul_inv_cancel_left _ _]

/-- Restrict a continuous component intertwiner to the Harish-Chandra spaces. -/
def componentHarishChandraMap (j : σ.Space →L[ℂ] π.Space)
    (hj : ∀ (g : Subgroup.connectedComponentOfOne G) x, j (σ.action g x) = π.action g (j x))
    (ha : IsAdmissibleLC π.action R.maximalCompact) : V →ₗ[ℂ] W :=
  (j.toLinearMap.comp (V).subtype).codRestrict W (fun x => by
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet ha]
    exact R.map_mem_kFiniteVectors_of_component j hj x.property.1)

include hj ha in
theorem componentHarishChandraMap_lie (X : R.complexLieAlgebra) (x : V) :
    R.componentHarishChandraMap j hj ha (dσ (E X) x) =
      dπ X (R.componentHarishChandraMap j hj ha x) := by
  have hreal (Y : R.lieAlgebra) : R.componentHarishChandraMap j hj ha
      (dσ ((1 : ℂ) ⊗ₜ[ℝ] R.lieEquivToIdentityComponent Y) x) =
      dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) (R.componentHarishChandraMap j hj ha x) := by
    apply Subtype.ext
    symm
    refine ((isHarishChandraModuleOf_harishChandra R π.toFrechet).2.1 Y _).trans ?_
    apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
    have hx := hasLieDerivativeFrechet_dπ (isHarishChandraModuleOf_harishChandra (D) σ.toFrechet)
      (R.lieEquivToIdentityComponent Y) x
    refine ((j.continuous.tendsto _).comp hx).congr fun r => ?_
    change j (r⁻¹ • (σ.action ((D).exp (r • R.lieEquivToIdentityComponent Y)) x.val - (show σ.Space from x.val))) =
      r⁻¹ • (π.action (R.exp (r • Y)) (j x.val) - j x.val)
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, hj, ← map_smul,
      R.coe_exp_lieEquivToIdentityComponent]
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    have he : (a ⊗ₜ[ℝ] Y : R.complexLieAlgebra) = a • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [he, map_smul, LieEnvelopingEquiv.complex_tmul, LinearMap.smul_apply, hreal]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

include hj ha in
set_option maxHeartbeats 1200000 in
/-- A single embedded component with known central action identifies the
central character of an irreducible admissible representation of inner type. -/
theorem hasSpecifiedInfinitesimalCharacter_of_component (hR : R.IsInnerType)
    (hi : π.IsIrreducible) (hinj : Function.Injective j) [Nontrivial σ.Space]
    {χ : (D).envelopingCenter →ₐ[ℂ] ℂ}
    (hc : HasSpecifiedInfinitesimalCharacter (D) dσ χ) :
    HasSpecifiedInfinitesimalCharacter R dπ (R.componentCharacterPullback χ) := by
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hsc := ((irreducibleAdmissibleCharacters A G R π.toFrechet hi ha).2 _ _ hHC).1 hR
  obtain ⟨ψ,hψ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hsc
  let f := R.componentHarishChandraMap j hj ha
  have hfi : Function.Injective f := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨x,hx,hne⟩ := (dense_harishChandraSpace (D) σ.toFrechet).exists_mem_open
    (show IsOpen {x : σ.toFrechet.Space | x ≠ 0} from isOpen_ne) (exists_ne (0 : σ.Space))
  let y : V := ⟨x,hx⟩
  have hy : f y ≠ 0 := (map_ne_zero_iff f hfi).mpr (fun h => hne (congrArg Subtype.val h))
  intro z
  have hz := lift_apply_map_of_intertwines ((dσ).comp (E).toLieHom) dπ f
    (R.componentHarishChandraMap_lie j hj ha) z.val y
  rw [lift_comp_apply, hψ z] at hz
  let z' := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E) z
  change f (UniversalEnvelopingAlgebra.lift ℂ dσ z'.val y) = _ at hz
  rw [hc z'] at hz
  change f (χ z' • y) = ψ z • f y at hz
  rw [map_smul] at hz
  have he : R.componentCharacterPullback χ z = ψ z := smul_left_injective ℂ hy hz
  rw [he, hψ z]

end Langlands.RealReductive.RealReductiveGroup
