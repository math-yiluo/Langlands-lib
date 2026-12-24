import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusCoordinates
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GaloisCohomology.Field.AdditiveHilbert90
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Equivariant coordinates from a normal basis -/

noncomputable section
namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

namespace PairTorusCoordinates

variable {M : Type} [AddCommGroup M] {ι : Type} [Finite ι]

theorem avoid (F : Type) [Field F] [CharZero F] [Module.Free ℤ M]
    (c : ι → M) (hc : ∀ i, c i ≠ 0) : ∃ q : M →ₗ[ℤ] F, ∀ i, q (c i) ≠ 0 := by
  let ev (i : ι) : (M →ₗ[ℤ] F) →ₗ[F] F :=
    { toFun := fun f => f (c i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp (i : ι) : LinearMap.ker (ev i) ≠ ⊤ := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ (hc i)
    intro h
    have he := LinearMap.mem_ker.mp (h.ge (Submodule.mem_top
      (x := (Int.castRingHom F).toAddMonoidHom.toIntLinearMap.comp f)))
    exact hf (Int.cast_eq_zero.mp (show (f (c i) : F) = 0 from he))
  obtain ⟨q, hq⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => LinearMap.ker (ev i)) hp
  exact ⟨q, fun i h => hq i (LinearMap.mem_ker.mpr h)⟩

variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

theorem normalCoordinates (r : Representation ℤ (L ≃ₐ[F] L) M) (q : M →ₗ[ℤ] F) :
    ∃ X : M →ₗ[ℤ] L, (∀ σ : L ≃ₐ[F] L, ∀ x, X (r σ x) = σ (X x)) ∧
      ∀ x, q x ≠ 0 → X x ≠ 0 := by
  classical
  let b := IsGalois.normalBasis F L
  let v : M →ₗ[ℤ] ((L ≃ₐ[F] L) → F) := LinearMap.pi fun τ => q.comp (r τ⁻¹)
  let X := (b.equivFun.symm.toLinearMap.restrictScalars ℤ).comp v
  have hX (x : M) (τ : L ≃ₐ[F] L) : b.repr (X x) τ = q (r τ⁻¹ x) := by
    change b.equivFun (b.equivFun.symm (v x)) τ = v x τ
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨X, fun σ x => b.repr.injective (Finsupp.ext fun τ => ?_), fun x hx he => ?_⟩
  · rw [hX, GaloisCohomology.normalBasis_repr_apply_smul, hX, mul_inv_rev, inv_inv, map_mul]
    rfl
  · have h := hX x 1
    rw [he, map_zero, inv_one, map_one r] at h
    exact hx h.symm

end PairTorusCoordinates

theorem pairTorusCoordinates : PairTorusCoordinatesStatement := by
  intro F K _ _ _ _ _ S T hT ι _ c hc
  let ρ := characterLattice.galoisRepresentation F K S
  obtain ⟨hfree, _⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite (T := T) hT
  obtain ⟨E, hE, hfix⟩ := torusLatticeGaloisContinuity F K S hT
  have hopen : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)) := by
    refine Subgroup.isOpen_mono ?_ E.fixingSubgroup_isOpen
    intro σ hσ
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact (hfix σ ((E.mem_fixingSubgroup_iff _).mp hσ)).1
  obtain ⟨L, hfin, hgal, r, hr⟩ := GaloisCocharacterRealization.factor F K _ ρ hopen
  obtain ⟨q, hq⟩ := PairTorusCoordinates.avoid F c hc
  obtain ⟨X, hX, hn⟩ := PairTorusCoordinates.normalCoordinates r q
  refine ⟨L.val.toAddMonoidHom.toIntLinearMap.comp X, fun σ χ => ?_, fun i => ?_⟩
  · change (X (ρ σ χ) : K) = σ (X χ)
    rw [← hr, hX]
    exact AlgEquiv.restrictNormal_apply L σ (X χ)
  · exact fun h => hn _ (hq i) (Subtype.ext h)

end Langlands.Stabilization.Elliptic.GaloisTransfer
