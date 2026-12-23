import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationStatement
import Langlands.GroupScheme.Torus.GaloisLatticeRealizationProof
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.Endoscopy.Rigid.RegularTorus

/-! # Realizing an equivariant cocharacter map over a separable closure -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

namespace GaloisCocharacterRealization

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Realize the dual lattice as characters and dualize the result. -/
theorem finiteLevel [FiniteDimensional F K] [IsGalois F K]
    (ρ : Representation ℤ (K ≃ₐ[F] K) M) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F)))
      (e : M ≃+ cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)),
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp ∧
      ∀ σ m, e (ρ σ m) = cocharacterLattice.galoisRepresentation F K S σ (e m) := by
  obtain ⟨S, d, hS, hd⟩ := torusGaloisLatticeRealization F K (Module.Dual ℤ M) ρ.dual
  let SK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S
  have : (latticePairing SK).IsPerfPair := hS.isPerfPair_latticePairing
  let e := ((Module.evalEquiv ℤ M).trans d.symm.toIntLinearEquiv.dualMap).trans
    (latticePairing SK).flip.toPerfPair.symm
  have he (m : M) (x : Module.Dual ℤ M) : latticePairing SK (d x) (e m) = x m := by
    change (latticePairing SK).flip.toPerfPair (e m) (d x) = x m
    refine (LinearMap.congr_fun ((latticePairing SK).flip.toPerfPair.apply_symm_apply
      (d.symm.toIntLinearEquiv.dualMap (Module.evalEquiv ℤ M m))) (d x)).trans ?_
    change d.symm (d x) m = x m
    rw [AddEquiv.symm_apply_apply]
  refine ⟨S, e.toAddEquiv, hS, fun σ m => ?_⟩
  apply hS.isPerfPair_latticePairing.bijective_right.injective
  ext χ
  obtain ⟨x, rfl⟩ := d.surjective χ
  change latticePairing SK (d x) (e (ρ σ m)) = latticePairing SK (d x)
    (cocharacterLattice.galoisRepresentation F K S σ (e m))
  rw [he, latticePairing_galoisRepresentation_right, ← hd, he]
  change x (ρ σ m) = x (ρ (σ⁻¹)⁻¹ m)
  rw [inv_inv]

variable [IsSepClosure F K]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The action factors through restriction to a finite Galois subextension. -/
theorem factor (ρ : Representation ℤ (K ≃ₐ[F] K) M)
    (hρ : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K))) :
    ∃ (L : IntermediateField F K) (_ : FiniteDimensional F L) (_ : IsGalois F L)
      (τ : Representation ℤ (L ≃ₐ[F] L) M), ∀ σ, τ (AlgEquiv.restrictNormalHom L σ) = ρ σ := by
  obtain ⟨L, hfin, hnormal, hL⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F K _).mp
      (hρ.mem_nhds ρ.asGroupHom.ker.one_mem)
  have : FiniteDimensional F L := hfin
  have : Normal F L := hnormal
  have : IsGalois F L := ⟨⟩
  let f : (K ≃ₐ[F] K) →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective K
  have hker : f.ker ≤ ρ.asGroupHom.ker := by
    rw [show f.ker = L.fixingSubgroup from IntermediateField.restrictNormalHom_ker L]
    exact hL
  let τ := f.liftOfSurjective hf ⟨ρ.asGroupHom, hker⟩
  refine ⟨L, hfin, inferInstance, (Units.coeHom (Module.End ℤ M)).comp τ, fun σ => ?_⟩
  change ↑(τ (f σ)) = ρ σ
  simp only [τ, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply,
    Representation.asGroupHom_apply]

end GaloisCocharacterRealization

open GaloisCocharacterRealization

/-- A map of discrete Galois lattices to a torus cocharacter lattice comes from an
actual torus and a morphism over the ground field. -/
theorem torusGaloisCocharacterRealization : TorusGaloisCocharacterRealizationStatement.{u} := by
  intro F K _ _ _ _ M _ _ _ ρ hρ T hT y hy
  obtain ⟨L, hfin, hgal, τ, hτ⟩ := factor F K M ρ hρ
  obtain ⟨S, d, hS, hd⟩ := finiteLevel F L M τ
  have htor : IsTorus S.toGrp := ⟨L, inferInstance, inferInstance, hS⟩
  let e := d.trans (AddEquiv.ofBijective (cocharacterLattice.towerExtension F L K S)
    (cocharacterLattice.towerExtension_bijective F L K S hS))
  have he (σ : K ≃ₐ[F] K) (m : M) :
      e (ρ σ m) = cocharacterLattice.galoisRepresentation F K S σ (e m) := by
    change cocharacterLattice.towerExtension F L K S (d (ρ σ m)) = _
    rw [← hτ, hd]
    exact cocharacterLattice.towerExtension_galois F L K S hS _ σ
      (fun x => (AlgEquiv.restrictNormalHom_apply L σ x).symm) _
  let l := y.toIntLinearMap.comp e.symm.toIntLinearEquiv.toLinearMap
  have hl (σ : K ≃ₐ[F] K) (x) : l (cocharacterLattice.galoisRepresentation F K S σ x) =
      cocharacterLattice.galoisRepresentation F K T σ (l x) := by
    obtain ⟨m, rfl⟩ := e.surjective x
    rw [← he]
    change y (e.symm (e (ρ σ m))) = cocharacterLattice.galoisRepresentation F K T σ
      (y (e.symm (e m)))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hy]
  obtain ⟨f, hf⟩ := Langlands.Endoscopy.Rigid.exists_hom_of_latticeMap htor hT l hl
  refine ⟨S, f, e, htor, he, fun m => ?_⟩
  exact (LinearMap.congr_fun hf (e m)).trans (congrArg y (e.symm_apply_apply m))

end Langlands.GroupScheme
