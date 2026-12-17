import Langlands.Ngo.ToralScalarExtensionProof
import Langlands.Ngo.DeltaCodimension.ToralDisc
import Mathlib.RingTheory.TensorProduct.MvPolynomial

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CommRingCat (ofHom)
open scoped TensorProduct

universe u v w z

namespace Langlands.Ngo.DeltaCodimension.ToralDisc

section Scalar

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]

theorem scalar_square {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra K B] (m : A →+* B) (e : K ⊗[k] A ≃ₐ[K] B)
    (he : ∀ f, e (1 ⊗ₜ[k] f) = m f) :
    IsPullback (Spec.map (ofHom m)) (Spec.map (ofHom (algebraMap K B)))
      (Spec.map (ofHom (algebraMap k A))) (Spec.map (ofHom (algebraMap k K))) := by
  apply isPullback_SpecMap_of_isPushout
  apply (CommRingCat.isPushout_tensorProduct k K A).flip.of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) e.toCommRingCatIso (by simp) (by simp)
  · ext a
    exact he a
  · ext x
    exact e.commutes x

end Scalar

section Fields

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω] [Algebra k K]
variable {ι : Type v} {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
    (P : RootDatum ι M M') [Finite P.weylGroup]

variable (k K)

theorem base_square : IsPullback (Spec.map (ofHom (invariantScalarMap k K P)))
    (toralBase K P).hom (toralBase k P).hom (Spec.map (ofHom (algebraMap k K))) := by
  obtain ⟨e, he⟩ := (toralScalarExtension k K M ι M' P (Or.inl inferInstance)).2
  exact scalar_square (invariantScalarMap k K P) e he

variable {k K}

omit [Finite P.weylGroup] in
theorem scalar_comp [Algebra K Ω] [Algebra k Ω]
    (h : (algebraMap K Ω).comp (algebraMap k K) = algebraMap k Ω) :
    (invariantScalarMap K Ω P).comp (invariantScalarMap k K P) = invariantScalarMap k Ω P := by
  let := Algebra.compHom (toralAlgebra Ω M) (algebraMap k Ω)
  let f : toralAlgebra k M →ₐ[k] toralAlgebra Ω M :=
    { (toralScalarMap K Ω M).comp (toralScalarMap k K M) with
      commutes' := by
        intro x
        change toralScalarMap K Ω M (toralScalarMap k K M (algebraMap k _ x)) =
          algebraMap Ω _ (algebraMap k Ω x)
        rw [toralScalarMap_algebraMap, toralScalarMap_algebraMap]
        exact congrArg (algebraMap Ω _) (DFunLike.congr_fun h x) }
  let g : toralAlgebra k M →ₐ[k] toralAlgebra Ω M :=
    { toralScalarMap k Ω M with commutes' := toralScalarMap_algebraMap k Ω M }
  have hfg : f = g := by
    apply toralAlgHom_ext
    intro x
    change toralScalarMap K Ω M (toralScalarMap k K M (toralLinear k x)) =
      toralScalarMap k Ω M (toralLinear k x)
    simp
  exact RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun hfg x.val)

theorem exists_arc [Algebra k Ω] (x : Spec (.of (PowerSeries Ω)) ⟶ (toralBase k P).left)
    (hx : x ≫ (toralBase k P).hom = Spec.map (ofHom (PowerSeries.C (R := Ω))) ≫
      Spec.map (ofHom (algebraMap k Ω))) :
    ∃ a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω,
      Spec.map (ofHom a.toRingHom) ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) = x := by
  let H := base_square k Ω P
  let y := H.lift x _ hx
  let q : toralInvariants Ω P →+* PowerSeries Ω := (Spec.preimage y).hom
  have hq : Spec.map (ofHom q) = y := Spec.map_preimage y
  have hc : ofHom (algebraMap Ω (toralInvariants Ω P)) ≫ ofHom q =
      ofHom (PowerSeries.C (R := Ω)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hq]
    exact H.lift_snd _ _ hx
  let a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω :=
    { q with commutes' := fun r => ConcreteCategory.congr_hom hc r }
  refine ⟨a, ?_⟩
  change Spec.map (ofHom q) ≫ _ = _
  rw [hq]
  exact H.lift_fst _ _ hx

end Fields

section Coordinates

variable {K : Type u} [Field K] {ι : Type v} {M : Type u} {M' : Type z}
  [AddCommGroup M] [AddCommGroup M'] [Module.Free ℤ M] [Module.Finite ℤ M]
  {P : RootDatum ι M M'} (F : ToralGenerators K P)

abbrev Index (M : Type u) [AddCommGroup M] := ULift.{u} (Fin (Module.finrank ℤ M))

def coords : toralInvariants K P →+* MvPolynomial (Index M) (PowerSeries K) :=
  (MvPolynomial.map (algebraMap K (PowerSeries K))).comp
    ((F.equiv.symm.trans (MvPolynomial.renameEquiv K Equiv.ulift.symm)).toRingEquiv.toRingHom)

theorem coords_generator (i : Fin (Module.finrank ℤ M)) :
    coords F (F.equiv (MvPolynomial.X i)) = MvPolynomial.X (ULift.up i) := by
  simp [coords, MvPolynomial.renameEquiv_apply]

theorem coords_square : IsPullback (Spec.map (ofHom (coords F)))
    (Spec.map (ofHom (MvPolynomial.C (σ := Index M) (R := PowerSeries K))))
    (toralBase K P).hom (Spec.map (ofHom (PowerSeries.C (R := K)))) := by
  let g := F.equiv.symm.trans (MvPolynomial.renameEquiv K (Equiv.ulift.{u}).symm)
  let l := Algebra.TensorProduct.congr (AlgEquiv.refl : PowerSeries K ≃ₐ[PowerSeries K] PowerSeries K) g
  refine scalar_square (coords F) (l.trans (MvPolynomial.algebraTensorAlgEquiv K (PowerSeries K))) ?_
  intro f
  change MvPolynomial.algebraTensorAlgEquiv K (PowerSeries K) (1 ⊗ₜ[K] g f) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rfl

end Coordinates

end Langlands.Ngo.DeltaCodimension.ToralDisc
