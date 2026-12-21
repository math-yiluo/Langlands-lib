import Langlands.Endoscopy.Weighted.RegularParameter
import Langlands.Endoscopy.Weighted.LocalModelTransition
import Langlands.GroupScheme.Descent.FiniteUnramifiedSpectralModel
import Langlands.Geometry.FormalGroup.UnramifiedCoefficientStages
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # The unramified right torsor with generic and special frames -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open GroupScheme LocalGalois LocalGalois.Separable
open GroupScheme.Descent GroupScheme.Descent.FiniteUnramified
open Ngo.EtaleRightTorsor.Monodromy
open scoped ValuativeRel

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

private theorem exists_field_section {X : Scheme.{u}} (U : Over X) [Surjective U.hom]
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ X) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k'),
      Nonempty (Over.mk (algebraBaseMap k k' ≫ s) ⟶ U) := by
  let V := pullback s U.hom
  have hp : Surjective (pullback.fst s U.hom) := inferInstance
  obtain ⟨x, _⟩ := hp.surj (IsLocalRing.closedPoint k)
  let j := V.fromSpecResidueField x
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ pullback.fst s U.hom)
  refine ⟨V.residueField x, inferInstance, b.hom.toAlgebra,
    ⟨Over.homMk (j ≫ pullback.snd s U.hom) ?_⟩⟩
  change (j ≫ pullback.snd s U.hom) ≫ U.hom = Spec.map b ≫ s
  rw [hb, Category.assoc, Category.assoc, pullback.condition]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
local notation "K" => SeparableClosure F

/-- The automorphism of the geometric generic point over the ring of integers. -/
def galoisOver (σ : K ≃ₐ[F] K) :
    Over.mk (algebraBaseMap F K ≫ Spec.algebraMap ↥𝒪[F] F) ⟶
    Over.mk (algebraBaseMap F K ≫ Spec.algebraMap ↥𝒪[F] F) :=
  Over.homMk (galoisBaseMap F K σ) (by
    simp only [Over.mk_hom, ← Category.assoc, galoisBaseMap_over])

private theorem exists_unramified_stage (π : UnramifiedQuotient F Γ) :
    ∃ (E : IntermediateField F K) (_ : FiniteDimensional F E) (_ : IsGalois F E),
      E ≤ inertiaFixedField F ∧ ∃ ψ : (E ≃ₐ[F] E) →* Γ,
        ∀ σ : K ≃ₐ[F] K, ψ (σ.restrictNormal E) = π.proj σ := by
  let H : ClosedSubgroup (K ≃ₐ[F] K) := ⟨π.proj.ker, π.proj.ker.isClosed_of_isOpen π.open_ker⟩
  let E := IntermediateField.fixedField π.proj.ker
  have hfix : E.fixingSubgroup = π.proj.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (by
    rw [hfix]; exact π.open_ker)
  have hgal : IsGalois F E := IsGalois.of_fixedField_normal_subgroup π.proj.ker
  have : H.Normal := inferInstanceAs π.proj.ker.Normal
  let e : (E ≃ₐ[F] E) ≃* Γ := (InfiniteGalois.normalAutEquivQuotient H).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective π.proj π.surj)
  refine ⟨E, hfin, hgal, ?_, e.toMonoidHom, ?_⟩
  · intro x hx
    exact (mem_inertiaFixedField_iff F x).mpr fun σ hσ =>
      (IntermediateField.mem_fixedField_iff _ _).mp hx σ (π.inertia hσ)
  · intro σ
    change e (InfiniteGalois.normalAutEquivQuotient H σ) = _
    unfold e
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl

local instance torsorNormedField : NontriviallyNormedField F := localNormedField F
local instance torsorUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance torsorComplete : CompleteSpace F := localNormedField_complete F

section Stage
variable (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [IsGalois F E]

private abbrev coverObj := Over.mk (integerMap F E ≫ (baseIntegerIso F).inv)

private def genericLift : Over.mk (algebraBaseMap F K ≫ Spec.algebraMap ↥𝒪[F] F) ⟶
    coverObj E := by
  let a : extensionIntegers F E →+* K := (algebraMap E K).comp (algebraMap (extensionIntegers F E) E)
  refine Over.homMk (Spec.map (CommRingCat.ofHom a)) ?_
  change Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom _) ≫
    Spec.map (CommRingCat.ofHom _) = Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _)
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

private theorem genericLift_action (σ : K ≃ₐ[F] K) (i : Fin (Module.finrank F E))
    (hi : galoisIndexEquiv F E i = σ.restrictNormal E) :
    (galoisOver σ ≫ genericLift E).left = (genericLift E).left ≫ integerBaseAut F E i := by
  let a : extensionIntegers F E →+* K := (algebraMap E K).comp (algebraMap (extensionIntegers F E) E)
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom a) =
    Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom _)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro x
  change σ (algebraMap E K (x : E)) = algebraMap E K (galoisIndexEquiv F E i (x : E))
  rw [hi, AlgEquiv.restrictNormal_commutes]

end Stage

/-- Realize a homomorphism out of the given unramified quotient by a discrete right
étale torsor. The chosen generic frame transforms by the homomorphism, and there
is also a frame after extending the residue field. -/
theorem exists_unramifiedTorsor (π : UnramifiedQuotient F Γ) {Δ : Type u} [Group Δ] (φ : Γ →* Δ) :
    ∃ (P : Ngo.EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Δ)
      (q : P.F.obj (op (Over.mk (algebraBaseMap F K ≫ Spec.algebraMap ↥𝒪[F] F)))),
      (∀ σ : K ≃ₐ[F] K, P.F.map (galoisOver σ).op q =
        P.act q (LocallyConstant.const _ (φ (π.proj σ)))) ∧
      ∃ (k' : Type u) (_ : Field k') (_ : Algebra 𝓀[F] k'),
        Nonempty (P.F.obj (op (Over.mk (algebraBaseMap 𝓀[F] k' ≫ Spec.algebraMap ↥𝒪[F] 𝓀[F])))) := by
  obtain ⟨E, hfin, hgal, hin, ψ, hψ⟩ := exists_unramified_stage π
  have hE := (finiteUnramifiedMaximality F E).mp hin
  have : Etale (integerMap F E) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (finiteUnramifiedSpectralIntegers_etale F E hin))
  have : Surjective (integerMap F E) := (integerMap_fpqc F E).1
  have het : Etale (coverObj E).hom := by
    change Etale (integerMap F E ≫ (baseIntegerIso F).inv)
    infer_instance
  have hsur : Surjective (coverObj E).hom := by
    change Surjective (integerMap F E ≫ (baseIntegerIso F).inv)
    infer_instance
  let r (i : Fin (Module.finrank F E)) := φ (ψ (galoisIndexEquiv F E i))
  have hr (i j) : r (integerIndexMul F E i j) = r i * r j := by
    simp only [r, galoisIndexEquiv_integerIndexMul, map_mul]
  obtain ⟨d, hd⟩ := exists_transition (integerMap F E) (baseIntegerIso F).inv
    (integerComponent F E hE) (integerBaseAut F E) (integerComponent_fst F E hE)
    (integerComponent_snd F E hE) (integerIndexMul F E) (integerBaseAut_comp F E) r hr
  let P := d.torsor hsur.surj
  let f := genericLift E
  refine ⟨P, P.F.map f.op d.taut, ?_, ?_⟩
  · intro σ
    obtain ⟨i, hi⟩ := (galoisIndexEquiv F E).surjective (σ.restrictNormal E)
    have e := hd f (galoisOver σ ≫ f) i (genericLift_action E σ i hi)
    have h := d.taut_map hsur.surj f (galoisOver σ ≫ f)
    rw [e, show r i = φ (π.proj σ) by unfold r; rw [hi, hψ]] at h
    rw [← Functor.map_comp_apply]
    exact h
  · obtain ⟨k', hk', ha, ⟨f'⟩⟩ := exists_field_section (coverObj E) (Spec.algebraMap ↥𝒪[F] 𝓀[F])
    exact ⟨k', hk', ha, ⟨P.F.map f'.op d.taut⟩⟩

end Langlands.Endoscopy.Weighted.LocalModel
