import Langlands.Stabilization.Elliptic.FirstObstructionDiscrepancy
import Langlands.Stabilization.Elliptic.FirstObstructionLocallyConstant
import Langlands.Stabilization.Elliptic.FirstObstructionVanishing

/-! # Galois conjugation of the regular datum over the geometric adeles -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GroupScheme.TensorGaloisPoint

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

/-- For the Krull topology, the orbit map `σ ↦ σ(x)` of a tensor-valued point of an affine group
of finite type is locally constant. -/
theorem conjugate_isLocallyConstant (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A]
    [Algebra k A] [Algebra.IsAlgebraic k K] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (x : Lie.AffinePoints G (K ⊗[k] A)) :
    IsLocallyConstant (fun σ : K ≃ₐ[k] K => conjugate k K A G σ x) := by
  obtain ⟨E, _, hfix⟩ := exists_conjugate_eq k K A G x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ho : IsOpen ((fun τ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set (K ≃ₐ[k] K))) :=
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with τ hτ
  have he : conjugate k K A G (σ⁻¹ * τ) x = x := hfix _ hτ
  simpa only [← conjugate_mul, mul_inv_cancel_left] using congrArg (conjugate k K A G σ) he

end Langlands.GroupScheme.TensorGaloisPoint

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace RegularDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

variable (F) in
/-- Conjugating the first tensor factor is compatible with the structure map to `Spec F̄`. -/
theorem conjugate_adelicStructure (σ : Γ) :
    (algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (TensorGaloisPoint.coefficientConjugate F K (Adeles F) σ)).op ≫
      adelicStructure F =
      adelicStructure F ≫ (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- Conjugation commutes with every homomorphism of group schemes on geometric adelic points. -/
theorem conjugate_affinePointsTarget {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ H')
    (σ : Γ) (x : OverAdeles F H) :
    TensorGaloisPoint.conjugate F K (Adeles F) H' σ (H.affinePointsTarget f (CommAlgCat.of F B) x) =
      H.affinePointsTarget f (CommAlgCat.of F B) (TensorGaloisPoint.conjugate F K (Adeles F) H σ x) := by
  simp only [affinePointsTarget_apply, TensorGaloisPoint.conjugate, Lie.affineMap_apply,
    Category.assoc]

theorem conjugate_derivedImage (σ : Γ) (x : OverAdeles F r.D) :
    TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage x) =
      r.derivedImage (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ x) :=
  conjugate_affinePointsTarget r.d σ x

/-- The discrepancy relation `σψ = Int(d h) ψ σ` on points over the geometric adeles. -/
theorem conjugate_adelicIso (hG : IsConnectedReductive G) {σ : Γ} {h : Lie.AffinePoints r.D K}
    (hh : r.IsDiscrepancy σ h) (x : OverAdeles F r.G₀) :
    TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.adelicIso x) =
      r.derivedImage (geometricDiagonal F r.D h) *
        r.adelicIso (TensorGaloisPoint.conjugate F K (Adeles F) r.G₀ σ x) *
        (r.derivedImage (geometricDiagonal F r.D h))⁻¹ := by
  have key := r.discrepancy_comp hG hh (adelicStructure F)
    (TensorGaloisPoint.conjugate F K (Adeles F) r.G₀ σ x)
  rw [← conjugate_adelicStructure] at key
  have e : TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.adelicIso x) =
      r.ψ.toFun ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
        (TensorGaloisPoint.coefficientConjugate F K (Adeles F) σ)).op ≫ adelicStructure F)
        (TensorGaloisPoint.conjugate F K (Adeles F) r.G₀ σ x) :=
    (r.ψ.naturality _ (adelicStructure F) x).symm
  rw [e, key]
  simp only [derivedImage, affinePointsTarget_apply, geometricDiagonal_apply, Category.assoc]
  rfl

/-- The points of the maximal torus over the geometric adeles, mapped to `G` by `ψ`. -/
def torusImage : OverAdeles F r.a.torus.toGrp →* OverAdeles F G :=
  r.adelicIso.toMonoidHom.comp
    (GroupScheme.affinePointsTarget r.a.torus.toGrp r.a.inclusion (CommAlgCat.of F B))

theorem torusImage_apply (x : OverAdeles F r.a.torus.toGrp) :
    r.torusImage x = r.adelicIso (x ≫ r.a.inclusion.hom.hom) := rfl

theorem torusImage_injective : Function.Injective r.torusImage := by
  intro x y hxy
  rw [torusImage_apply, torusImage_apply, r.adelicIso.injective.eq_iff] at hxy
  have := r.mono_inclusion
  exact (cancel_mono _).1 hxy

theorem torusImage_commute (x y : OverAdeles F r.a.torus.toGrp) :
    r.torusImage x * r.torusImage y = r.torusImage y * r.torusImage x := by
  rw [← map_mul, ← map_mul, mul_comm]

/-- The transport of the simply connected torus factors through the maximal torus. -/
theorem transport_eq_torusImage (t : OverAdeles F r.a.scTorus.toGrp) :
    r.transport t = r.torusImage (GroupScheme.affinePointsTarget r.a.scTorus.toGrp
      (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B) t) := by
  rw [transport_apply, torusImage_apply]
  rfl

/-- The discrepancy relation on the image of the maximal torus. -/
theorem conjugate_torusImage (hG : IsConnectedReductive G) {σ : Γ} {h : Lie.AffinePoints r.D K}
    (hh : r.IsDiscrepancy σ h) (x : OverAdeles F r.a.torus.toGrp) :
    TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.torusImage x) =
      r.derivedImage (geometricDiagonal F r.D h) *
        r.torusImage (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ x) *
        (r.derivedImage (geometricDiagonal F r.D h))⁻¹ := by
  rw [torusImage_apply, r.conjugate_adelicIso hG hh, torusImage_apply]
  congr 3

/-- Two lifts of the discrepancy of the same Galois automorphism differ, over `F̄`, by the image
of a point of the simply connected torus. -/
theorem exists_scTorus_of_isDiscrepancy (hr : r.IsRegularElliptic) {σ : Γ}
    {h h' : Lie.AffinePoints r.D K} (hh : r.IsDiscrepancy σ h) (hh' : r.IsDiscrepancy σ h') :
    ∃ ε : Lie.AffinePoints r.a.scTorus.toGrp K,
      (h⁻¹ * h') ≫ r.d.hom.hom = r.ψ.toFun (𝟙 _) ((ε ≫ (subgroupIntersectionSnd
        (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
          r.a.inclusion.hom.hom) := by
  have e := hh (extendSection F r.G₀ K r.γ₀)
  have e' := hh' (extendSection F r.G₀ K r.γ₀)
  rw [affineMap_extendSection] at e e'
  set u := r.D.affinePointsTarget r.d (CommAlgCat.of F K) h with hu
  set u' := r.D.affinePointsTarget r.d (CommAlgCat.of F K) h' with hu'
  have e2 : u * r.geometricPoint * u⁻¹ = u' * r.geometricPoint * u'⁻¹ := e.symm.trans e'
  have hc : (u⁻¹ * u') * r.geometricPoint = r.geometricPoint * (u⁻¹ * u') := by
    calc (u⁻¹ * u') * r.geometricPoint = u⁻¹ * (u' * r.geometricPoint * u'⁻¹) * u' := by group
      _ = u⁻¹ * (u * r.geometricPoint * u⁻¹) * u' := by rw [e2]
      _ = r.geometricPoint * (u⁻¹ * u') := by group
  obtain ⟨w, hw⟩ := (r.commute_geometricPoint_iff_closure hr.2.2.2.2.2.1 _).1 hc
  have hv : (h⁻¹ * h') ≫ r.d.hom.hom = u⁻¹ * u' := by
    change r.D.affinePointsTarget r.d (CommAlgCat.of F K) (h⁻¹ * h') = _
    rw [map_mul, map_inv]
  obtain ⟨s, hs⟩ := r.exists_scTorus hr.2.2.1 hr.2.1 hr.2.2.2.1 (𝟙 _) w (h⁻¹ * h')
    (hv.trans hw.symm)
  exact ⟨s, by rw [hs]; exact hv.trans hw.symm⟩

/-- Over the geometric adeles, two lifts of the discrepancy of the same Galois automorphism differ
by the transport of a diagonal point of the simply connected torus. -/
theorem exists_transport_eq_of_isDiscrepancy (hr : r.IsRegularElliptic) {σ : Γ}
    {h h' : Lie.AffinePoints r.D K} (hh : r.IsDiscrepancy σ h) (hh' : r.IsDiscrepancy σ h') :
    ∃ ε : Lie.AffinePoints r.a.scTorus.toGrp K,
      (r.derivedImage (geometricDiagonal F r.D h))⁻¹ *
          r.derivedImage (geometricDiagonal F r.D h') =
        r.transport (geometricDiagonal F r.a.scTorus.toGrp ε) := by
  obtain ⟨ε, hε⟩ := r.exists_scTorus_of_isDiscrepancy hr hh hh'
  refine ⟨ε, ?_⟩
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, transport_apply]
  have e1 : r.derivedImage (geometricDiagonal F r.D (h⁻¹ * h')) =
      geometricDiagonal F G ((h⁻¹ * h') ≫ r.d.hom.hom) := by
    simp only [derivedImage, affinePointsTarget_apply, geometricDiagonal_apply, Category.assoc]
  rw [e1, hε, ← adelicIso_geometricDiagonal]
  congr 1

end RegularDatum

end Langlands.Stabilization.Elliptic
