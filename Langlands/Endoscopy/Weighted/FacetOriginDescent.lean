import Langlands.Endoscopy.Weighted.FacetOriginAverage
import Langlands.Endoscopy.Weighted.FacetOriginInertiaFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusFixedProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.Endoscopy.Weighted.TameFrobenius

/-! # Lifting fixed points of the split special fibre to the full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 70000

namespace OriginFibre

variable {F : Type u} [Field F]
local notation "K" => SeparableClosure F

/-- Each geometric point of an affine group locally of finite type is fixed
by an open subgroup of the absolute Galois group. -/
theorem isOpen_point_stabilizer (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (x : GeometricLie.Points K G) :
    IsOpen (MulAction.stabilizer Gal(K/F) x : Set Gal(K/F)) := by
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : ULift.{u} Unit => GaloisPoint.coordinates F G K x)
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) E.fixingSubgroup_isOpen
  rw [MulAction.mem_stabilizer_iff]
  apply (GaloisPoint.coordinates F G K).injective
  change GaloisPoint.coordinates F G K (GaloisPoint.conjugate F K G σ x) = _
  apply AlgHom.ext
  intro a
  rw [GaloisPoint.coordinates_conjugate]
  exact DFunLike.congr_fun (hfix σ hσ ⟨()⟩) a

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
    {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W} {Γ : GeometricGrading t v w}
    {N : ℕ} (M : C.OriginModel Γ.S)
    {z : GeometricLie.Points (AlgebraicClosure k) Γ.S.G}

/-- The correction cancels the Galois action on the conjugating element. -/
private theorem smul_mem_fibre {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (ht : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ)
    (he : ∀ a b, M.IsGaloisImage σ (C.originCorrection h σ) a b → M.reduce a = z → M.reduce b = z)
    (x) (hx : x ∈ fibre M h z) : σ • x ∈ fibre M h z := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb⟩ := M.exists_isGaloisImage ht hσ hv hh a
  refine ⟨b, he a b hb ha, ?_⟩
  apply (sectionsEquiv C.G).symm.injective
  rw [MulEquiv.symm_apply_apply]
  unfold Chart.OriginModel.IsGaloisImage at hb
  rw [hb, hax, MulEquiv.symm_apply_apply]
  change (C.point h * (Lie.affineMap C.G σ.toAlgHom (C.point h))⁻¹) *
    Lie.affineMap C.G σ.toAlgHom (C.point h * x * (C.point h)⁻¹) *
      (C.point h * (Lie.affineMap C.G σ.toAlgHom (C.point h))⁻¹)⁻¹ =
        C.point h * Lie.affineMap C.G σ.toAlgHom x * (C.point h)⁻¹
  rw [map_mul, map_mul, map_inv]
  group

/-- Fixed points of the grading give stable shifted fibres. -/
theorem stable {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hg : WaldspurgerGood N (ringChar k)) (hrk : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : t.Position v)
    (hd : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) (hΓ : Γ.Standard)
    (hh : C.Shift v h) (hz : z ∈ Γ.FixedPoints) :
    ∀ g : Gal(K/F), ∀ x ∈ fibre M h z, g • x ∈ fibre M h z := by
  have hI (g : Gal(K/F)) (hi : g ∈ separableInertia F) :
      ∀ x ∈ fibre M h z, g • x ∈ fibre M h z := by
    obtain ⟨σ, τ, hτ, hσ, hγ⟩ := exists_operator B g
    have hop : τ.RealizedBy B g := ⟨σ, hτ, hσ⟩
    apply smul_mem_fibre M ht hv hh hop
    intro a b hb ha
    have he := hγ.trans ((B.residueAut_eq_one_iff _).mpr hi)
    exact (M.reduce_of_isGaloisImage_inertia hg hrk ht hv hd hΓ hh hop he a b hb
      (by rw [ha]; exact hz.1)).trans ha
  obtain ⟨Fr, hFr⟩ := TameOperator.exists_realizedBy B (frobeniusOperator k)
  have hF : ∀ x ∈ fibre M h z, Fr • x ∈ fibre M h z := by
    apply smul_mem_fibre M ht hv hh hFr
    intro a b hb ha
    rw [M.reduce_conj_frobenius ht hv hΓ hFr hh a b hb, ha]
    exact hz.2
  have hFn (n : ℕ) (x) (hx : x ∈ fibre M h z) : Fr ^ n • x ∈ fibre M h z := by
    induction n with
    | zero => rwa [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul]; exact hF _ ih
  obtain ⟨σ, hσ, hFrσ⟩ := hFr
  have hres := ((B.realizes_iff _ σ Fr (fun a => (hFrσ a).symm)).mp hσ).1
  have hden := (isFrobeniusLift_of_arithmetic F Fr
    ((B.residueAut_eq_arithmetic_iff_absolute Fr).mp hres)).1
  intro g x hx
  let T := MulAction.stabilizer Gal(K/F) x
  let U : Set Gal(K/F) := (fun s => g⁻¹ * s) ⁻¹' (T : Set Gal(K/F))
  have ho : IsOpen U := (isOpen_point_stabilizer C.G x).preimage (continuous_const.mul continuous_id)
  have hne : U.Nonempty := ⟨g, show g⁻¹ * g ∈ T by rw [inv_mul_cancel]; exact T.one_mem⟩
  obtain ⟨s, hs, n, i, rfl⟩ := hden.inter_open_nonempty U ho hne
  have hfix : (g⁻¹ * (Fr ^ n * i.val)) • x = x := MulAction.mem_stabilizer_iff.mp hs
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at hfix
  rw [← hfix]
  exact hFn _ _ (hI i.val i.property _ hx)

end OriginFibre

theorem originSurjective_of_parameters (hparams : OriginFibre.TameParametersStatement.{i,x,y,r,u}) :
    OriginSurjectiveStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hg hrk hn ht hv hd Γ hΓ M h hle hh z hz
  have hs := OriginFibre.stable M hg hrk ht hv hd hΓ hh hz
  obtain ⟨p⟩ := hparams hg hrk hn ht hv Γ.S Γ.norm M h hh z (OriginFibre.fibre_nonempty M h z) hs
  obtain ⟨x, hx, hfix⟩ := p.exists_fixed P hs
  exact OriginFibre.exists_fixer_of_fixed M hle hh hx hfix

end Langlands.Endoscopy.Weighted.Facet
