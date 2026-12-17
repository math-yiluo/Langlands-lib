import Langlands.Representation.RealReductive.VoganExteriorGrade

/-! # An equivariant volume form on the compact nilradical -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open VoganLieResolution RealGrading LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} (Q : VoganThetaParabolic R)
local notation "Z" => γ.compactGradingPoint
local notation "B" => Q.levi.group.maximalCompact
local notation "ρ" => R.compactPair.ad
local notation "j" => Q.levi.compactInclusion
local notation "P" => nonnegativePart (ad ℂ R.kAlgebra (-γ.compactGradingPoint))

/-- Inclusion of the compact nilradical into the compact algebra. -/
def compactNilIncl : Q.compactNilradical →ₗ[ℂ] R.kAlgebra :=
  Q.compactNilSpace.subtype.comp Q.compactNilEquiv.symm.toLinearMap

theorem compactNilIncl_action (k : B) (y : Q.compactNilradical) :
    Q.compactNilIncl (Q.compactNilAction k y) = ρ (j k) (Q.compactNilIncl y) := rfl

/-- Basis fixing a normalization of the determinant line. -/
def compactNilBasis : Module.Basis (Fin Q.degree) ℂ Q.compactNilradical :=
  Module.finBasisOfFinrankEq ℂ _ Q.degree_eq_finrank.symm

/-- The tuple of basis vectors viewed in the compact algebra. -/
def compactNilTuple : Fin Q.degree → R.kAlgebra := Q.compactNilIncl ∘ Q.compactNilBasis

theorem compactNilTuple_eval {V : Type t} [AddCommGroup V] [Module ℂ V]
    (F : R.kAlgebra [⋀^Fin Q.degree]→ₗ[ℂ] V) (x : Fin Q.degree → Q.compactNilradical) :
    F (Q.compactNilIncl ∘ x) = Q.compactNilBasis.det x • F Q.compactNilTuple := by
  let H := F.compLinearMap Q.compactNilIncl
  have he : H = Q.compactNilBasis.det.smulRight (H Q.compactNilBasis) := by
    refine Q.compactNilBasis.ext_alternating fun i hi => ?_
    let s := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change H (Q.compactNilBasis ∘ s) =
      (Q.compactNilBasis.det.smulRight (H Q.compactNilBasis)) (Q.compactNilBasis ∘ s)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
    change _ = _ • (Q.compactNilBasis.det Q.compactNilBasis • H Q.compactNilBasis)
    rw [Module.Basis.det_self,one_smul]
  exact DFunLike.congr_fun he x

theorem compactNilTuple_action {V : Type t} [AddCommGroup V] [Module ℂ V]
    (F : R.kAlgebra [⋀^Fin Q.degree]→ₗ[ℂ] V) (k : B) :
    F (fun i => ρ (j k) (Q.compactNilTuple i)) =
      LinearMap.det (Q.compactNilAction k) • F Q.compactNilTuple := by
  have he := Q.compactNilTuple_eval F (Q.compactNilAction k ∘ Q.compactNilBasis)
  rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one] at he
  exact he

namespace HasRootGeometry
variable {Q} (h : Q.HasRootGeometry γ.cartan γ.weight)
include h

theorem compactNil_isCompl : IsCompl Q.compactNilSpace (P) := by
  rw [h.compactNil_eq_positive]
  refine ⟨disjoint_positivePart_nonnegativePart_neg _,codisjoint_iff_le_sup.mpr ?_⟩
  obtain ⟨_,_,b,_,d,_,_,_,hd,_,_,_⟩ := joint_compact_bases γ.gradingGenerator
    γ.gradingGenerator (lie_self _)
  change IsRealAdBasis (Z) b d at hd
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge 0 (d i) with hi|hi
  · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (⟨d i,hi⟩ : {r : ℝ // 0 < r})
      (Module.End.mem_eigenspace_iff.mpr (hd i)))
  · apply Submodule.mem_sup_right
    apply Submodule.mem_iSup_of_mem (⟨-d i,neg_nonneg.mpr hi⟩ : {r : ℝ // 0 ≤ r})
    rw [Module.End.mem_eigenspace_iff,ad_apply,neg_lie,hd,Complex.ofReal_neg,neg_smul]

/-- The projection along the nonpositive grades. -/
def compactNilProjection : R.kAlgebra →ₗ[ℂ] Q.compactNilradical :=
  Q.compactNilEquiv.toLinearMap.comp (Submodule.projectionOnto _ _ h.compactNil_isCompl)

theorem compactNilProjection_incl (x : Q.compactNilradical) :
    h.compactNilProjection (Q.compactNilIncl x) = x := by
  unfold compactNilProjection compactNilIncl
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    Submodule.projectionOnto_apply_left,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

theorem compactNilProjection_nonpos {x : R.kAlgebra} (hx : x ∈ (P)) :
    h.compactNilProjection x = 0 := by
  unfold compactNilProjection
  rw [LinearMap.comp_apply,(Submodule.projectionOnto_apply_eq_zero_iff h.compactNil_isCompl).mpr hx,
    map_zero]

private theorem ad_nonpos (k : B) {x : R.kAlgebra} (hx : x ∈ (P)) : ρ (j k) x ∈ (P) := by
  unfold nonnegativePart at hx
  induction hx using Submodule.iSup_induction' with
  | mem a y hy =>
    apply Submodule.mem_iSup_of_mem a
    rw [Module.End.mem_eigenspace_iff,ad_apply] at hy ⊢
    have he := R.compactPair.ad_lie (j k) (-(Z)) y
    rw [hy,map_smul,map_neg,h.fixes_grading] at he
    exact he.symm
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem compactNilProjection_action (k : B) (x : R.kAlgebra) :
    h.compactNilProjection (ρ (j k) x) = Q.compactNilAction k (h.compactNilProjection x) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (h.compactNil_isCompl.sup_eq_top.ge (show x ∈ (⊤ : Submodule ℂ R.kAlgebra) from trivial))
  obtain ⟨a,ha⟩ := Q.compactNilEquiv.symm.surjective ⟨y,hy⟩
  have he : y = Q.compactNilIncl a := congrArg Subtype.val ha.symm
  rw [he,map_add,map_add,← Q.compactNilIncl_action,h.compactNilProjection_incl,
    h.compactNilProjection_nonpos (h.ad_nonpos k hz),map_add,h.compactNilProjection_incl,
    h.compactNilProjection_nonpos hz,add_zero,add_zero]

/-- The determinant in the chosen compact nilradical basis after projection. -/
def volume : R.kAlgebra [⋀^Fin Q.degree]→ₗ[ℂ] ℂ :=
  Q.compactNilBasis.det.compLinearMap h.compactNilProjection

theorem volume_basis : h.volume Q.compactNilTuple = 1 := by
  change Q.compactNilBasis.det (fun i => h.compactNilProjection
    (Q.compactNilIncl (Q.compactNilBasis i))) = 1
  simp only [h.compactNilProjection_incl,Module.Basis.det_self]

theorem volume_horizontal (x : Fin Q.degree → R.kAlgebra) (i : Fin Q.degree)
    (hx : x i ∈ LinearMap.range Q.compactLieInclusion.toLinearMap) : h.volume x = 0 := by
  apply Q.compactNilBasis.det.map_coord_zero (m := h.compactNilProjection ∘ x) i
  apply h.compactNilProjection_nonpos
  rw [h.compactLevi_eq_ker,LinearMap.mem_ker,ad_apply] at hx
  rw [nonnegativePart_eq]
  apply Submodule.mem_sup_left
  rw [LinearMap.mem_ker,ad_apply,neg_lie,hx,neg_zero]

theorem volume_action (k : B) (x : Fin Q.degree → R.kAlgebra) :
    h.volume (fun i => ρ (j k) (x i)) = LinearMap.det (Q.compactNilAction k) * h.volume x := by
  change Q.compactNilBasis.det (fun i => h.compactNilProjection (ρ (j k) (x i))) = _
  simp only [h.compactNilProjection_action]
  exact Q.compactNilBasis.det_comp (Q.compactNilAction k) (h.compactNilProjection ∘ x)

end HasRootGeometry
end Langlands.RealReductive.VoganThetaParabolic
