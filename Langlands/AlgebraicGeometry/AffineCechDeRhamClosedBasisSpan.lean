import Langlands.AlgebraicGeometry.AffineCechDeRhamMorphismCorrection
import Langlands.Cohomology.AbelianSheafCechH1

/-! # A closed differential frame generates the Hodge step over a constant base -/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {U : Scheme.AffineOpenCover.{u} X}

private lemma exists_scalar_of_compatible (hconst : Function.Surjective f.appTop.hom)
    (a : C0 f U) (ha : cechD U (functions f) 0 a = 0) :
    ∃ r : R, ∀ σ : Fin 1 → U.I₀, a σ = algebraMap R (tupleSections f U σ) r := by
  let P := (functions f) ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  have hP : TopCat.Presheaf.IsSheaf P := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    change TopCat.Presheaf.IsSheaf (X.presheaf ⋙ forget CommRingCat)
    exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) _).mp X.sheaf.property
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨P, hP⟩
  obtain ⟨s, hs⟩ := Langlands.Cohomology.AbelianSheafCechH1.exists_globalCochain_eq
    (coverOpens U) F U.openCover.iSup_opensRange.ge a ha
  obtain ⟨r, hr⟩ := hconst (show Γ(X, ⊤) from s)
  let ψ := Scheme.ΓSpecIso (CommRingCat.of R)
  refine ⟨ψ.hom.hom r, fun σ => ?_⟩
  have he : ψ.inv.hom (ψ.hom.hom r) = r := Iso.hom_inv_id_apply ψ r
  have hσ := congrFun hs σ
  change (X.presheaf.map (homOfLE le_top : inter (coverOpens U) σ ⟶ ⊤).op).hom s = a σ at hσ
  rw [← hσ, ← hr]
  change (f.appTop ≫ X.presheaf.map (homOfLE le_top : inter (coverOpens U) σ ⟶ ⊤).op).hom r =
    (f.appLE ⊤ (inter (coverOpens U) σ) le_top).hom (ψ.inv.hom (ψ.hom.hom r))
  rw [he]
  rfl

namespace ClosedFormBasis

variable {κ : Type u} (e : ClosedFormBasis f U κ)

private lemma basis_restrict {p q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin (p + 1) → Fin (q + 1)) (k : κ) :
    mapOne (restrictSections f U τ θ) (e.basis (τ ∘ θ) k) = e.basis τ k := by
  rw [e.basis_apply (τ ∘ θ) 0, e.basis_apply τ (θ 0)]
  let P := oneForms f
  let γ : Fin 1 → Fin (p + 1) := fun _ => 0
  let d := inter_le_comp (U := coverOpens U) (τ ∘ θ) γ
  let d' := inter_le_comp (U := coverOpens U) τ θ
  change (P.map (homOfLE d').op) ((P.map (homOfLE d).op) ((e.forms k).val (τ ∘ θ ∘ γ))) = _
  rw [← ConcreteCategory.comp_apply, ← P.map_comp]
  rfl

/-- On a single chart the frame is given by the section of the corresponding closed form. -/
lemma basis_chart (σ : Fin 1 → U.I₀) (k : κ) : e.basis σ k = (e.forms k).val σ := by
  rw [e.basis_apply σ (0 : Fin 1)]
  let P := (oneForms f) ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let γ : Fin 1 → Fin 1 := fun _ => 0
  have hσ : σ ∘ γ = σ := funext fun i => by fin_cases i; rfl
  change Langlands.Cohomology.Cech.res (P := P) (inter_le_comp (U := coverOpens U) σ γ)
    ((e.forms k).val (σ ∘ γ)) = (e.forms k).val σ
  rw [Langlands.Cohomology.Cech.res_congr P (coverOpens U) hσ (e.forms k).val _ le_rfl,
    Langlands.Cohomology.Cech.res_self]

variable [Fintype κ]

/-- The chartwise function cochain of the coefficient of a closed form in
one vector of the supplied closed frame. -/
def coefficients (c : closedForms f U) (k : κ) : C0 f U :=
  fun σ => (e.basis σ).equivFun (c.val σ) k

private lemma restrict_coefficients (c : closedForms f U) (k : κ)
    (τ : Fin 2 → U.I₀) (θ : Fin 1 → Fin 2) :
    restrictCochain (functions f) (e.coefficients c k) τ θ =
      (e.basis τ).equivFun (restrictCochain (oneForms f) c.val τ θ) k := by
  let σ := τ ∘ θ
  let a := restrictSections f U τ θ
  let z : Ω[(tupleSections f U σ)⁄R] := c.val σ
  change a ((e.basis σ).equivFun z k) = (e.basis τ).equivFun (mapOne a z) k
  have h : mapOne a z = ∑ j, a ((e.basis σ).equivFun z j) • e.basis τ j := by
    conv_lhs => rw [← (e.basis σ).sum_equivFun z, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(mapOne a).map_smulₛₗ, e.basis_restrict τ θ]
    rfl
  rw [h, ← (e.basis τ).equivFun_symm_apply, LinearEquiv.apply_symm_apply]

/-- Each coefficient of a compatible closed form agrees on chart overlaps. -/
lemma coefficients_compatible (c : closedForms f U) (k : κ) :
    cechD U (functions f) 0 (e.coefficients c k) = 0 := by
  have hc : cechD U (oneForms f) 0 c.val = 0 := c.property.1
  funext τ
  rw [cechD_zero_eq_sub_restrict, e.restrict_coefficients, e.restrict_coefficients]
  have h := congrFun hc τ
  rw [cechD_zero_eq_sub_restrict] at h
  have h' : restrictCochain (oneForms f) c.val τ (fun _ => 1) =
      restrictCochain (oneForms f) c.val τ (fun _ => 0) := sub_eq_zero.mp h
  rw [h', sub_self]
  rfl

/-- On a scheme with constant global functions every compatible closed form
is a linear combination of the frame vectors over the base ring. -/
theorem span_closedForms (hconst : Function.Surjective f.appTop.hom) :
    Submodule.span R (Set.range e.forms) = ⊤ := by
  classical
  apply top_unique
  intro c _
  choose r hr using fun k => exists_scalar_of_compatible hconst
    (e.coefficients c k) (e.coefficients_compatible c k)
  have hc : c = ∑ k, r k • e.forms k := by
    apply Subtype.ext
    funext σ
    have h := ((e.basis σ).sum_equivFun (c.val σ)).symm
    change c.val σ = ((∑ k, r k • e.forms k : closedForms f U).val) σ
    rw [show (∑ k, r k • e.forms k : closedForms f U).val =
      ∑ k, r k • (e.forms k).val from map_sum (closedForms f U).subtype _ _]
    rw [Finset.sum_apply]
    refine h.trans (Finset.sum_congr rfl (fun k _ => ?_))
    rw [show (e.basis σ).equivFun (c.val σ) k = algebraMap R (tupleSections f U σ) (r k) from hr k σ,
      e.basis_chart σ k]
    exact IsScalarTower.algebraMap_smul (tupleSections f U σ) _ _
  rw [hc]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

variable [Smooth f] [IsSeparated f] [Finite U.I₀]

theorem span_hodgeF1 (hconst : Function.Surjective f.appTop.hom) :
    Submodule.span R (Set.range (closedFormClass f U ∘ e.forms)) = hodgeF1 f U := by
  rw [Set.range_comp, ← Submodule.map_span, e.span_closedForms hconst, Submodule.map_top]
  rfl

end ClosedFormBasis

end Langlands.AlgebraicGeometry.AffineCechDeRham
