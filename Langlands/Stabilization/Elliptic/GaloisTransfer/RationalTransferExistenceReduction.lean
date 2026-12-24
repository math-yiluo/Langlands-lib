import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique

/-! # Reduction of the rational transfer to its five steps -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F

/-- Following an admissible isomorphism by a torus isomorphism whose dual is realized by
conjugation in the dual group gives an admissible isomorphism. -/
theorem admissibleVia_trans (M : DualModel F G L) (A : GaloisEllipticTriple F L) {b : Choice F A.H}
    {a a' : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a'.torus}
    {x x' : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (hx' : x' ∈ L.dual)
    (he : ∀ z, x' * M.embed a' z * x'⁻¹ = M.embed a (dualPullback a a' e.hom z)) :
    AdmissibleVia M A b a' (f ≪≫ e) (x'⁻¹ * x) := by
  refine ⟨L.dual.mul_mem (L.dual.inv_mem hx') h.1, fun z => ?_⟩
  show x'⁻¹ * x * A.model.embed b (dualPullback b a' (f.hom ≫ e.hom) z) * (x'⁻¹ * x)⁻¹ =
    M.embed a' z
  rw [← dualPullback_comp b a a' f.hom e.hom z]
  have h2 : x * A.model.embed b (dualPullback b a f.hom (dualPullback a a' e.hom z)) * x⁻¹ =
      M.embed a (dualPullback a a' e.hom z) := h.2 _
  rw [← he z] at h2
  calc x'⁻¹ * x * A.model.embed b (dualPullback b a f.hom (dualPullback a a' e.hom z)) *
        (x'⁻¹ * x)⁻¹
      = x'⁻¹ * (x * A.model.embed b (dualPullback b a f.hom (dualPullback a a' e.hom z)) *
          x⁻¹) * x' := by group
    _ = x'⁻¹ * (x' * M.embed a' z * x'⁻¹) * x' := by rw [h2]
    _ = M.embed a' z := by group

/-- The five steps give the rational transfer. -/
theorem rationalTransferExistenceReduction : RationalTransferExistenceReductionStatement := by
  intro hA hB1 hB2 hD hE F _ _ G L M hqs hsc A r hr
  obtain ⟨a, f, x, hadm, hcent⟩ := hr
  have hstab := hA M A r.a r.t a f x hadm
  obtain ⟨γ₀, g, hg⟩ := hB1 hqs hsc a
    (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
      a.inclusion) (rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) r.a.torus.toGrp r.t)))
    hcent hstab
  obtain ⟨a', t', hγ, hcent', e, hconj, he⟩ := hB2 hqs.isConnectedReductive a _ hcent γ₀ g hg
  obtain ⟨x', hx', hx'e⟩ := (M.compare a a' e).mp ⟨g, hconj⟩
  have hadm' := admissibleVia_trans M A hadm hx' hx'e
  have hpt : rationalPoints.map (CommGroupScheme.groupHom (f ≪≫ e).hom)
        (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) r.a.torus.toGrp r.t) =
      baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) a'.torus.toGrp t' := by
    rw [← he]
    rfl
  rw [← hγ] at hcent'
  obtain ⟨f₀, hf₀, hf₀t⟩ := hD M A r.a r.t a' t' hcent' (f ≪≫ e) (x'⁻¹ * x) hadm' hpt
  have hadm₀ : AdmissibleVia M A r.a a'
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso f₀)
      (x'⁻¹ * x) := by
    rw [hf₀]
    exact hadm'
  exact ⟨⟨a', t', hE M hqs hsc A r.a a' f₀ _ hadm₀ r.elliptic, hcent'⟩, f₀, x'⁻¹ * x, hf₀t,
    hadm₀⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer
