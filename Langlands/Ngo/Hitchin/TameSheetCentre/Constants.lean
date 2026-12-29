import Mathlib.AlgebraicGeometry.Scheme
import Langlands.Ngo.Local.TameCentreImage

/-! # Central values on a tame sheet -/

noncomputable section
universe u w
open CategoryTheory AlgebraicGeometry
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

namespace Langlands.Ngo.Hitchin
open Local
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k F : Type u} [Field k] [Field F] [Algebra (PowerSeries k) F]

local notation "π₀" => Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k))
local notation "t" => Spec.algebraMap (PowerSeries k) F

private lemma discConstant (x : kˣ) :
    Units.map (Scheme.ΓSpecIso (.of F)).hom.hom.toMonoidHom (Units.map (t ≫ π₀).appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (.of k)).inv.hom.toMonoidHom x)) =
      tameConstant k F x := by
  have he : (Scheme.ΓSpecIso (.of k)).inv ≫ (t ≫ π₀).appTop ≫
      (Scheme.ΓSpecIso (.of F)).hom =
      CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k) ≫
      CommRingCat.ofHom (algebraMap (PowerSeries k) F) := by
    rw [Spec.algebraMap, ← Spec.map_comp, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact Units.ext (congrArg (fun g => g.hom x.val) he)

variable [Algebra (LaurentSeries k) F] [IsScalarTower (PowerSeries k) (LaurentSeries k) F]

/-- Constant values on all lattice elements give the underlying tame central character. -/
lemma discTameCentre (R : BasedDatum.{w,u,u}) (s : R.datum.weylGroup)
    (σ : F ≃ₐ[LaurentSeries k] F) (ψ : Multiplicative (R.X ⧸ Q R) →* kˣ)
    (v : Multiplicative R.X →* Γ(Spec (.of F), ⊤)ˣ)
    (hv : ∀ m : R.X, v (.ofAdd m) = Units.map (t ≫ π₀).appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (.of k)).inv.hom.toMonoidHom
        (ψ (.ofAdd ((Q R).mkQ m))))) :
    (Units.map (Scheme.ΓSpecIso (.of F)).hom.hom.toMonoidHom).comp v = (tameCentre R s σ ψ).val := by
  apply MonoidHom.ext
  intro x
  change Units.map (Scheme.ΓSpecIso (.of F)).hom.hom.toMonoidHom (v (.ofAdd x.toAdd)) =
    tameConstant k F (ψ (.ofAdd ((Q R).mkQ x.toAdd)))
  rw [hv, discConstant]

end Langlands.Ngo.Hitchin
