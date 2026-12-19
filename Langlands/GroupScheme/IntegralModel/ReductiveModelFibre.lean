import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # The generic fibre of a reductive model over a nonarchimedean local field -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped ValuativeRel

namespace Langlands.GroupScheme

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A group over a nonarchimedean local field with a reductive integral model is smooth. -/
theorem smooth_of_isReductive_model (M : LocalFieldIntegralModel F G) (h : IsReductive M.group) :
    Smooth G.X.hom := by
  have : Smooth M.group.X.hom := h.smooth
  have : Smooth M.genericFibre.X.hom :=
    inferInstanceAs (Smooth (pullback.snd M.group.X.hom (Spec.algebraMap ↥𝒪[F] F)))
  have he : G.X.hom = M.genericIso.inv.hom.hom.left ≫ M.genericFibre.X.hom :=
    M.genericIso.inv.hom.hom.w.symm
  rw [he]
  set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
  infer_instance

/-- A group over a nonarchimedean local field with a reductive integral model is connected
reductive. -/
theorem isConnectedReductive_of_isReductive_model (M : LocalFieldIntegralModel F G)
    (h : IsReductive M.group) : IsConnectedReductive G :=
  (h.isConnectedReductive_baseChange _).of_iso M.genericIso.symm

end Langlands.GroupScheme
