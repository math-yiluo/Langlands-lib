import Langlands.Stabilization.Local.Weighted.CoverDualStatement
import Langlands.Stabilization.Local.Weighted.CoverActionStatement

/-! # The isotypic projection for a central covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- Inclusion of distributions supported on the star image. -/
def includeImage : geomIn G (C.proj '' C.upstairs) →ₗ[ℂ] geomIn G C.downstairs :=
  Submodule.inclusion (by
    rintro δ ⟨O,ho,hO,hd⟩
    refine ⟨O,ho.trans ?_,hO,hd⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨1,x,hx,by rw [Subgroup.coe_one, one_mul]⟩)

/-- The two transposes and the action on tests, specified by evaluation. -/
structure Passage where
  forward : geomIn S C.upstairs →ₗ[ℂ] geomIn G (C.proj '' C.upstairs)
  reverse : geomIn G C.downstairs →ₗ[ℂ] geomIn S C.upstairs
  act : rationalPoints G.G →* Module.End ℂ (coverTests C.upstairs)
  pull : ∀ δ U, C.Representatives U → ∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
    (∀ x, φ.val x = C.average U f.val x) →
    (forward δ).val (G.tests.classOf f.val) = δ.val (S.tests.classOf φ.val)
  push : ∀ δ (d : almostGeom G), restrictGeom G d = ambient G C.downstairs δ →
    ∀ (φ : coverTests C.upstairs) (f : acTests G C.downstairs),
      (∀ z : C.Z, ∀ x ∈ C.upstairs, f.val.val (z.val * C.proj x) = φ.val x) →
      (reverse δ).val (S.tests.classOf φ.val) = d.val ((sourceChart G).almost.classOf f.val)
  eval : ∀ u φ x, (act u φ).val x = φ.val (C.move u x)

namespace Passage

variable {C} (T : C.Passage)

/-- In dual coordinates the eigencondition reads `ω(u) γ(L u φ) = γ(φ)`. -/
def isotypic : Submodule ℂ (geomIn S C.upstairs) where
  carrier := {a | ∀ u φ, (G.D.ω u : ℂ) * a.val (S.tests.classOf (T.act u φ).val) =
    a.val (S.tests.classOf φ.val)}
  zero_mem' := fun _ _ => mul_zero _
  add_mem' := by
    intro a b ha hb u φ
    change _ * (a.val _ + b.val _) = a.val _ + b.val _
    rw [mul_add, ha u φ, hb u φ]
  smul_mem' := by
    intro c a ha u φ
    change _ * (c * a.val _) = c * a.val _
    rw [mul_left_comm, ha u φ]

def project : Module.End ℂ (geomIn S C.upstairs) :=
  T.reverse.comp (C.includeImage.comp T.forward)

end Passage
end CentralCoverChart

open CentralCoverChart

/-- The projection and isomorphism on geometric distributions in MW III.3.1. -/
def CoverProjectionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), C.RegularPassage → (∃ U, C.Representatives U) →
    HasCuts G C.downstairs → HasCuts S C.upstairs →
    Nonempty C.Passage ∧ ∀ T : C.Passage,
      (∀ δ, T.reverse δ ∈ T.isotypic) ∧
      (∀ δ, T.forward (T.reverse (C.includeImage δ)) = δ) ∧
      (∀ a U, C.Representatives U → ∀ φ : coverTests C.upstairs,
        (T.project a).val (S.tests.classOf φ.val) = (U.card : ℂ)⁻¹ *
          ∑ u ∈ U, (G.D.ω u : ℂ) * a.val (S.tests.classOf (T.act u φ).val)) ∧
      (∀ a, T.project a = a ↔ a ∈ T.isotypic) ∧
      T.project.comp T.project = T.project ∧ T.forward.comp T.project = T.forward ∧
      ∃ e : T.isotypic ≃ₗ[ℂ] geomIn G (C.proj '' C.upstairs),
        (∀ a, e a = T.forward a.val) ∧ (∀ δ, (e.symm δ).val = T.reverse (C.includeImage δ))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.Passage
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.Passage.isotypic
#check Langlands.Stabilization.Local.Weighted.CoverProjectionLaws

end Langlands.Stabilization.Local.Weighted
