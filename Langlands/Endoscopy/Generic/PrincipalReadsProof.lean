import Langlands.Endoscopy.Generic.PrincipalReads
import Langlands.Endoscopy.Generic.TableCoordinatesProof

/-! # Fibre traces on fixed principal tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis Tempered
universe u v w i g r o j b h z e a l

private theorem average_idem {G : Type h} [Group G] [TopologicalSpace G]
    (c : G ≃ₜ* G) (hc : Function.Involutive c) (f : SchwartzBruhat G) :
    outerAverage c (outerAverage c f) = outerAverage c f := by
  have hi : Hecke.TestFunction.pullback c.symm.toHomeomorph
      (Hecke.TestFunction.pullback c.symm.toHomeomorph f) = f := by
    ext x
    change f (c.symm (c.symm x)) = f x
    apply congrArg f
    apply c.injective
    rw [c.apply_symm_apply]
    exact c.injective (by rw [c.apply_symm_apply, hc x])
  unfold outerAverage
  rw [map_smul, map_add, hi, add_comm _ f]
  module

/-- The projection and the connected fibre trace formula, from the
coordinates of `TableCoordinatesStatement`. -/
theorem principalReads_of_coordinates (coord : TableCoordinatesStatement.{u,v,w,i,g,r,o,j,b,h,z,e}) :
    PrincipalReadsStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,l} := by
  intro F _ _ _ _ _ W _ _ K B D x X w' H G _ _ α R
  have hr : ∀ f, (X.labels w').Reads (tableConnectedTest B x H.β (H.projection f))
      (X.θ (H.projection f)) := by
    have ht := (coord B x X w' H.onto).2 H.β H.measure
    by_cases he : B.C.kind (B.P x).group = .evenO
    · obtain ⟨U, _, hU, hc⟩ := ht H.c H.involutive H.fibre
      intro f
      have h := U.reads f
      rw [hc, hU] at h
      unfold TableChart.projection
      rw [ite_eq_left he]
      exact h
    · obtain ⟨U, _, hU, hc⟩ := ht (.refl _) (fun _ => rfl)
        (fun a => ⟨(H.fibre a).1, fun h => (he h).elim⟩)
      intro f
      have h := U.reads f
      have hid : outerAverage (ContinuousMulEquiv.refl X.G) f = f := by
        change (2 : ℂ)⁻¹ • (f + f) = f
        module
      rw [hc, hU, hid] at h
      unfold TableChart.projection
      rw [ite_eq_right he]
      exact h
  constructor
  · intro f
    unfold TableChart.projection
    split
    · exact average_idem H.c H.involutive f
    · rfl
  · intro f h hm
    obtain ⟨y, hy, he⟩ := hm.2
    have hi : Function.Injective (tableConnectedTest B x H.β) := by
      intro a b hab
      apply (Hecke.TestFunction.pullback H.β.symm.toHomeomorph).injective
      apply SchwartzBruhat.extendZero_injective (B.group x).identity.isOpen
      exact congrArg Subtype.val hab
    have hfix : H.projection h = h := hi he ▸ hy
    have hh := hr h
    rw [hfix] at hh
    exact hh

/-- The projected principal tests satisfy the connected fibre trace formula. -/
theorem principalReads : PrincipalReadsStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,l} :=
  principalReads_of_coordinates tableCoordinates

end Langlands.Endoscopy.Generic
