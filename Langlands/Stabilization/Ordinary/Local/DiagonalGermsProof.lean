import Langlands.Stabilization.Ordinary.Local.DiagonalGerms
import Langlands.Stabilization.Ordinary.Local.RationalGermSupportProof
import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinatesProof

/-! # Realization and independence on the regular locus -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v s w

namespace Langlands.Stabilization.Ordinary.Local

/-- The stable calculation works for any local basis, including the ordinary
basis after restriction to the rational class. -/
theorem Germs.stableDiagonalGermIndependence : Germs.StableDiagonalGermIndependence.{u,v,w} := by
  intro A F J _ b V hV g hg
  obtain ⟨⟨t, ht⟩, hrep⟩ := shalikaCoordinates A F J b
  have ht' (z : J → ℂ) : ∀ᶠ i in F,
      A.eval i (A.classOf (t z)) = ∑ j, shalikaCoord b hg i j * z j := by
    filter_upwards [shalika_expansion b hg (A.classOf (t z))] with i hi
    simpa only [ht] using hi
  refine ⟨⟨t, ht'⟩, ?_, ?_⟩
  · intro z z'
    constructor
    · intro h
      have h' := (hrep V hV g hg z' (A.classOf (t z))).mp (by
        filter_upwards [ht' z, h] with i hi hi' hv
        exact hi.trans (hi' hv))
      exact funext fun j => (ht z j).symm.trans (h' j)
    · rintro rfl
      exact Eventually.of_forall (fun _ _ => rfl)
  · intro C f
    rw [hrep V hV g hg]
    constructor
    · intro h
      let E := (Module.Dual.eval ℂ A.Q f).comp (geometricAt A F).subtype
      have he : E = C := b.ext (fun j => h j)
      exact fun τ => LinearMap.congr_fun he τ
    · exact fun h j => h (b j)

/-- Zero extension to the stable fibre does not change a diagonal coefficient
on the rational subbasis. -/
theorem Germs.diagonalGermIndependence : Germs.DiagonalGermIndependence.{u,v,s,w} := by
  intro A Y _ _ _ _ _ p P c U J _ b part hb hU V hV g hg
  obtain ⟨h0, a, ha, hcoord⟩ := rationalGermSupport A Y p P c U J b part hb hU
  let m := fun i => (⟨g (A.eval i), hU (hg.1 ⟨A.eval i, rfl⟩)⟩ : U)
  have hm (i) : (m i).val ∈ geometricAt A (classFilter p c) := hg.1 ⟨A.eval i, rfl⟩
  refine ⟨fun i => h0 (m i) (hm i), a, ha, ?_⟩
  have h : shalikaCoord a hg = fun i j => b.repr (m i) j.val :=
    funext fun i => funext fun j => hcoord (m i) (hm i) j
  rw [← h]
  exact Germs.stableDiagonalGermIndependence A _ _ a V hV g hg

/-- Both diagonal arguments depend only on the orbital quotient and support. -/
theorem diagonalGerms : DiagonalGermsStatement.{u,v,s,w} :=
  ⟨Germs.diagonalGermIndependence, Germs.stableDiagonalGermIndependence⟩

end Langlands.Stabilization.Ordinary.Local
