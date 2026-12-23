import Langlands.Stabilization.Elliptic.RegularAdelicOrbitClosed
import Langlands.Stabilization.Elliptic.AdelicClassCompactFinitenessProof

/-! # Closedness of adelic orbits in the strongly regular elliptic locus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic

open GroupScheme Global

set_option autoImplicit false

/-- In the adelic group, an orbit in the specified locus is the image of a closed fibre
of the conjugacy class map on a closed subset. -/
theorem regularAdelicOrbitClosed : RegularAdelicOrbitClosedStatement := by
  intro F _ _ J G _ _ e hJ hG z y hy
  obtain ⟨D, hD, hsub, hlc⟩ := e.exists_closed_isLocallyConstant hJ hG z
  have h : {x : AdelicGroupPoints F G | IsConj y x} =
      Subtype.val '' {x : D | ConjClasses.mk x.val = ConjClasses.mk y} := by
    ext x
    constructor
    · intro hx
      have he : ConjClasses.mk y = ConjClasses.mk x := ConjClasses.mk_eq_mk_iff_isConj.mpr hx
      have hxD : x ∈ D := by
        apply hsub
        change fromAdeles F G (ConjClasses.mk x) = fromClosure F G (e.image z)
        rw [← he]
        exact hy
      exact ⟨⟨x, hxD⟩, he.symm, rfl⟩
    · rintro ⟨x', hx', rfl⟩
      exact ConjClasses.mk_eq_mk_iff_isConj.mp (Eq.symm hx')
  rw [h]
  exact hD.isClosedMap_subtype_val _ (hlc.isClosed_fiber (ConjClasses.mk y))

end Langlands.Stabilization.Elliptic
