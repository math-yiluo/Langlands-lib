import Langlands.Endoscopy.TwistedGL.StandardDescent
import Langlands.Endoscopy.ArthurQuotientProof
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Arthur descent through an irreducible standard projection -/

namespace Langlands.Endoscopy.TwistedGL

/-- The irreducible head supplies the twisted equivalence for Arthur descent.
Surjectivity then detects equality with the descended action on all functions. -/
theorem standardDescent : StandardDescentStatement := by
  intro G _ V W _ _ _ _ θ I π N χ Ω T hT q hq
  obtain ⟨_, hsurj, hhead, hmult⟩ := hq
  constructor
  · let πθ := π.comp θ.toMonoidHom
    have hirr : Representation.IsIrreducible πθ :=
      (CuspidalSupport.isIrreducible_comp_mulEquiv_iff π θ).mpr hhead.1
    -- The composite qT realizes the pullback as another irreducible quotient of I.
    let qθ : I.IntertwiningMap πθ :=
      (q.toLinearMap.comp T.op.toLinearMap).intertwiningMap_of_isIntertwiningMap I πθ
        (fun g x => by
          change q (T.op (I g x)) = π (θ g) (q (T.op x))
          rw [T.intertwine, q.isIntertwining])
    have hqθ : Function.Surjective qθ := hsurj.comp T.op.surjective
    obtain ⟨e⟩ := hhead.nonempty_equiv_of_quotient hirr qθ hqθ
    exact arthurQuotient θ I π T hT q hsurj hmult e.symm.toLinearEquiv
      (Representation.IntertwiningMap.isIntertwining π πθ e.symm.toIntertwiningMap)
  · intro A hA D
    constructor
    · intro hD
      funext y
      obtain ⟨x, rfl⟩ := hsurj y
      exact (hD x).trans (hA.2.2 q x).symm
    · rintro rfl
      exact hA.2.2 q

end Langlands.Endoscopy.TwistedGL
