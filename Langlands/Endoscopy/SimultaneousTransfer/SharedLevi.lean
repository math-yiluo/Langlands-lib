import Langlands.Endoscopy.SimultaneousTransfer.LeviMatching

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u

open LeviMatching

/-- Mœglin–Waldspurger I.4.11, condition (2) at a shared Levi chart: the
source constant term `c` and, for each of two occurrences of the Levi chart in
ambient charts, the stable restriction `b` or `b'`, with
`b ∘ U = Z ∘ c = b' ∘ U'` for all ambient transfers `U`, `U'` and every Levi
transfer `Z`. -/
theorem sharedLevi : SharedLeviStatement.{u} := by
  intro jac disc orbit test lsep cov classes torus aorbit atest ssep unique descent full dconj
    law lc dense row F _ _ _ _ _ G M K V _ _ _ _ _ _ _ _ _ _ _ α β σ ψ D R L B T n a Q d m t
    r nm central tor O O'
  obtain ⟨c, ⟨cs, cf⟩, -⟩ := r.descent d m jac disc orbit test lsep
  obtain ⟨b, ⟨bs, bf⟩, -⟩ := StableRestriction.descent O.W O.s t O.measures.target nm.target
    central O.character O.common cov classes torus jac disc aorbit atest ssep
  obtain ⟨b', ⟨bs', bf'⟩, -⟩ := StableRestriction.descent O'.W O'.s t O'.measures.target
    nm.target central O'.character O'.common cov classes torus jac disc aorbit atest ssep
  have hO : (O.matching d).Restricts (a.matching m t Q) c b :=
    O.compatible.restricts d O.s m t O.reps Q r O.measures.source nm.target tor unique descent
      full dconj law lc dense c b cs bs
  have hO' : (O'.matching d).Restricts (a.matching m t Q) c b' :=
    O'.compatible.restricts d O'.s m t O'.reps Q r O'.measures.source nm.target tor unique
      descent full dconj law lc dense c b' cs bs'
  exact ⟨c, b, b', cs, cf, ⟨bs, bf, hO⟩, ⟨bs', bf', hO'⟩, fun U U' Z hU hU' hZ =>
    ⟨row.1 _ _ _ _ _ _ c b hO U Z hU hZ, row.1 _ _ _ _ _ _ c b' hO' U' Z hU' hZ⟩⟩

end Langlands.Endoscopy.SimultaneousTransfer
