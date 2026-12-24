import Langlands.Endoscopy.Rigid.CorollaryStatement
import Langlands.Endoscopy.Rigid.QuotientMapProof
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Rigid.DerivedCentreFirstMap
import Langlands.Endoscopy.Rigid.DerivedCentreFirstInjective

/-! # Corollary 3.8 of Kaletha 2016: rigidification of inner twists by `Z(G_der)`

`derivedCentreRigidification` proves `DerivedCentreRigidificationStatement`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.Rigid

open GroupScheme TwistedConjugacy ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

/-- Corollary 3.8 of Kaletha 2016. The first map is surjective by Proposition 3.6
(`quotientMapStatement`); the second map is surjective, and injective when `G` has a split
maximal torus, by a section of `G/Z(G_der) → G_ad` on `K`-points; over a `p`-adic field the
first map is injective by Kneser's theorem for the simply connected cover of `G_der`; over any
local field the first map has trivial kernel when `G` has a split maximal torus. -/
theorem derivedCentreRigidification : DerivedCentreRigidificationStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW G D Zd Gbar Gad d zd q a hG hd hz hp hq hker first second
  have : CharZero F := hinv.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : IsGalois F K := IsSepClosure.isGalois
  have := hG.isAffineHom
  have := hG.smooth
  have : Mono (zd ≫ d).hom.hom := mono_derivedCentre hd hz
  refine ⟨(quotientMapStatement F K inv hinv W hW G Zd Gbar (zd ≫ d)
      (hG.isCentral_derivedCentre hd hz) (hG.isFinite_derivedCentre hd hz) q hq hker).1,
    derivedCentre_second_surjective hG hd hz hp hker, ?_, ?_⟩
  · rintro ⟨v, t, hloc⟩ hsplit
    exact ⟨derivedCentre_first_injective hinv W hW hG hd hz hp hq hker hsplit,
      derivedCentre_second_injective hG hd hz hp hq hker hsplit⟩
  · intro _ hsplit
    exact ⟨derivedCentre_second_injective hG hd hz hp hq hker hsplit,
      fun x hx => derivedCentre_first_kernel hinv W hW hG hd hz hq hker hsplit x hx⟩

end Langlands.Endoscopy.Rigid
