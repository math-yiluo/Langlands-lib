import Langlands.Endoscopy.Real.RealEllipticLabelStatement
import Langlands.Endoscopy.Real.RealEllipticCharacterProof
import Mathlib.Data.Finset.NoncommProd

/-! # Sign labels and matching of compact elliptic extensions -/

namespace Langlands.Endoscopy.Real

universe u

/-- A character of the sign group is determined by the signs it takes on the
single-coordinate flips, and every such tuple occurs. -/
theorem signLabel_bijective (m : ℕ) : Function.Bijective (signLabel m) := by
  refine ⟨signLabel_injective m, ?_⟩
  intro χ
  let t : EllipticDual m := fun i => χ (Pi.mulSingle i (-1))
  have ht : t⁻¹ = t := by
    funext i
    change (χ (Pi.mulSingle i (-1)))⁻¹ = χ (Pi.mulSingle i (-1))
    rw [← map_inv, ← Pi.mulSingle_inv, inv_neg_one]
  obtain ⟨z, hz, _⟩ := (ellipticSigns_range t).mp ht
  refine ⟨z, MonoidHom.pi_ext fun i x => ?_⟩
  rcases Int.units_eq_one_or x with rfl | rfl
  · simp
  · exact (signLabel_single z i).trans (congrFun hz i)

/-- Restriction of the first projection identifies the component kernel with
all the pair signs, so pulling back sign characters gives every label once. -/
theorem kernelLabel_bijective {m : ℕ} {C : Type*} [Group C]
    {p : C →* PairSigns m} {q : C →* ℤˣ} (h : Function.Bijective (p.prod q)) :
    Function.Bijective (kernelLabel p q) := by
  have hp : Function.Bijective (p.domRestrict q.ker) := by
    constructor
    · intro x y hxy
      exact Subtype.ext (h.1 (Prod.ext hxy (x.property.trans y.property.symm)))
    · intro d
      obtain ⟨s, hs⟩ := h.2 (d, 1)
      exact ⟨⟨s, congrArg Prod.snd hs⟩, congrArg Prod.fst hs⟩
  let e := MulEquiv.ofBijective (p.domRestrict q.ker) hp
  exact (e.monoidHomCongrLeftEquiv (N := ℂˣ)).symm.bijective.comp (signLabel_bijective m)

/-- Dividing by the inflated sign character transports the unique matching
for the trivial kernel label to each labelled extension fibre. -/
theorem realEllipticLabel : RealEllipticLabelStatement.{u} := by
  intro m C _ p q h
  refine ⟨kernelLabel_bijective h, ?_⟩
  intro z k
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨s, hs⟩ := h.2 (1, a)
    exact ⟨s, congrArg Prod.snd hs⟩
  let e := (removeLabel p q z).equivCongr
    (Equiv.refl (EllipticExtension (stableWeight k - torusRho m)))
  exact (e.existsUnique_congr (p := MatchesLabel p q z k) (q := MatchesElliptic q k)
    (fun _ => matchesLabel_iff)).mpr (realEllipticCharacter.{u} q hq k)

end Langlands.Endoscopy.Real
