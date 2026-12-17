import Langlands.Endoscopy.LocalDuality.CameralCharacter

/-! # Local duality in cameral coordinates -/

namespace Langlands.Endoscopy.LocalDuality

open GroupScheme Ngo

universe u v w z

/-- Local duality in every chart of a framed cameral lift. Moving the frame,
lift and parameter together preserves the character of the torus cohomology. -/
theorem cameralCharacter : CameralCharacterStatement.{u,v,w,z} := by
  intro hT hκ hcharts D _ S ρ R _ X _ _ _ I _ Y _ _ _ P f a A W
    F K _ _ _ _ _ _ _ r c J s x π hπ τ
  refine ⟨hcharts J (algebraBaseMap F K) s x, ?_⟩
  intro L
  obtain ⟨he, hχ⟩ := hκ hT F K J.group J.torus.isTorus Y τ L.cochar (L.galois_cochar hπ)
  refine ⟨he, ?_⟩
  intro κ
  obtain ⟨hunique, hchange⟩ := hχ κ
  refine ⟨hunique, ?_⟩
  intro q
  refine ⟨hcharts J (algebraBaseMap F K) _ _, ?_⟩
  intro L' χ
  exact hchange (weylLift a q).coweightEquiv.symm L'.cochar
    (changeParameter (weylLift a q) κ.val) (L.cochar_change q L') (fun _ => rfl) χ

end Langlands.Endoscopy.LocalDuality
