import Langlands.Representation.RealReductive.BlattnerModelDescentStatement
import Langlands.Representation.RealReductive.BlattnerModelCoverCoinvariants
import Langlands.Representation.RealReductive.BlattnerModelCoverSpectrum
import Langlands.Representation.RealReductive.CompactCartanCoverCenter

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Descent of a Blattner model at a pulled back regular Harish-Chandra parameter. -/
theorem blattnerModelDescent : BlattnerModelDescentStatement.{u,v,w} R := by
  intro _ B _ _ _ _ _ H _ _ _ S _ 𝔱 𝔰 ht hs p e hp lam hl hr ν hl' hr' X hx
  have hk := hp.kernel_fixes_blattnerModel X ht hs hl hr hl' hr' hx
  obtain ⟨hi, ha, hu, hc, hspec, χ, hχ, hz⟩ := hx
  refine ⟨hp.descendModule X hk, LinearEquiv.refl ℂ X.Space,
    ⟨hp.irreducible_descend X hk hi, hp.admissible_descend X hk ha,
      hp.unitarizable_descend X hk hu, hp.strictCoinvariants_descend ht hs X hk hc,
      hp.spectrum_descend X ht hs hl hr hspec, χ.comp hp.inverseCenterEquiv.toAlgHom,
      hp.parameter_center_descend ht hs hr (χ := χ) hχ,
      hp.scalar_descend X hz⟩, ?_⟩
  intro k _ x
  change X.compactAction k x = hp.descendCompact X hk (hp.compactProjection k) x
  rw [hp.descendCompact_apply]

end Langlands.RealReductive
