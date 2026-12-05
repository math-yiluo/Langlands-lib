import Langlands.AlgebraicGeometry.Principalization
import Langlands.AlgebraicGeometry.ResolutionOfSingularities
import WeilConjectures.Compactification.Dense

/-! # Smooth normal crossings compactifications from resolution and principalization

`NormalCrossingsCompactificationReductionStatement` says that
`SmoothAffineNormalCrossingsCompactificationStatement` follows from
`ResolutionOfSingularitiesStatement` and `PrincipalizationStatement`, and
`normalCrossingsCompactificationReduction` proves it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- Resolution of singularities and principalization over `ℂ` give smooth proper
compactifications of smooth affine complex schemes with strict normal crossings boundary. -/
def NormalCrossingsCompactificationReductionStatement : Prop :=
  ResolutionOfSingularitiesStatement → PrincipalizationStatement →
    SmoothAffineNormalCrossingsCompactificationStatement

/-- `IsStrictNormalCrossingsComplement` is invariant under precomposition with an isomorphism
over `ℂ`. -/
theorem IsStrictNormalCrossingsComplement.isoComp {X X' R : Over (Spec (.of ℂ))} (e : X ≅ X')
    {j : X' ⟶ R} (hj : IsStrictNormalCrossingsComplement j) :
    IsStrictNormalCrossingsComplement (e.hom ≫ j) := by
  obtain ⟨hopen, h⟩ := hj
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hcomp : IsOpenImmersion (e.hom ≫ j).left := by
    rw [Over.comp_left]; infer_instance
  have hrange : (e.hom ≫ j).left.opensRange = j.left.opensRange := by
    ext x
    simp only [Over.comp_left]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(inv e.hom.left) y, ?_⟩
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
  refine ⟨hcomp, fun r => ?_⟩
  obtain ⟨W, hrW, n, v, s, het, hW⟩ := h r
  exact ⟨W, hrW, n, v, s, het, by rw [hrange, hW]⟩

/-- Resolution of singularities and principalization give smooth proper compactifications with
strict normal crossings boundary: compactify `X` densely (Nagata), resolve the
compactification, which changes nothing over `X`, and principalize the boundary. -/
theorem normalCrossingsCompactificationReduction :
    NormalCrossingsCompactificationReductionStatement := by
  intro hRes hPrin X _ _
  -- A dense compactification `X ⟶ Z ⟶ Spec ℂ` of the structure morphism of `X`.
  let c := denseCompactification X.hom
  have : IsSchemeTheoreticallyDominant c.i := denseCompactification_isDense X.hom
  have : QuasiCompact c.i := c.quasiCompact_openImmersion inferInstance
  let P : Over (Spec (.of ℂ)) := Over.mk c.g
  have : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType c.g)
  have : QuasiCompact P.hom := inferInstanceAs (QuasiCompact c.g)
  have : IsProper P.hom := inferInstanceAs (IsProper c.g)
  -- The image `U` of `X` is a dense open subscheme of `Z`, smooth over `ℂ`.
  let U : P.left.Opens := c.i.opensRange
  have hUdense : Dense (U : Set P.left) := c.i.denseRange
  have hUsmooth : Smooth (U.ι ≫ P.hom) := by
    have hι : U.ι = c.i.isoOpensRange.inv ≫ c.i := by simp [U]
    change Smooth (U.ι ≫ c.g)
    rw [hι, Category.assoc, ← c.comm]
    infer_instance
  -- Resolve the singularities of `Z`.
  obtain ⟨P', _, π, _, hπ⟩ := hRes P
  obtain ⟨_, hπdense⟩ := hπ U hUsmooth
  let V : P'.left.Opens := π.left ⁻¹ᵁ U
  have : QuasiCompact P'.hom := by
    rw [← Over.w π]
    infer_instance
  -- Principalize the boundary of `π ⁻¹ U`.
  obtain ⟨R, _, ρ, _, _, hsnc⟩ := hPrin P' V (hπdense hUdense)
  have : IsProper R.hom := by
    rw [← Over.w ρ, ← Over.w π]
    infer_instance
  -- Identify `X` with `ρ ⁻¹ π ⁻¹ U` over `ℂ`.
  have hU' := (hπ U hUsmooth).1
  let e₀ : X.left ≅ (ρ.left ⁻¹ᵁ V).toScheme :=
    c.i.isoOpensRange ≪≫ (asIso (π.left ∣_ U)).symm ≪≫ (asIso (ρ.left ∣_ V)).symm
  let e : X ≅ Over.mk ((ρ.left ⁻¹ᵁ V).ι ≫ R.hom) := Over.isoMk e₀ (by
    simp only [Over.mk_hom, e₀, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [← Over.w ρ, ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc, ← Over.w π,
      ← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc]
    change c.i.isoOpensRange.hom ≫ c.i.opensRange.ι ≫ c.g = X.hom
    rw [Scheme.Hom.isoOpensRange_hom_ι_assoc, ← c.comm])
  exact ⟨R, inferInstance, inferInstance, _, hsnc.isoComp e⟩

end Langlands.AlgebraicGeometry
