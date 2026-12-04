import Langlands.Geometry.Building.TameDescent.FixedPointConcaveSignSpan
import Langlands.Geometry.Building.TameDescent.FixedPointMoyPrasadSigns
import Langlands.Geometry.Building.TameDescent.FixedPointMoyPrasadStability
import Langlands.GroupScheme.Rational.GenericCocharacter

/-! # Assembly of the fixed-point Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- The concave sign product and smooth model existence imply the full
fixed-point Moy–Prasad comparison. -/
def FixedPointMoyPrasadAssemblyStatement : Prop :=
  DepthMoyPrasadProductStatement.{u} →
  UnramifiedConcaveModelExistenceStatement.{u} →
  FixedPointMoyPrasadStatement.{u}

set_option maxHeartbeats 2300000 in
theorem fixedPointMoyPrasad_of_prerequisites : FixedPointMoyPrasadAssemblyStatement.{u} := by
  intro hProduct hModel F _ _ _ _ H _ _ Θ _ _ hΘ hn θ G _ c hc _ _
    BG hZG BH hZH ρ hρ emb hemb h q a htor ha u hu hroots _ _ f hf hf0 htorus x
  let : IsCyclic Θ := hΘ
  let : Smooth G.X.hom := BG.isConnectedReductive.smooth
  let P := BG.depthMoyPrasad hZG x f
  let Y := (BH.depthMoyPrasad hZH (a x) (fun b => f (q ≫ b))).map (MulAut.conj h).toMonoidHom
  change MaximalUnramified.IsFixedPointDescent F θ c P Y ∧
    ((∀ b ∈ relativeRoots BG.i ∪ {0}, f b ≠ ⊤) → MaximalUnramified.HasFixedPointModel F θ c P Y)
  have hForward : P ≤ Y.comap (rationalPoints.map c) :=
    fixedPointMoyPrasadLe F H Θ hΘ θ G c hc BG hZG BH hZH emb hemb.injective
      hemb.equivariant h q a htor ha hroots f hf htorus.ge x
  obtain ⟨ν, hν⟩ := BG.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter BG.i
  have hReverse : Y.comap (rationalPoints.map c) ≤ P := by
    apply MaximalUnramified.fixedPointMoyPrasadReverseOfSigns hProduct F G H Θ θ c hc
      BG hZG BH hZH h q htor hroots x (a x) f ν hν hf hf0
    · rw [← MaximalUnramified.comap_map_conj c h, htorus]
      exact le_sup_left
    · simpa only [Preadditive.neg_comp] using
        MaximalUnramified.fixedPointConcaveSignSpan F H G Θ hn θ c hc BG hZG BH ρ hρ
          emb hemb h q a htor ha hroots x f hf (-ν)
    · exact MaximalUnramified.fixedPointConcaveSignSpan F H G Θ hn θ c hc BG hZG BH ρ hρ
        emb hemb h q a htor ha hroots x f hf ν
  have hDesc : MaximalUnramified.IsFixedPointDescent F θ c P Y :=
    ⟨MaximalUnramified.fixedPointMoyPrasadStability F H G Θ θ c hc BG BH hZH ρ hρ
      emb hemb h q a htor ha u hu f x, le_antisymm hForward hReverse⟩
  exact ⟨hDesc, fun hfinite =>
    MaximalUnramified.fixedPointConcaveModel hModel F G H Θ hn θ c hc BG BH hZH
      h q f (a x) P hroots hf hfinite hDesc⟩

end Langlands.Geometry.Building
