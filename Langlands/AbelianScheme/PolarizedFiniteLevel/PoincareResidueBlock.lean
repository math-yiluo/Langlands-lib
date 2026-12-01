import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareResidueTangent
import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupScalarTangentClasses
import Langlands.AlgebraicGeometry.AffineCechDeRhamAdaptedRefinement
import Langlands.AbelianScheme.ArtinianHodgeExact
import Langlands.AbelianScheme.ProductAbelianScheme
import Langlands.AlgebraicGeometry.AffineDeRhamRefinementChartIndependence

/-! # The tangent evaluation of the Poincaré cross tensor on the residue fibre -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.Scheme Langlands.SchemeModule
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

attribute [local instance] Ideal.Quotient.field

variable (P : Prerequisites.{u}) {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [Algebra ℚ R] (I : Ideal R) [I.IsMaximal]
  (A : AbelianScheme (Spec (CommRingCat.of R))) (Wt : DualWitness A)
  (W' : DualWitness (quotientBaseChange I A))
  (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (V : Scheme.AffineOpenCover.{u} (Wt.dual P).X.left) [Finite V.I₀]

/-- A chart of the cover of the dual containing the image of the origin of the
dual of the reduction. -/
def originChart : Fin 1 → V.I₀ := fun _ => V.idx
  (((dualOrigin (quotientBaseChange I A) W'.hasDual).left ≫ residueDualMap P I A Wt W').base
    (IsLocalRing.closedPoint (R ⧸ I)))

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [Finite U.I₀] [Finite V.I₀] in
lemma residueTangentPoint_originChart
    (τ : tangentSpaceAtPoint (dualScheme (quotientBaseChange I A) W'.hasDual)
      (dualOrigin (quotientBaseChange I A) W'.hasDual)) :
    ⊤ ≤ residueTangentPoint P I A Wt W' τ ⁻¹ᵁ inter (coverOpens V) (originChart P I A Wt W' V) := by
  apply residueTangentPoint_mem
  rw [Langlands.Cohomology.Cech.mem_inter]
  intro j
  exact V.covers _

local notation "B" => Wt.dual P

/-- For a tensor of first de Rham classes whose cross cup product refines to the
first Chern class of the Poincaré bundle, decomposed into a part with closed
forms on the first factor and a part with closed forms on the second, there is a
finite cover of the reduction on which every tangent vector of the dual of the
reduction is the cross residue of the function block of the second part. -/
theorem exists_residueCover_crossResidue_eq
    (t : H1 A.X.hom U ⊗[R] H1 (Wt.dual P).X.hom V)
    (ht : RefinesToFirstChern (A.X ⊗ (Wt.dual P).X).hom
      (productAffineCover (abelianProductIsPullback A (Wt.dual P)) U V) (Wt.poincare P)
      (crossCupH1 (πP := (A.X ⊗ (Wt.dual P).X).hom) rfl
        (abelianProductIsPullback A (Wt.dual P)) U V t))
    (u : closedForms A.X.hom U ⊗[R] H1 (Wt.dual P).X.hom V)
    (v : H1 A.X.hom U ⊗[R] closedForms (Wt.dual P).X.hom V)
    (hdec : t = (closedFormClass A.X.hom U).rTensor _ u +
      (closedFormClass (Wt.dual P).X.hom V).lTensor _ v) :
    ∃ (U' : Scheme.AffineOpenCover.{u} (quotientBaseChange I A).X.left) (_ : Finite U'.I₀)
      (γ : U'.I₀ → U.I₀) (hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme A.X.hom (R ⧸ I))) ⁻¹ᵁ
        coverOpens (scalarAffineCover A.X.hom (R ⧸ I) U) (γ i)),
      ∀ τ, crossResidue U V U' γ hγ (residueTangentPoint P I A Wt W' τ)
          (residueTangentPoint_hom P I A Wt W' τ) (originChart P I A Wt W' V)
          (residueTangentPoint_originChart P I A Wt W' V τ)
          ((toStructureH1 A.X.hom U).rTensor _ v) =
        dualTangentStructureH1Equiv (quotientBaseChange I A) W'.hasDual P.preservation U' τ := by
  classical
  obtain ⟨V₁, hV₁, ρ, hρ, e, he⟩ := ht
  have : CompactSpace (quotientBaseChange I A).X.left :=
    QuasiCompact.compactSpace_of_compactSpace (quotientBaseChange I A).X.hom
  obtain ⟨U', -, δ, hfin, -, hδ, hne⟩ := exists_adaptedRefinement
    (quotientBaseChange I A).X.left.affineOpenCover (residueBaseMap P I A Wt W') V₁
  let hP := abelianProductIsPullback A (Wt.dual P)
  let W := productAffineCover hP U V
  let b₀ := residueBaseMap P I A Wt W'
  have hb₀ : ∀ x i, x ∈ coverOpens U' i → b₀.base x ∈ coverOpens W (ρ (δ i)) :=
    fun x i hx => hρ _ (hδ i hx)
  have hb₀fst : b₀ ≫ pullback.fst A.X.hom (Wt.dual P).X.hom = scalarProjection A.X.hom (R ⧸ I) :=
    pullback.lift_fst _ _ _
  let γ : U'.I₀ → U.I₀ := fun i => (ρ (δ i)).1
  have hγ : ∀ i, coverOpens U' i ≤ (𝟙 (scalarScheme A.X.hom (R ⧸ I))) ⁻¹ᵁ
      coverOpens (scalarAffineCover A.X.hom (R ⧸ I) U) (γ i) := by
    intro i x hx
    have h1 := hb₀ x i hx
    rw [coverOpens_productAffineCover] at h1
    rw [Scheme.Hom.mem_preimage, coverOpens_scalarAffineCover, Scheme.Hom.mem_preimage]
    have h2 : (b₀ ≫ pullback.fst A.X.hom (Wt.dual P).X.hom).base x ∈ coverOpens U (γ i) := h1.1
    rw [hb₀fst] at h2
    exact h2
  refine ⟨U', hfin, γ, hγ, fun τ => ?_⟩
  let a := residueTangentProductMap P I A Wt W' τ
  have hδ' : ∀ i, projection (quotientBaseChange I A).X.hom ⁻¹ᵁ coverOpens U' i ≤
      a ⁻¹ᵁ coverOpens V₁ (δ i) := by
    intro i y hy
    rw [Scheme.Hom.mem_preimage, residueTangentProductMap_base_apply]
    exact hδ i hy
  let α : U'.I₀ → W.I₀ := ρ ∘ δ
  have hα := refine_chart_le a U' W V₁ ρ hρ δ hδ'
  have hpt : ∀ σ : Fin 2 → U'.I₀, ⊤ ≤ residueTangentPoint P I A Wt W' τ ⁻¹ᵁ
      inter (coverOpens V) ((Prod.snd ∘ (α ∘ σ)) ∘ vertex 1) := by
    intro σ
    apply residueTangentPoint_mem
    obtain ⟨x, hx⟩ := hne (σ 1)
    have h1 := hb₀ x (σ 1) hx
    rw [coverOpens_productAffineCover] at h1
    have h2 : (b₀ ≫ pullback.snd A.X.hom (Wt.dual P).X.hom).base x ∈
        coverOpens V (ρ (δ (σ 1))).2 := h1.2
    have hb₀snd : b₀ ≫ pullback.snd A.X.hom (Wt.dual P).X.hom =
        (quotientBaseChange I A).X.hom ≫ (dualOrigin (quotientBaseChange I A) W'.hasDual).left ≫
          residueDualMap P I A Wt W' := pullback.lift_snd _ _ _
    rw [hb₀snd] at h2
    have hpt₀ : (quotientBaseChange I A).X.hom.base x = IsLocalRing.closedPoint (R ⧸ I) :=
      Subsingleton.elim _ _
    rw [Langlands.Cohomology.Cech.mem_inter]
    intro j
    change ((dualOrigin (quotientBaseChange I A) W'.hasDual).left ≫
      residueDualMap P I A Wt W').base (IsLocalRing.closedPoint (R ⧸ I)) ∈
        coverOpens V (ρ (δ (σ 1))).2
    rw [← hpt₀]
    exact h2
  have ha := residueTangentProductMap_over P I A Wt W' τ
  have hb := residueTangentProductMap_fst P I A Wt W' τ
  have hc := residueTangentProductMap_snd P I A Wt W' τ
  obtain ⟨zL, hzL, eL, fL⟩ := exists_positiveCocycle_crossCup_closedForm
    (πP := (A.X ⊗ (Wt.dual P).X).hom) rfl hP U V a ha U' α hα hb
    (residueTangentPoint P I A Wt W' τ) (residueTangentPoint_hom P I A Wt W' τ) hc hpt
    (originChart P I A Wt W' V) (residueTangentPoint_originChart P I A Wt W' V τ) γ
    (fun _ => rfl) hγ v
  obtain ⟨zR, hzR, eR, fR⟩ := exists_positiveCocycle_crossCup_closedForm_fst
    (πP := (A.X ⊗ (Wt.dual P).X).hom) rfl hP U V a ha U' α hα hb u
  have hz : (zR + zL).val.1 = 0 := by
    change zR.val.1 + zL.val.1 = 0
    rw [hzR, hzL, add_zero]
  have hκ : (boundariesTwo (A.X ⊗ (Wt.dual P).X).hom (productAffineCover hP U V)).mkQ
      (zR + zL) = crossCupH1 (πP := (A.X ⊗ (Wt.dual P).X).hom) rfl hP U V t :=
    calc _ = (boundariesTwo (A.X ⊗ (Wt.dual P).X).hom (productAffineCover hP U V)).mkQ zR +
          (boundariesTwo (A.X ⊗ (Wt.dual P).X).hom (productAffineCover hP U V)).mkQ zL :=
          map_add _ _ _
      _ = _ := congrArg₂ (· + ·) eR eL
      _ = _ := by rw [hdec, map_add]
  have he' : refinementH2 (A.X ⊗ (Wt.dual P).X).hom (productAffineCover hP U V) V₁ ρ hρ
      ((boundariesTwo (A.X ⊗ (Wt.dual P).X).hom (productAffineCover hP U V)).mkQ (zR + zL)) =
      firstChernClass (A.X ⊗ (Wt.dual P).X).hom V₁ (Wt.poincare P) e := by
    rw [hκ]
    exact he
  have hsurj := toStructureH1_surjective_artinian (prod A (Wt.dual P)) V₁
  have key := scalarTangentOverlapClass_of_refinesToFirstChern a ha U' W V₁ ρ hρ δ hδ' hsurj
    (zR + zL) hz e he' (residueTangentReductionIso P I A Wt W' τ)
  have hfr := residueTangentFrameCocycle_class P I A Wt W' τ U' V₁ δ hδ' e
  have hadd : scalarTangentOverlapCocycle a ha U' W α hα (zR + zL) hz =
      scalarTangentOverlapCocycle a ha U' W α hα zR hzR +
        scalarTangentOverlapCocycle a ha U' W α hα zL hzL :=
    Subtype.ext ((scalarTangentCochainEvaluation a ha U' W α hα 1).map_add _ _)
  rw [← fL, ← zero_add ((structureBoundaries _ U').mkQ _), ← fR, ← map_add]
  exact (congrArg (structureBoundaries (quotientBaseChange I A).X.hom U').mkQ hadd.symm).trans
    (key.trans hfr)

end Langlands.AbelianScheme.PolarizedFiniteLevel
