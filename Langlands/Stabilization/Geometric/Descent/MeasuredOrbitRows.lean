import Langlands.Stabilization.Geometric.Descent.MeasuredPairDescent
import Langlands.Stabilization.Geometric.Descent.SystemBlock

/-! # Complete rational rows from projections in the original coordinates -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

theorem UnipotentSeries.RawSource.rescale {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {B : CoefficientFamilies.{u,v,w,r} D} {L : ∀ i, Levels (H.component i).G}
    {g : RawInvariant ζ S} (ha : UnipotentSeries.RawSource B L g) (s : D.Γ → ℂˣ) :
    UnipotentSeries.RawSource (B.rescale s) L g := by
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    exact .kernel (q := q) arch good levels bounded fun e he hadm =>
      (RawInvariant.rescale_projection s).mpr (projection e he hadm)

namespace Descent

theorem RawInvariant.ProjectsOver.rescale {e : A.Γ} (hp : f.ProjectsOver (q := q) C e K)
    (w : A.Γ → ℂˣ) : f.ProjectsOver (q := q) (C.rescale w) e K :=
  fun t ht he => (RawInvariant.rescale_projection w).mpr (hp t ht he)

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)

/-- The raw unipotent expansion and ordinary measured descent use the same
function on the centralizer. Both are given in the original bases. -/
structure Inputs (f : RawInvariant χ S) : Prop where
  finite : X.H.FiniteLocalUnipotent
  elliptic : X.C.EllipticInputs
  descent : ∃ (L : ∀ i, Levels (X.H.component i).G) (g : RawInvariant (X.E.character χ) S),
    UnipotentSeries.RawSource X.C L g ∧ X.PairDescent f g

variable {s : X.D.Γ → ℂˣ} {w : A.Γ → ℂˣ}
    (hs : X.D.FixesRegular s) (hw : A.FixesRegular w)
    (I : ((X.R.rescaleDescendant hs).rescale hw).BlockInput
      (A.orbital a).1 (A.semisimple (A.orbital a)))

private theorem ratios_rescale (s : X.D.Γ → ℂˣ) :
    RepresentativeRatios (X.D.rescale s) (X.H.indices S X.l) X.measured.ratios.choose := by
  intro y hy hu
  obtain ⟨c, m, r, hr⟩ := X.measured.ratios.choose_spec y hy hu
  exact ⟨c, m, _, X.D.rescale_ratio s hr⟩

variable (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hζ : χ.TrivialOnBoundedOutside S) (hadm : A.admissibleΓ (A.orbital a))
    (hK : HyperspecialOutside S (K p.i)) (ha : AdelicLevels (K p.i))
    (hproj : f.ProjectsOver (q := q) C (A.orbital a) K) (hi : C.EllipticInputs) (J : X.Inputs f)

include hl hp hζ hadm hK ha hproj hi J in
set_option maxHeartbeats 1400000 in
theorem rows : Nonempty ((X.block hs hw I).Rows f) := by
  obtain ⟨L, g, hg, hord⟩ := J.descent
  let Y := (X.block hs hw I).data
  have hL := p.hyperspecial X.E rationalComponentRatio hl hadm hK
  have hf (v : Place F) := J.finite.rationalLabels {v}
  have ht := (X.ratios_rescale s).transportable Y.term.d
  have hg' := hg.rescale s
  let M := hg'.ratios hp hf unipotentClass rationalUnipotentRatio X.l unipotentBounded T.arch
  let N := M.normalize hL rationalUnipotentRatio ((X.E.character_trivial_iff χ).mpr hζ)
  obtain ⟨M', hM⟩ := UnipotentIndices.Ratios.exists_constantOnOrbits Y.compatible N (fun _ => ht _)
  have hr := X.comparison hs hw I hord hg' hp hf J.elliptic hadm hK M'
  let L' := Function.update L X.l (X.E.levels (K p.i) p.g)
  have hl' : L' X.l = X.E.levels (K p.i) p.g := Function.update_self _ _ _
  have good (i : X.H.Index) : HyperspecialOutside S (L' i) := by
    by_cases he : i = X.l
    · subst i
      rwa [hl']
    · unfold L'
      rw [Function.update_of_ne he]
      exact hg.good i
  have adelic (i : X.H.Index) : AdelicLevels (L' i) := by
    by_cases he : i = X.l
    · subst i
      rw [hl']
      exact X.E.adelicLevels ha p.g
    · unfold L'
      rw [Function.update_of_ne he]
      exact hg.adelic i
  let L₀ := Y.descendantLevels hK ha L' hl' good (fun V => ⟨J.finite.representatives V⟩)
  have proj := (hproj.rescale w).onBlocks I.block.install ((C.rescale_inputs w).mpr hi)
  let B : Y.MeasuredSlice f rationalComponentRatio unipotentBounded hK := {
    L := L'
    atLift := hl'
    hyperspecial := good
    reps := L₀.reps
    M := M'
    a := g
    projection := (hg'.changeLevels hp hf L' good adelic).throughQuotient X.l
    preserves := fun N => hr.preservesRows proj p.elliptic N L₀ unipotentOutside ha hM (fun _ => ht _)
    transport := fun _ _ => ht _
    comparison := hr }
  let W := B.sliceRows (integral_of_adelicLevels (H := G) (i := p.i) ha) unipotentOutside
    rationalUnipotentRatio hζ unipotentCentralProjection unipotentClass
    ((X.C.rescale_inputs s).mpr J.elliptic)
  exact ⟨⟨W.rows, W.complete, W.raw⟩⟩

include hl hp hζ hadm hK ha hproj hi J in
theorem fibreValue_of_inputs : RawInvariant.fibreValue (fun he => hproj _ he rfl) d = X.value := by
  obtain ⟨s, _, _, _, hs, w, ⟨_, hw, I⟩, _⟩ := X.measured.normalize
  obtain ⟨W⟩ := X.rows hs hw I hl hp hζ hadm hK ha hproj hi J
  exact X.fibreValue hs hw I _ hi W hK (integral_of_adelicLevels (H := G) (i := p.i) ha)

end MeasuredOrbit
end Descent
end Langlands.Stabilization.Geometric
