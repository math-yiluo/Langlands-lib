import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionActual

/-! # Fixed compact levels of actual semistandard Weyl section comparisons -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G}

set_option hygiene false in
local notation "Hpts" => rationalPoints G

local instance levelsParabolicLocallyCompact (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace

private abbrev compactAction {p : SemistandardSpectralIndex i} (m : LeviModel p) (d : CompactData p)
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)) :
    Representation ℂ (d.compact.prod d.compact) (smoothOrbitSections m d π) :=
  productInducedSmoothOrbitCompactRepresentation (decomposition p) (isClosed_radical p)
    m.normCharacters π d.compact (isClosed_parabolic p) d.isCompact m.continuous_normCharacters
    d.projection_continuous d.factorization m.unitaryCoordinates.toMulEquiv

private def levelPoint {H K : OpenSubgroup Hpts} (hH : H ≤ K) (x : H.prod H) : K.prod K :=
  ⟨x.val, hH x.property.1, hH x.property.2⟩

section Fixed

variable {p : SemistandardSpectralIndex i} (m : LeviModel p) (d : CompactData p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {H : OpenSubgroup Hpts} (hH : H ≤ d.compact)

private theorem levelFixed (v : Level m d π H) (x : H.prod H) :
    compactAction m d π (levelPoint hH x) (ofLevel m d π H v) = ofLevel m d π H v :=
  Subtype.ext (v.property.2 x)

private def levelOfFixed (v : smoothOrbitSections m d π)
    (hv : ∀ x : H.prod H, compactAction m d π (levelPoint hH x) v = v) :
    Level m d π H :=
  ⟨v.val, v.property, fun x => congrArg Subtype.val (hv x)⟩

private theorem ofLevel_injective : Function.Injective (ofLevel m d π H) :=
  OrbitSectionLevel.toSections_injective m.normCharacters π m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization H

end Fixed

variable {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (m' : LeviModel q) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))
  (T : ComparisonFamily m d hP n π)
  (hT : IsActualFamily m d d' hP n π r r' hK D T)

set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "πg" => conjugateBase hP K n π
set_option hygiene false in
local notation "Aconj" => conjugateRepresentative hP K n m m' π

variable (L : smoothOrbitSections m d π ≃ₗ[ℂ] smoothOrbitSections m' d' πg)
  (hL : Realizes m m' d d' hP n π T L)

include hT hL in
private theorem compactAction_realizes (x : (K).prod K) (x' : d'.compact.prod d'.compact)
    (hx : (x : Hpts × Hpts) = (x' : Hpts × Hpts)) (v : smoothOrbitSections m d π) :
    compactAction m' d' πg x' (L v) = L (compactAction m d π x v) := by
  let w := L.symm (compactAction m' d' πg x' (L v))
  have hw : L w = compactAction m' d' πg x' (L v) := L.apply_symm_apply _
  have h : w = compactAction m d π x v := by
    apply Subtype.ext
    funext A
    apply (actualFamily_bijective m d d' hP n π r r' hK D A T hT).injective
    let ev (s : smoothOrbitSections m' d' πg) : orbitFiber (conjugateBase hP K n A.val) :=
      s.val (Aconj A)
    have hv : ev (L v) = T A (v.val A) := eq_of_heq (hL v A)
    have hw' : ev (L w) = T A (w.val A) := eq_of_heq (hL w A)
    let σ := (orbitFiber (conjugateBase hP K n A.val)).representation
    calc
      T A (w.val A) = ev (L w) := hw'.symm
      _ = ev (compactAction m' d' πg x' (L v)) := congrArg ev hw
      _ = σ (x' : Hpts × Hpts) (ev (L v)) := rfl
      _ = σ (x : Hpts × Hpts) (T A (v.val A)) :=
        congrArg₂ (fun y b => σ y b) hx.symm hv
      _ = T A ((compactAction m d π x v).val A) :=
        (Representation.IntertwiningMap.isIntertwining _ _ (T A) (x : Hpts × Hpts) (v.val A)).symm
  exact hw.symm.trans (congrArg L h)

include hT hL in
/-- A section equivalence realizing the actual fiber comparison restricts to
each prescribed compact level and commutes with refinement. -/
theorem respectsLevels_of_realizes : RespectsLevels m m' d d' hP n π L := by
  let C (H : {H : OpenSubgroup Hpts // H ≤ K}) :
      Level m d π H.val ≃ₗ[ℂ] Level m' d' πg H.val := by
    let hH' : H.val ≤ d'.compact := hK.symm ▸ H.property
    have equivariant (x : H.val.prod H.val) (v : smoothOrbitSections m d π) :
        compactAction m' d' πg (levelPoint hH' x) (L v) =
          L (compactAction m d π (levelPoint H.property x) v) :=
      compactAction_realizes m m' d d' hP n π r r' hK D T hT L hL
        (levelPoint H.property x) (levelPoint hH' x) rfl v
    let f (v : Level m d π H.val) : Level m' d' πg H.val :=
      levelOfFixed m' d' πg hH' (L (ofLevel m d π H.val v)) fun x =>
        (equivariant x _).trans (congrArg L (levelFixed m d π H.property v x))
    let g (w : Level m' d' πg H.val) : Level m d π H.val :=
      levelOfFixed m d π H.property (L.symm (ofLevel m' d' πg H.val w)) fun x => by
        apply L.injective
        exact (equivariant x _).symm.trans
          ((congrArg (compactAction m' d' πg (levelPoint hH' x)) (L.apply_symm_apply _)).trans
            ((levelFixed m' d' πg hH' w x).trans (L.apply_symm_apply _).symm))
    let fₗ := L.toLinearMap.comp (ofLevel m d π H.val)
    exact
      { toFun := f
        invFun := g
        left_inv v := by
          apply ofLevel_injective m d π
          exact L.symm_apply_apply (ofLevel m d π H.val v)
        right_inv w := by
          apply ofLevel_injective m' d' πg
          exact L.apply_symm_apply (ofLevel m' d' πg H.val w)
        map_add' v w := by
          apply ofLevel_injective m' d' πg
          exact fₗ.map_add v w
        map_smul' c v := by
          apply ofLevel_injective m' d' πg
          exact fₗ.map_smul c v }
  refine ⟨C, fun _ _ => rfl, ?_⟩
  intro H H' hle v
  apply ofLevel_injective m' d' πg
  exact (ofLevel_refineLevel m' d' πg H.val hle (C H v)).trans
    (congrArg L (ofLevel_refineLevel m d π H.val hle v).symm)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
