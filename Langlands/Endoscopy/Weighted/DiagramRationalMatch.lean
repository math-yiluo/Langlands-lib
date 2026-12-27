import Langlands.Endoscopy.Weighted.DiagramTorusMatch
import Langlands.Endoscopy.Weighted.DiagramLieCoverLattice
import Langlands.Endoscopy.Weighted.DiagramLieParameterProof
import Langlands.Endoscopy.Weighted.TorusExponentialProof
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

/-! # The finite torus match from rational exponential data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.DiagramRootChart
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality CentralProjection
open private LocalExp.tangent_fst from Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (R : DiagramRootChart C K S)

set_option backward.isDefEq.respectTransparency false in
/-- The differentials of the quotient characters on a single rational
    tangent vector form a point of the toral Lie algebra. -/
def tangent (X : Additive (lieKernel S.toGrp F)) : ToralPoint D' K :=
  (AddMonoidHom.mk' (fun ξ => torusDifferential K S (R.coord ξ) X) (by
    intro ξ ψ
    unfold torusDifferential
    rw [map_add, IndependentWeightProduct.characterValue_add, Units.val_mul,
      TrivSqZeroExt.snd_mul, LocalExp.tangent_fst, LocalExp.tangent_fst,
      one_smul, MulOpposite.op_one, one_smul, add_comm])).toIntLinearMap

variable [CharZero K] (ha : DiagramSemisimple A) (hb : DiagramSemisimple B)

include ha hb in
/-- Both coordinates of the first Lie algebra are uniquely determined by
    the differentials. -/
theorem exists_unique_first (X : Additive (lieKernel S.toGrp F)) :
    ∃! z : (K ⊗[ℤ] A.Y) × DiagramCenter K D',
      ∀ ξ, torusDifferential K S (R.coord ξ) X =
        diagramToralPoint D' K (diagramFirstCoordinates K T z) ξ := by
  have hu := (DiagramLieCoverLattice.toral_bijective (D := D') (K := K)).comp
    (diagramCenters T P C ha hb K).1
  obtain ⟨z, hz⟩ := hu.2 (R.tangent X)
  refine ⟨z, fun ξ => DFunLike.congr_fun hz.symm ξ, ?_⟩
  intro w hw
  exact hu.1 ((LinearMap.ext fun ξ => (hw ξ).symm).trans hz.symm)

end Langlands.Endoscopy.Weighted.DiagramRootChart

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality CentralProjection

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]

/-- Rational inputs for the torus match, before either Lie algebra has
    been decomposed into its derived and central coordinates. -/
structure DiagramRationalMatch (R : DiagramRootChart C K S) where
  continuous : Continuous (algebraMap F K)
  split : IsSplitTorus (baseChanged F K S.toGrp)
  bound : WaldspurgerGroupBound F S.toGrp
  ε : rationalPoints S.toGrp
  X : Additive (lieKernel S.toGrp F)
  g : rationalPoints S.toGrp
  nilpotent : IsTopNilpotent S.toGrp X
  exponential : IsLieExponential S.toGrp X g
  roots : HasDiagramCentralizerRoots C (R.point ε)
  regular : DiagramGroupRegular C (R.point (ε * g))

namespace DiagramRationalMatch
open DiagramLieParameterProof
variable (t : DiagramRationalMatch R) (ha : DiagramSemisimple A) (hb : DiagramSemisimple B)

/-- Solve for the Lie coordinates and use the splitting of the fixed to
    quotient isogeny on the same field. -/
def toMatch : DiagramTorusMatch R :=
  let z := (R.exists_unique_first ha hb t.X).exists.choose
  let u := (diagramCenters T P C ha hb K).2.2.exists.choose
  { hexp := torusExponential
    continuous := t.continuous
    split := t.split
    bound := t.bound
    ε := t.ε
    X := t.X
    g := t.g
    nilpotent := t.nilpotent
    exponential := t.exponential
    roots := t.roots
    regular := t.regular
    u := u.1
    v := u.2
    splitting := (diagramCenters T P C ha hb K).2.2.exists.choose_spec.1
    x := z.1
    y := z.2
    coord := (R.exists_unique_first ha hb t.X).exists.choose_spec }

omit [CharZero F] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]

/-- Independence of the first coordinates from the construction of a
    match over the same chart at the same rational tangent vector. -/
theorem first_eq (u : DiagramTorusMatch R) (hu : u.X = t.X) :
    (u.x, u.y) = ((t.toMatch ha hb).x, (t.toMatch ha hb).y) := by
  apply (R.exists_unique_first ha hb t.X).unique
  · rw [← hu]
    exact u.coord
  · exact (t.toMatch ha hb).coord

/-- Both the barred coordinates and the remaining central shift agree,
    even when the splittings were chosen independently. -/
theorem second_eq (u : DiagramTorusMatch R) (hu : u.X = t.X) :
    (u.u u.x, u.v u.y) =
      ((t.toMatch ha hb).u (t.toMatch ha hb).x, (t.toMatch ha hb).v (t.toMatch ha hb).y) := by
  apply secondToFirst_injective C
  rw [secondToFirst_splitting C u.splitting, secondToFirst_splitting C (t.toMatch ha hb).splitting,
    t.first_eq ha hb u hu]

end DiagramRationalMatch
end Langlands.Endoscopy.Weighted
