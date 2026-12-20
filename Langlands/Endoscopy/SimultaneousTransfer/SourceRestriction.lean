import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.Endoscopy.SimultaneousTransferQuotient

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- An orbital class on the Levi is detected on the ambient-regular part. -/
def LeviSeparationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β) (D : Source β) (h : D.Converges)
    (f : SchwartzBruhat (rationalPoints M)),
    (∀ p : L.regular, D.normalized h p.val f = 0) → f ∈ (D.tests h).kernel

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β) (D : Source α) (R : Source β)

/-- Measure and character choices for the restriction to one Levi. -/
structure SourceRestriction : Prop where
  iwasawa : L.chart.Iwasawa D.dg R.dg
  character : R.ω = D.ω.comp L.chart.i.toMonoidHom
  radical : L.chart.U ≤ D.ω.ker
  common : ∀ p : L.regular,
    ∃ e : neutralPoints (R.model p.val).i ≃ₜ* neutralPoints (D.model (L.ambient p)).i,
      (∀ a, (e a).val = L.chart.i a.val) ∧
      MeasurePreserving e (R.neutral p.val).dh (D.neutral (L.ambient p)).dh

namespace SourceRestriction
variable [CharZero F] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {L D R} (r : SourceRestriction L D R)
  (h : D.Converges) (k : R.Converges)

include r in
/-- The normalized constant term has the prescribed value on each common regular orbit. -/
theorem evaluation (change : LeviJacobianStatement.{u}) (disc : LeviDiscriminantStatement.{u})
    (orbit : ParabolicOrbitStatement.{u,u,u,u})
    (p : L.regular) (f : SchwartzBruhat (rationalPoints G))
    (g : SchwartzBruhat (rationalPoints M)) (hg : ∀ y, g y = L.chart.constant D.ω f y) :
    R.normalized k p.val g = D.normalized h (L.ambient p) f := by
  obtain ⟨e, he, hp⟩ := r.common p
  obtain ⟨modulus, jac⟩ := change G M α β L
  have toral : L.Toral p.val.val :=
    ⟨⟨(R.model p.val).toSemisimpleModel, (R.model p.val).torus⟩,
      ⟨(D.model (L.ambient p)).toSemisimpleModel, (D.model (L.ambient p)).torus⟩⟩
  have hd := disc G M α β L _ toral
  rw [← modulus, NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg _)] at hd
  change sqrtDiscriminant β p.val.val *
    orbital (rationalTwist β) p.val.val (R.le p.val) (R.neutral p.val) R.ω g =
      sqrtDiscriminant α (L.ambient p).val * orbital (rationalTwist α) (L.ambient p).val
        (D.le (L.ambient p)) (D.neutral (L.ambient p)) D.ω f
  rw [r.character, funext hg]
  exact orbit _ _ L.chart D.dg R.dg r.iwasawa p.val.val _ _ (R.neutral p.val)
    (D.neutral (L.ambient p)) e he hp (R.le p.val) (D.le (L.ambient p)) _ _ _
    (jac _ toral) hd D.ω D.continuous r.radical f (h (L.ambient p) f)

omit [IsAffineHom G.X.hom] in
/-- Common regular evaluations separate the Levi quotient. -/
theorem eq_of_eval (sep : LeviSeparationStatement.{u}) {x y : (R.tests k).Q}
    (he : ∀ p : L.regular, (R.tests k).eval p.val x = (R.tests k).eval p.val y) : x = y := by
  obtain ⟨f, rfl⟩ := (R.tests k).kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := (R.tests k).kernel.mkQ_surjective y
  change (R.tests k).classOf f = (R.tests k).classOf g
  rw [← LinearMap.sub_mem_ker_iff, Tests.ker_classOf]
  apply sep G M α β L R k
  intro p
  change (R.tests k).orbital p.val (f - g) = 0
  rw [map_sub, sub_eq_zero]
  exact he p

include r in
/-- Descent of the test integral to the source orbital quotient, uniquely
characterized by its common regular evaluations. -/
theorem descent (change : LeviJacobianStatement.{u}) (disc : LeviDiscriminantStatement.{u})
    (orbit : ParabolicOrbitStatement.{u,u,u,u}) (test : ParabolicTestStatement.{u,u,u,u})
    (sep : LeviSeparationStatement.{u}) :
    ∃! T : (D.tests h).Q →ₗ[ℂ] (R.tests k).Q,
      (∀ (p : L.regular) x, (R.tests k).eval p.val (T x) = (D.tests h).eval (L.ambient p) x) ∧
      ∀ f : SchwartzBruhat (rationalPoints G), ∃ g : SchwartzBruhat (rationalPoints M),
        (∀ y, g y = L.chart.constant D.ω f y) ∧ T ((D.tests h).classOf f) = (R.tests k).classOf g := by
  obtain ⟨S, hs, _⟩ := test _ _ L.chart D.ω D.continuous
  let A : (D.tests h).Test →ₗ[ℂ] (R.tests k).Q := (R.tests k).classOf.comp S
  have ker : (D.tests h).kernel ≤ LinearMap.ker A := by
    intro f hf
    change S f ∈ LinearMap.ker (R.tests k).classOf
    rw [Tests.ker_classOf]
    apply sep G M α β L R k
    intro p
    rw [r.evaluation h k change disc orbit p f (S f) (hs f)]
    exact (iInf_le (fun i => LinearMap.ker ((D.tests h).orbital i)) (L.ambient p) :
      (D.tests h).kernel ≤ _) hf
  let T := (D.tests h).kernel.liftQ A ker
  have eval : ∀ (p : L.regular) x, (R.tests k).eval p.val (T x) =
      (D.tests h).eval (L.ambient p) x := by
    intro p x
    obtain ⟨f, rfl⟩ := (D.tests h).kernel.mkQ_surjective x
    exact r.evaluation h k change disc orbit p f (S f) (hs f)
  refine ⟨T, ⟨eval, fun f => ⟨S f, hs f, rfl⟩⟩, ?_⟩
  intro T' hT'
  apply LinearMap.ext
  intro x
  apply eq_of_eval (L := L) k sep
  intro p
  exact (hT'.1 p x).trans (eval p x).symm

end SourceRestriction
end Langlands.Endoscopy.SimultaneousTransfer
