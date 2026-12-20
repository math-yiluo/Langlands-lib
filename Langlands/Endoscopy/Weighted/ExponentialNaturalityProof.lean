import Langlands.Endoscopy.Weighted.ExponentialNaturality
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Restriction of matrix series and geometric subtori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

section

variable {F : Type u} [Field F] [TopologicalSpace F]
  {H G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]

omit [TopologicalSpace F] in
private theorem restrictDifferential {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (i : H ⟶ G) (X : Additive (lieKernel H F)) :
    (ρ.restrict i).kernelDifferential F X = ρ.kernelDifferential F (Lie.targetMapLinear i F X) :=
  ρ.tangentMatrix_restrict i X.toMul

/-- The power test after a homomorphism is a special case of the original test. -/
theorem IsTopNilpotent.map {X : Additive (lieKernel H F)} (hX : IsTopNilpotent H X)
    (i : H ⟶ G) : IsTopNilpotent G (Lie.targetMapLinear i F X) := by
  intro n ρ
  have h := hX n (ρ.restrict i)
  rw [restrictDifferential] at h
  exact h

/-- The series after a homomorphism is the series of the restricted representation. -/
theorem IsLieExponential.map {X : Additive (lieKernel H F)} {g : rationalPoints H}
    (h : IsLieExponential H X g) (i : H ⟶ G) :
    IsLieExponential G (Lie.targetMapLinear i F X) (rationalPoints.map i g) := by
  intro n ρ
  have he := h n (ρ.restrict i)
  rw [restrictDifferential, MatrixRepresentation.rationalMatrix_restrict] at he
  exact he

omit [TopologicalSpace F] in
private theorem adjoint_eq_target (a : rationalPoints G) (X : Additive (lieKernel G F)) :
    adjoint G F (AffineWeil.sectionsCoeffEquiv F G a) X =
      Lie.targetMapLinear (G.innerIso a).hom F X := by
  rw [Lie.targetMapLinear_innerIso]
  congr 2
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left, constantPoint, Over.comp_left]
  change a.left = Spec.map (𝟙 (CommRingCat.of F)) ≫ a.left
  simp

/-- Each geometric split torus embeds in the target and the differential is injective. -/
theorem WaldspurgerGroupBound.of_closedSubgroup [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom]
    (hG : WaldspurgerGroupBound F G) {i : H ⟶ G} (hi : IsClosedSubgroup i) :
    WaldspurgerGroupBound F H := by
  intro I hI t ht
  obtain ⟨e, he, hv, hd, hm⟩ := hG I _ (ht.comp (hi.baseChange (toAlgebraicClosure F)))
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  have hdim := LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective i F)
  exact ⟨e, he, hv, lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right e hdim) 1) hd, hm⟩

end

theorem exponentialNaturality : ExponentialNaturalityStatement.{u} := by
  intro F _ _ _ _ _ G _
  constructor
  · intro H _ i
    refine ⟨fun _ h => h.map i, fun _ _ h => h.map i, ?_⟩
    intro hft hi hG
    exact hG.of_closedSubgroup hi
  · intro a X
    dsimp only
    rw [adjoint_eq_target]
    refine ⟨fun h => h.map _, ?_⟩
    intro g hg
    have he := hg.map (G.innerIso a).hom
    rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self] at he
    exact he

end Langlands.Endoscopy.Weighted
