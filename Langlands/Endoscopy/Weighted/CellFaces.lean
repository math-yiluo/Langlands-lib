import Langlands.Endoscopy.Weighted.CellFace

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie
open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open GroupScheme MulAction ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u i j k

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G)

/-- Measure on the orbit quotient, viewed at an equal point. -/
def measureAt {z y : Space G} (e : y = z)
    (ν : Measure (LeftQuotient (stabilizer (rationalPoints G) z))) :
    Measure (LeftQuotient (stabilizer (rationalPoints G) y)) := by
  subst z
  exact ν

namespace CellRow

variable {M} {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
  [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
  [LocallyOfFiniteType (M.cellLevi χ).X.hom]
  (B : CellRow.{u,i,j,k} M χ)

/-- Extend a single Levi weight on the orbit of a prescribed ambient point. -/
theorem faceAt [CharZero F] [ContinuousSMul (rationalPoints G) (Space G)]
    (hf : CellFaceStatement.{u,i,j,k}) (c : B.C) (m : B.row.Measures) (z : Space G)
    (ν : Measure (LeftQuotient (stabilizer (rationalPoints G) z))) [IsLocallyFiniteMeasure ν]
    (hc : IsClosed (orbit (rationalPoints G) z)) (hz : B.image c = z)
    (A : B.Comparison c m (measureAt hz ν)) :
    ∃ Z : LeftQuotient (stabilizer (rationalPoints G) z) → B.I → B.V,
      Nonempty (B.row.FaceData m c z ν (lattice M) Z) ∧
      Integrable (arthurIntegrand B.dv Z
        (orbitFunction (rationalPoints G) z (unitTest (lattice M)))) ν ∧
      ∀ (l : rationalPoints (M.cellLevi χ))
        (t : IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
        (a : M.integralPoints),
        Z (Quotient.mk _ (rationalPoints.map (M.cellLeviHom χ) l *
          ((t : rationalPoints G) * a))) = B.Y c (Quotient.mk _ l) := by
  subst z
  obtain ⟨D, _⟩ := hf M χ B c m ν A
  exact ⟨A.Z, ⟨D⟩, B.integrable c A.group A.special A.stabilizer_eq hc ν,
    B.vertices_factor c A.group A.special A.stabilizer_eq⟩

end CellRow

universe r

/-- A family of normalized Lie rows for integral cocharacters of a single model. -/
structure CellFamily (Λ : Type r) where
  χ : Λ → ((Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
  [affine : ∀ L, IsAffine (M.cellLevi (χ L)).X.left]
  [affineHom : ∀ L, IsAffineHom (M.cellLevi (χ L)).X.hom]
  [finiteType : ∀ L, LocallyOfFiniteType (M.cellLevi (χ L)).X.hom]
  B : ∀ L, CellRow.{u,i,j,k} M (χ L)
  m : ∀ L, (B L).row.Measures
  factor : ∀ L, (B L).C → ℂ
  scalar : Λ → ℂ

attribute [instance] CellFamily.affine CellFamily.affineHom CellFamily.finiteType

namespace CellFamily

variable {M} {Λ : Type r} (X : CellFamily.{u,i,j,k,r} M Λ)

/-- Use the prescribed scalar and transfer factors with the actual Levi integrals. -/
def W (L : Λ) : LieDescentRow.{u,u,u,i,j,k} F :=
  ⟨(X.B L).row, X.m L, X.factor L, X.scalar L⟩

abbrev Levi (L : Λ) := rationalPoints (M.cellLevi (X.χ L))

abbrev radical (L : Λ) :=
  IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter (X.χ L)))

abbrev incl (L : Λ) := rationalPoints.map (M.cellLeviHom (X.χ L))

variable [CharZero F] [ContinuousSMul (rationalPoints G) (Space G)] [Fintype Λ]
  (hf : CellFaceStatement.{u,i,j,k}) (c : ∀ L, (X.B L).C) (z : Space G)
  (ν : Measure (LeftQuotient (stabilizer (rationalPoints G) z))) [IsLocallyFiniteMeasure ν]
  (hc : IsClosed (orbit (rationalPoints G) z)) (hz : ∀ L, (X.B L).image (c L) = z)
  (A : ∀ L, (X.B L).Comparison (c L) (X.m L) (measureAt (hz L) ν))

include hf hc hz A in
/-- A common orbit quotient and an evaluation rule for the sum of weights
in every system of Iwasawa coordinates, one for each face. -/
theorem faces :
    ∃ S : LieDescentRow.Faces X.W c z ν (lattice M),
      ∀ (g : rationalPoints G) (l : ∀ L, X.Levi L) (t : ∀ L, X.radical L)
        (a : Λ → M.integralPoints),
        (∀ L, g = X.incl L (l L) * (t L : rationalPoints G) * a L) →
        S.weight (Quotient.mk _ g) =
          ∑ L, X.scalar L * (arthurWeight (X.B L).dv
            ((X.B L).Y (c L) (Quotient.mk _ (l L))) : ℂ) := by
  choose Z hD hI hZ using fun L =>
    (X.B L).faceAt hf (c L) (X.m L) z ν hc (hz L) (A L)
  refine ⟨⟨Z, fun L => Classical.choice (hD L), hI⟩, ?_⟩
  intro g l t a hg
  unfold LieDescentRow.Faces.weight
  refine Finset.sum_congr rfl fun L _ => ?_
  change X.scalar L * (arthurWeight (X.B L).dv (Z L (Quotient.mk _ g)) : ℂ) = _
  rw [hg L, mul_assoc]
  exact congrArg (fun v => X.scalar L * (arthurWeight (X.B L).dv v : ℂ))
    (hZ L (l L) (t L) (a L))

include hf hc hz A in
/-- Realize the ambient weight on the cover by comparing each parabolic
factorization with the corresponding one downstairs. -/
theorem coverFaces {D : Type*} [Group D] (π : rationalPoints G →* D)
    {P : Λ → Type*} (e : ∀ L, X.Levi L → P L) (f : ∀ L, P L → D)
    (N : Λ → Subgroup D) (K : Subgroup D) (v : ∀ L, P L → ℂ) (w : D → ℂ)
    (hl : ∀ L l, π (X.incl L l) = f L (e L l))
    (hu : ∀ L, ∀ t ∈ X.radical L, π t ∈ N L)
    (hk : ∀ a ∈ M.integralPoints, π a ∈ K)
    (hv : ∀ L l, (arthurWeight (X.B L).dv
      ((X.B L).Y (c L) (Quotient.mk _ l)) : ℂ) = v L (e L l))
    (hw : ∀ (x : D) (l : ∀ L, P L) (u k : Λ → D),
      (∀ L, u L ∈ N L ∧ k L ∈ K ∧ x = f L (l L) * u L * k L) →
      w x = ∑ L, X.scalar L * v L (l L)) :
    ∃ S : LieDescentRow.Faces X.W c z ν (lattice M),
      ∀ g, S.weight (Quotient.mk _ g) = w (π g) := by
  obtain ⟨S,hS⟩ := X.faces hf c z ν hc hz A
  refine ⟨S, fun g => ?_⟩
  have decomp (L : Λ) : ∃ (l : X.Levi L) (t : X.radical L) (a : M.integralPoints),
      g = X.incl L l * (t : rationalPoints G) * a := by
    obtain ⟨l, t, ht, a, ha, hg⟩ :=
      (cellDecomposition M (X.χ L) (A L).group (A L).special).factor g
    exact ⟨l, ⟨t,ht⟩, ⟨a,ha⟩, hg⟩
  choose l t a hg using decomp
  have hπ (L : Λ) : π (t L) ∈ N L ∧ π (a L) ∈ K ∧
      π g = f L (e L (l L)) * π (t L) * π (a L) := by
    refine ⟨hu L _ (t L).property, hk _ (a L).property, ?_⟩
    rw [hg L, map_mul, map_mul, hl]
  rw [hS g l t a hg, hw (π g) (fun L => e L (l L)) (fun L => π (t L))
    (fun L => π (a L)) hπ]
  exact Finset.sum_congr rfl fun L _ => congrArg (X.scalar L * ·) (hv L (l L))

end CellFamily
end Langlands.Endoscopy.Weighted.RationalLie
