import Langlands.Endoscopy.Weighted.DiagramLieFactor
import Langlands.Endoscopy.Weighted.DiagramAmbientRegularProof

/-! # Matching at a regular shifted torus exponential -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]

/-- Rational exponential in a root chart, the semisimple shift, and
coordinates in the splitting of the first Lie algebra. -/
structure DiagramTorusMatch (R : DiagramRootChart C K S) where
  hexp : TorusExponentialStatement.{0}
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
  u : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y
  v : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G
  splitting : IsDiagramSplitting K C u v
  x : K ⊗[ℤ] A.Y
  y : DiagramCenter K D'
  coord : ∀ ξ, torusDifferential K S (R.coord ξ) X =
      diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) ξ

namespace DiagramTorusMatch
variable (m : DiagramTorusMatch R)

/-- The coordinate of the barred endoscopic point. -/
def barred : K ⊗[ℤ] H.Y := diagramBarredCoordinates K C (m.u m.x, (m.v m.y).1)

theorem point_mul (ξ : D'.X) :
    ((R.point (m.ε * m.g) ξ).toMul : K) = ((R.point m.ε ξ).toMul : K) *
      ∑' n : ℕ, (diagramToralPoint D' K (diagramFirstCoordinates K T (m.x, m.y)) ξ) ^ n /
        (n.factorial : K) := by
  obtain ⟨_, _, _, _, _, he⟩ := m.hexp F K m.continuous S m.split m.bound
  rw [← m.coord, ((he m.X m.g m.nilpotent).mp m.exponential (R.coord ξ)).tsum_eq]
  exact congrArg Subtype.val (map_mul (rootFieldCharacter K S (R.coord ξ)) m.ε m.g)

theorem regular_points :
    ToralRegular (diagramToralPoint D' K (diagramFirstCoordinates K T (m.x, m.y))) ∧
    ToralRegular (diagramToralPoint H K m.barred) ∧
    ∀ w, ToralRegular (diagramToralPoint G K
      (diagramSecondCoordinates K C (m.u m.x, (m.v m.y).1, w))) := by
  refine (diagramAmbientRegular T P C).2 _ _ m.roots m.regular
    (fun z => ∑' n : ℕ, z ^ n / (n.factorial : K)) ?_ m.u m.v m.splitting m.x m.y m.point_mul
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem cover_regular (c : DiagramRootCover C) :
    ToralRegular (diagramToralPoint E K (C.h.toLinearMap.baseChange K m.barred)) := by
  rw [c.regular_iff, barred, DiagramRootCover.barred_coordinates]
  exact m.regular_points.2.2 0

variable (q : DiagramTransferRoots R) (h : DiagramFolding C)

omit [CharZero F] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K] in
include h in
theorem fields : q.InRootFields (C.lieImage m.barred) :=
  q.matched_fields m.barred m.ε h m.roots m.X m.splitting m.x m.y m.coord rfl

variable {Γ S₀ Y₀ A₀ : Type*} [Group Γ] [TopologicalSpace Γ] [Group S₀]
  [MulDistribMulAction Γ S₀] [MulAction Γ Y₀] [MulAction S₀ Y₀] [SMulDistribClass Γ S₀ Y₀]
  {x₀ : MulAction.fixedPoints Γ Y₀} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (p : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Γ A₀ →* ℂˣ)

/-- Lie transfer factor on the stable orbit with root arguments and
regularity obtained from the shifted exponential. -/
def orbit (c : DiagramRootCover C) : LieOrbitFactor S₀ x₀ A₀ :=
  q.lieOrbit p χ c m.barred (m.fields q h) (m.cover_regular c)

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
