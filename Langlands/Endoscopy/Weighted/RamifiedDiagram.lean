import Langlands.Endoscopy.Weighted.DiagramLieAmbient

/-! # Ramified descent on the refined rational classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local Langlands.Endoscopy.Weighted.Unramified
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u s a b i j k

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSepClosure F K] [IsAlgClosed K] [IsGalois F K] [CharZero K]

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- The matched torus on a pinned covering Levi, with the integral model
of the adjoint ambient group. Ramification is tested on the barred action. -/
structure RamifiedDiagram (F K : Type) [Field F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [IsSepClosure F K] [IsAlgClosed K] [IsGalois F K] [CharZero K] where
  L : Type
  [norm : NormedField L]
  [alg : Algebra F L]
  [ext : Algebra L K]
  [tower : IsScalarTower F L K]
  [zero : CharZero L]
  [ultra : IsUltrametricDist L]
  [complete : CompleteSpace L]
  [finite : FiniteDimensional F L]
  [galois : IsGalois F L]
  M : DiagramPinned F K
  N : DiagramPinned F K
  [affM : IsAffine M.group.X.left]
  [affN : IsAffine N.group.X.left]
  D : BasedDatum.{0,0,0}
  D' : BasedDatum.{0,0,0}
  A : BasedDatum.{0,0,0}
  B : BasedDatum.{0,0,0}
  H : BasedDatum.{0,0,0}
  G : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D D' M.datum A B
  P : DiagramRootTable T
  C : DiagramAmbient P H G
  S : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom S.toGrp.X.hom]
  R : DiagramRootChart C L S
  m : DiagramTorusMatch R
  c : DiagramRootCover C
  q : DiagramTransferRoots R
  h : DiagramFolding C
  U : LieTorusTwist M.datum (L ≃ₐ[F] L)
  J : DiagramLieGalois R U q.s
  X : Space M.group
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  Z : LiePinnedSplitting M U X T₀
  V : LiePinnedCover M N
  face : V.Face
  O : LocalField.TopologicalData F L
  model : LocalFieldIntegralModel F N.group
  I : LiePinnedIntegral O N model
  point : X ∈ stableToralClass M.pin m.coverPoint
  first : HasDiagramFirstRoots C (R.point m.ε) q.s
  ramified : J.barredInertia O ≠ 1

namespace RamifiedDiagram

attribute [instance] norm alg ext tower zero ultra complete finite galois affM affN affine

variable (D : RamifiedDiagram F K)

abbrev d := D.m.pinnedOrbit D.c D.q D.h D.J D.Z

variable {G : Type u} [Group G] {J : Type s} (A : SCRefinement.{u,0,s} G J)

/-- Relate one twist to the rational covering group and its stable Lie class. -/
structure Refinement where
  σ : A.S ≃* rationalPoints D.M.group
  e : A.W ↪ Space D.M.group
  action : ∀ s : A.S, ∀ w, e (A.π s • w) = σ s • e w
  image : e '' (A.pr '' A.C) = stableToralClass D.M.pin D.m.coverPoint

namespace Refinement
variable {D A} (T : D.Refinement A)

def point (c : Σ x, A.orbit x) := T.e (scOrbitPoint A.π A.pr A.X c)

variable (W : LieDescentRow.{0,a,b,i,j,k} F) (idx : (Σ x, A.orbit x) ≃ W.D.C)
  (p : A.W ↪ W.D.L)

/-- Invert the embedding on its image. Only values at the prescribed points enter. -/
def read : W.D.L → Space D.M.group := Function.extend p T.e (fun _ => 0)

theorem read_point (hp : ∀ c, W.D.point (idx c) = p (scOrbitPoint A.π A.pr A.X c))
    (c : Σ x, A.orbit x) : T.read W p (W.D.point (idx c)) = T.point c := by
  rw [hp, read, Function.Injective.extend_apply p.injective]
  rfl

/-- Transport for the pairs selected by integral ambient conjugation,
modulo the rational image of the covering group. -/
def Changes : Prop := ∀ g : D.N.integralPoints D.model, ∀ r s,
    g.val • D.V.differential (T.point r) ∈
      orbit D.V.rationalImage (D.V.differential (T.point s)) →
    Nonempty (W.D.TermTransport W.m (idx r) (idx s))

/-- A nontrivial multiplier obtained from inertia detects cancellation
on the row with its original indexing, measures and scalar. -/
theorem cancels (hp : ∀ c, W.D.point (idx c) = p (scOrbitPoint A.π A.pr A.X c))
    (hΔ : ∀ c, W.factor (idx c) = D.d.rationalFactor (T.point c))
    (hm : T.Changes W idx) : W.Cancels := by
  have rep := A.representatives T.σ T.e T.action idx (fun c => T.read W p (W.D.point c))
    (T.read_point W idx p hp)
  rw [T.image] at rep
  have he : D.d.row W.D W.m (T.read W p) W.scalar = W := by
    have hf : (fun c => D.d.rationalFactor (T.read W p (W.D.point c))) = W.factor := by
      funext c
      obtain ⟨a, rfl⟩ := idx.surjective c
      rw [T.read_point W idx p hp, hΔ]
    unfold LieOrbitFactor.row
    rw [hf]
  obtain ⟨g, hg, _⟩ := D.m.exists_ambient_multiplier D.c D.q D.h D.J D.Z
    D.V D.face D.I D.first D.ramified
  suffices h : (D.d.row W.D W.m (T.read W p) W.scalar).Cancels by rw [he] at h; exact h
  refine D.m.ambient_row_cancels D.c D.q D.h D.J D.Z D.V D.face D.I D.point
    W.D W.m (T.read W p) W.scalar rep g hg ?_
  intro r s
  obtain ⟨r, rfl⟩ := idx.surjective r
  obtain ⟨s, rfl⟩ := idx.surjective s
  rw [T.read_point W idx p hp, T.read_point W idx p hp]
  exact hm g r s

end Refinement
end RamifiedDiagram
end Langlands.Endoscopy.Weighted
