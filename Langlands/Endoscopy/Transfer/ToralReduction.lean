import Langlands.Endoscopy.Transfer.UnitLemma.Toral
import Langlands.Endoscopy.Transfer.EllipticComparison
import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection

/-! # From toral units to the spherical spectral comparison

Each frame in the family for `ToralOrigin`, `ToralSystem` and `ToralReductionStatement` contains
a geometric datum with `TransferFactor.Toral.IsTorusCorrespondence`. The unit equalities
remain hypotheses on the family.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ComplexInnerProductSpace
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke UnitLemma
open scoped SimultaneousTransfer.PointInstances
attribute [local instance] ToralFrame.ma ToralFrame.ha ToralFrame.ja ToralFrame.mx ToralFrame.hx
  ToralFrame.jx ToralFrame.mf ToralFrame.hf ToralFrame.jf

universe u v w

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G} {D : Source α}
  {U : SourceLevel D}

/-- The values at one arise from a single toral distribution, evaluated
on geometric transfer of the Levi unit and on the auxiliary unit.
No lift of a spherical homomorphism to the auxiliary torus is required. -/
def ToralOrigin (t : ToralFrame U) (l r : U.algebra →ₗ[ℂ] ℂ) : Prop :=
  t.S.TorusMeasures ∧
  ∃ (h : t.T.Converges) (k : t.S.Converges)
    (R : ∀ δ : t.N.rows t.E, t.N.Representatives t.E δ.val)
    (T : (t.T.tests h).Q →ₗ[ℂ] (t.S.tests k).Q)
    (d : (t.S.tests k).Q →ₗ[ℂ] ℂ),
    (t.B.matching h k R).IsTransfer T ∧
    l 1 = restrict (t.T.tests h) t.W.test (d.comp T) 1 ∧
    r 1 = restrict (t.S.tests k) t.A.left d 1

/-- Elliptic comparison data with the two unit evaluations traced to toral
data, and a total squared norm bound on finite sets covering the indices. -/
structure ToralSystem (family : Set (ToralFrame U)) (P : Tests.{u,u})
    (l r : U.algebra →ₗ[ℂ] P.Test) where
  V : Type w
  [group : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  I : Type w
  Γ : Type w
  [symmetry : Group Γ]
  L : EllipticFamily P l r V I Γ
  origin : ∀ i, ∃ t ∈ family, ToralOrigin t
    (restrict P l (L.realize (L.usual i))) (restrict P l (L.realize (L.triplet i)))
  bound : ∀ i, ∃ s : Finset I, i ∈ s ∧
    ∑ j ∈ s, ‖L.usual j‖ ^ 2 ≤ ∑ j ∈ s, ‖L.triplet j‖ ^ 2

attribute [local instance] ToralSystem.group ToralSystem.inner ToralSystem.symmetry

/-- An unramified generator with the two Satake restriction formulas,
or a generator vanishing on the auxiliary spherical tests whose transfer
is orthogonal to the usual toral transfers in this system. -/
def ToralSystem.Generator {family : Set (ToralFrame U)} {P Q : Tests.{u,u}}
    {l r : U.algebra →ₗ[ℂ] P.Test} (B : ToralSystem.{u,w} family P l r)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (T : P.Q →ₗ[ℂ] Q.Q) (a : Y →ₗ[ℂ] Q.Test)
    {C : Type v} [CommRing C] [Algebra ℂ C] (i : U.algebra →ₗ[ℂ] C) (j : Y →ₗ[ℂ] C)
    (d : Q.Q →ₗ[ℂ] ℂ) : Prop :=
  (∃ (z : B.I) (e : C →ₗ[ℂ] ℂ), d.comp T = B.L.realize (B.L.usual z) ∧
    restrict Q a d = e.comp j ∧
    restrict P l (B.L.realize (B.L.triplet z)) = e.comp i ∧
    restrict P r (B.L.realize (B.L.triplet z)) = e.comp i) ∨
  (restrict Q a d = 0 ∧ ∃ x, d.comp T = B.L.realize x ∧ ∀ z, ⟪B.L.usual z, x⟫ = 0)

end

attribute [local instance] ToralSystem.group ToralSystem.inner ToralSystem.symmetry

/-- Transfer the toral unit evaluations to elliptic lines and deduce
spherical matching under separation by the indicated generators. -/
def ToralReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (D : Source α) (U : SourceLevel D) (family : Set (ToralFrame U)),
    ToralUnits U family →
    (∀ t ∈ family, ∀ l r, ToralOrigin t l r → l 1 = r 1) ∧
    (∀ (P : Tests.{u,u}) (l r : U.algebra →ₗ[ℂ] P.Test)
      (B : ToralSystem.{u,w} family P l r), B.L.usual = B.L.triplet) ∧
    ∀ (H J : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
      [IsAffine H.X.left] [IsAffine J.X.left]
      [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
      (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (E : Auxiliary θ φ)
      (S : Stable E) (B : Factors N D S), N.CompatibleMeasures D S → S.TorusMeasures →
    ∀ (h : D.Converges) (k : S.Converges)
      (R : ∀ δ : N.rows E, N.Representatives E δ.val)
      (T : (D.tests h).Q →ₗ[ℂ] (S.tests k).Q), (B.matching h k R).IsTransfer T →
    ∀ (V : AuxiliaryLevel S) (A : Actions V)
      (r : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G)), U.RightAction r →
    ∀ (C : Type v) [CommRing C] [Algebra ℂ C] (i : U.algebra →ₐ[ℂ] C) (j : V.algebra →ₐ[ℂ] C),
      (∀ x y, i x = j y → A.left y = A.right y) →
      (∀ z : (S.tests k).Q, (∀ (L : ToralSystem.{u,w} family (D.tests h) U.test r)
        (d : (S.tests k).Q →ₗ[ℂ] ℂ),
        L.Generator (Q := S.tests k) T A.left i.toLinearMap j.toLinearMap d → d z = 0) → z = 0) →
      Compatible B U A r i j ∧ UnitMatches B U A ∧
        ∀ b : U.algebra →ₐ[ℂ] V.algebra, j.comp b = i → ∀ x, PairMatches B U A r x (b x)

end Langlands.Endoscopy.Transfer.Spherical
