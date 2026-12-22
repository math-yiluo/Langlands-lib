import Langlands.Endoscopy.Weighted.FacetFaceAverage
import Langlands.Endoscopy.Weighted.FacetWeightSplit

/-! # Face weights and heights restricted to the Levi of a face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] {t : Transport R k}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The Borel structure on a relative flat, as used by the face weights. -/
local instance faceLeviRelativeMeas (S T : Set D.I) : MeasurableSpace (t.relative e S T) :=
  borel _
local instance faceLeviRelativeBorel (S T : Set D.I) : BorelSpace (t.relative e S T) := ⟨rfl⟩

/-- **Face weights and heights on the Levi of a face** (Waldspurger 2009, §5.3, proof of
Lemme 5.1: `v^Q_M(l) = v^L_M(l)` for `l ∈ L_d`, and the use of `Q' ∩ L` for the faces
`Q' ⊊ Q`). Let `J` be a rational parabolic `Q` of `G` with Levi `L` (roots `T`) and let `L`
also denote a slice of `J`, which carries the complete list of rational parabolics of `L` with
Levi `M`.

1. For `g ∈ L(F)`, the face weight of `Q` at `g` (the Arthur hull of the projected heights of the
   parabolics of `G` with Levi `M` contained in `Q`) is the Arthur hull of the projected heights of
   the parabolics of `L` with Levi `M` at `g`, the heights in `L` being taken with respect to the
   compact `K ∩ L(F)`.
2. For every rational parabolic `Q'` of `G` (roots `q'`) whose Levi `L'` has roots `T' ⊆ T`, there
   is a rational parabolic of `L` with Levi `L'` and roots `q' ∩ T` (namely `Q' ∩ L`), regarded
   as a parabolic of the ambient datum of the slice, such that on `L(F)` its face weight is that of
   `Q'` and its height in the common flat is that of `Q'`, and such that left translation by its
   points shifts the height of `Q'` on all of `G(F)` by their height in `L`.
3. A rational Levi of a rational parabolic of `L` is a rational Levi of a rational parabolic of
   `G` (the parabolic `Q_1 U_Q`), so that the Levi data of the lower terms in `L` are Levi data
   in `G`. -/
def FaceLeviStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {s : Transport T k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ →
    ∀ {Y : Inherited t S W v₀ e P} {J : Y.Parabolic T q} (L : J.Slice s v d),
    (∀ g : rationalPoints J.L.G,
      J.faceWeight (rationalPoints.map J.l g) =
        arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g)) ∧
    (∀ {T' q' : Set D.I} (K : Y.Parabolic T' q'), T' ⊆ T →
      ∃ J₂ : L.inherited.Parabolic T' (q' ∩ T),
        (∀ g : rationalPoints J.L.G,
          K.faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g) ∧
        (∀ g : rationalPoints J.L.G,
          (K.heightVector (rationalPoints.map J.l g) : V) = (J₂.heightVector g : V)) ∧
        ∀ (b : rationalPoints J₂.Q.P) (g : rationalPoints Y.C.G),
          (K.heightVector (rationalPoints.map J.l (rationalPoints.map J₂.Q.p b) * g) : V) =
            (J₂.heightVector (rationalPoints.map J₂.Q.p b) : V) + (K.heightVector g : V)) ∧
    ∀ {H L₁ : GroupScheme (Spec (CommRingCat.of F))} (q₁ : H ⟶ J.L.G) (i₁ : L₁ ⟶ H),
      IsParabolicSubgroup q₁ → IsRationalLeviSubgroup i₁ →
      ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ Y.C.G) (i : L₁ ⟶ Q),
        IsParabolicSubgroup q ∧ IsRationalLeviSubgroup i ∧ i ≫ q = i₁ ≫ q₁ ≫ J.l

end Langlands.Endoscopy.Weighted.Facet
