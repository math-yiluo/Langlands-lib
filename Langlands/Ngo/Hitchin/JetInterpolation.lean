import Langlands.Ngo.Hitchin.Jet
import Langlands.AlgebraicGeometry.Modules.LinearStructure
import Langlands.AlgebraicGeometry.Modules.Tensor
import Langlands.AlgebraicGeometry.LocallyFreeRank
import Langlands.AlgebraicGeometry.Picard.LineBundle
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Simultaneous interpolation of jets of sections in large degree

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of Proposition 5.7.2,
printed p. 103: for `deg D` large, restricting sections of `c_D` to the truncated
formal neighbourhoods of finitely many distinct geometric points is surjective, and
the restriction map on the space of sections is flat.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

/-- Simultaneous jet interpolation for a family `c` of schemes over the curve indexed
by line bundles: for bounds `r` on the number of points and `L` on the jet length
there is a degree `d₀` such that, for every line bundle `D` of degree at least `d₀`,
every algebraically closed field `K` over `k`, at most `r` formal discs of `X_K` with
distinct centres, a jet length `N ≤ L` and trivializations of `c D` over the discs,
every prescribed family of truncated coefficients is the jet tuple of a section of
`c D` over `X_K`. -/
def JetInterpolation {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (c : LineBundle X.left → Over X.left) : Prop :=
  ∀ r L : ℕ, ∃ d₀ : ℤ, ∀ D : LineBundle X.left,
    d₀ ≤ (letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩; Scheme.Modules.degree k D.obj) →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (n : ℕ), n ≤ r → ∀ δ : Fin n → FormalDisc X t, Function.Injective (fun i => (δ i).point) →
      ∀ N : ℕ, N ≤ L → ∀ (J : Type u) (τ : ∀ i, DiscTrivialization (c D) (δ i) J)
        (w : Fin n × (J × Fin N) → K),
        ∃ s : Parameter X (c D) (Over.mk t),
          jetTuple (N := N) (RingHom.id K) (spec_id_comp (t := t)) δ τ s = w

/-- Flatness of simultaneous jet evaluation on the scheme of sections: with the same
uniformity as `JetInterpolation`, for every scheme `A` over `k` representing the
sections of `c D`, there is a flat morphism from `A_K` to the affine space of jet
coefficients whose value at every field-valued point of `A_K` is the jet tuple of the
section that point classifies. -/
def FlatJetEvaluation {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (c : LineBundle X.left → Over X.left) : Prop :=
  ∀ r L : ℕ, ∃ d₀ : ℤ, ∀ D : LineBundle X.left,
    d₀ ≤ (letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩; Scheme.Modules.degree k D.obj) →
    ∀ (A : Over (Spec (CommRingCat.of k)))
      (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X (c D))
      (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (n : ℕ), n ≤ r → ∀ δ : Fin n → FormalDisc X t, Function.Injective (fun i => (δ i).point) →
      ∀ N : ℕ, N ≤ L → ∀ (J : Type u) (τ : ∀ i, DiscTrivialization (c D) (δ i) J),
        ∃ ε : pullback A.hom t ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n × (J × Fin N)) K)),
          Flat ε ∧
          ∀ (Ω : Type u) [Field Ω] (φ : K →+* Ω) (b : Spec (CommRingCat.of Ω) ⟶ A.left)
            (hb : b ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t),
            pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb ≫ ε =
              Spec.map (CommRingCat.ofHom
                (MvPolynomial.eval₂Hom φ (jetTuple φ rfl δ τ (pointSection e b hb))))

/-- A family `c` of schemes over the curve is linear when there are finitely many
locally free modules `F i` of constant ranks `r i` and positive weights `e i` such that,
for every line bundle `D`, the points of `c D` are naturally the families of sections
of `F i ⊗ D ^ e i`. -/
def IsLinearCoefficientFamily {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (c : LineBundle X.left → Over X.left) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (F : ι → X.left.Modules) (r e : ι → ℕ),
    (∀ i, IsLocallyFreeOfRank (F i) (r i)) ∧ (∀ i, 0 < e i) ∧
    ∀ D : LineBundle X.left,
      Nonempty (LinearStructure (c D) (fun i => tensorObj (F i) (tensorPow D.obj (e i))))

/-- Jet interpolation in large degree for linear families on a smooth proper
geometrically connected curve. -/
def LinearJetInterpolationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (c : LineBundle X.left → Over X.left),
    IsLinearCoefficientFamily X c → JetInterpolation X c

/-- Flat jet evaluation in large degree for linear families on a smooth proper
geometrically connected curve. -/
def LinearFlatJetEvaluationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (c : LineBundle X.left → Over X.left),
    IsLinearCoefficientFamily X c → FlatJetEvaluation X c

/-- Every rational point of the base change of a smooth curve is the centre of a
formal disc. -/
def SmoothCurveFormalDiscStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom]
    (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (x : Spec (CommRingCat.of K) ⟶ X.left), x ≫ X.hom = t →
    ∃ δ : FormalDisc X t, δ.point = x

/-- A scheme over the curve whose points are the sections of locally free modules of
constant ranks `r i` is trivialized over every formal disc, with coordinates
`Σ i, Fin (r i)`. -/
def LinearDiscTrivializationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u)
    (E : ι → X.left.Modules) (r : ι → ℕ), (∀ i, IsLocallyFreeOfRank (E i) (r i)) →
    ∀ C : Over X.left, Nonempty (LinearStructure C E) →
    ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (δ : FormalDisc X t), Nonempty (DiscTrivialization C δ (Σ i, Fin (r i)))

end Langlands.Ngo.Hitchin
