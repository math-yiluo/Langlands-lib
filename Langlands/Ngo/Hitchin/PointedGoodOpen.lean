import Langlands.Ngo.DeltaCodimension.PointedEscape
import Langlands.Ngo.Hitchin.CameralDeltaLoci
import Langlands.Ngo.Hitchin.TwistedWeylAction
import Langlands.Ngo.Hitchin.WeylDeck
import Langlands.Ngo.Support.DeltaRegularity
import Langlands.AbelianScheme.ChevalleyRankSemicontinuity

/-! # The good open of a pointed defect stratification -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AbelianScheme Langlands.Ngo.Support
open scoped ENat

universe u v w z

namespace Langlands.Ngo.Hitchin

/-- Levels where the conjectural codimension bound fails on this chart. -/
def deficientLevels {B A : Scheme.{u}} (p : B ⟶ A) (Δ : GeometricDeltaFunction A) : Set ℕ :=
  {d | schemeCodim (pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) d) < (d : ℕ∞)}

/-- On the good open the defect is below every deficient level. This includes
the whole chart if there is no deficient level. -/
def IsGoodOpen {B A : Scheme.{u}} (p : B ⟶ A) (Δ : GeometricDeltaFunction A)
    (V : B.Opens) : Prop :=
  ∀ x : B, x ∈ V ↔ ∀ d ∈ deficientLevels p Δ, deltaAtPoint A Δ (p x) < d

/-- The first bad level, bounded defects and the comparison of the pointed
strata with the affine dimension strata of a group on a flat chart. -/
def GoodOpenCriterion : Prop :=
  ∀ (B A : Scheme.{u}) (p : B ⟶ A) (Δ : GeometricDeltaFunction A),
    ((∀ d, IsClosed {x : B | d ≤ deltaAtPoint A Δ (p x)}) →
      ∃! V : B.Opens, IsGoodOpen p Δ V) ∧
    ∀ V : B.Opens, IsGoodOpen p Δ V →
      (∀ d, IsLeast (deficientLevels p Δ) d →
        (V : Set B)ᶜ = ⋃ m ≥ d, pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) m) ∧
      (∀ b : ℕ, (∀ d ∈ deficientLevels p Δ, b < d) →
        {x : B | deltaAtPoint A Δ (p x) ≤ b} ⊆ V) ∧
      (DeltaExtensionInvariant A Δ → ∀ (S : Scheme.{u}) (r : S ⟶ B) [Flat r],
        Set.range r ⊆ V → ∀ (P : CommGroupScheme S) (n : ℕ),
        SmoothOfRelativeDimension n P.X.hom →
        (∀ (K : Type u) [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ S),
          ∃ a, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj P) a (Δ K (z ≫ r ≫ p))) →
        (∀ d, affineDimensionStratum P d =
          pointedAnisotropicDeltaStratum (r ≫ p) (deltaAtPoint A Δ) d) ∧
        IsDeltaRegular P ∧
        ∀ (Z : Set S) (d : ℕ), HasMinimumAffineDimension P Z d → (d : ℕ∞) ≤ schemeCodim Z)

attribute [local instance] finite_weylGroup

local instance smoothCurve {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] : Smooth X.hom :=
  SmoothOfRelativeDimension.smooth 1 X.hom

/-- Choose the degree threshold before the line bundle, mark and open.
The open can in particular be the inverse image of the anisotropic base. -/
def PointedGoodEscape : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (G : GroupScheme (Spec (.of k))) [IsAffineHom G.X.hom] (pin : SplitPinning G),
    GoodCharacteristic k pin.base →
    ∀ {I : Type v} [Finite I] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
      [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
      {R : RootDatum I M N} [R.IsReduced] (i : RootPairing.Equiv pin.rootDatum R)
      {Θ : Type w} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut},
      PreservesPinningBase pin i α →
      ∀ (U : ToralTwist X.hom τ α) {δ : ToralDilation k R} (E : U.Dilation δ)
        (W : U.Weyl) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
        (s : τ.F.obj (op P)) (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P =>
          τ.F.map t.op s),
        ∀ b : ℕ, ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
        (n : ℤ) < Curve.degree X D →
        let C := E.twistedBase D
        let π := E.twistedCover D
        let rs := E.twistedRegular D
        let σ := W.twistedAction E D
        let hπ := W.twistedAction_invariant E D
        ∀ (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
          (e : (schemeYoneda _).obj A ≅ base X C),
          let a := evaluation X e
          let B := regularBase X rs a
          let Δ := cameralDelta X rs a σ π hπ P (W.deckSections s hs) (deckCharacterAction α)
          DeltaExtensionInvariant B.left Δ ∧
          ∀ (x : A ⟶ X) (Q : (pointedBase X rs a π x).left.Opens),
            let p := Q.ι ≫ forgetToRegular X rs a π x
            HasDeltaLoci Q.toScheme (fun y => deltaAtPoint B.left Δ (p y)) ∧
            ∃ V : Q.toScheme.Opens, IsGoodOpen p Δ V ∧
              {y : Q.toScheme | deltaAtPoint B.left Δ (p y) ≤ b} ⊆ V

/-- Ngô §§5.6.5–6 and 7.8.2, with the escape estimate of §5.7.2. -/
def PointedGoodOpenStatement : Prop :=
  GoodOpenCriterion.{u} ∧ PointedGoodEscape.{u,v,w,z}

end Langlands.Ngo.Hitchin
