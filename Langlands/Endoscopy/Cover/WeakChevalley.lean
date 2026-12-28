import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle
import Langlands.GroupScheme.Rational.ChevalleySystemSigns

/-! # The weak Chevalley system of the dual group in matrix coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic Parameter LocalDuality TransferFactor

universe u v w

/-- At parameter one, signs are inversion. The simple root points and signed
transport under the simple Tits elements characterize the pairs. -/
def IsWeakChevalley {W I X Y : Type*} [Group W] [AddCommGroup X] [AddCommGroup Y]
    {n : ℕ} {A : Subgroup (ComplexGL n × W)} {P : RootPairing I ℤ X Y} {b : P.Base}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}
    (h : DualTits.SimpleLifts A b j x) (Z : I → ComplexGL n) : Prop :=
  (∀ i ∈ b.support, EqOrInv (Z i) (x i (ofAdd 1))) ∧
  ∀ (a : b.support) i, EqOrInv (MulAut.conj (DualTits.simpleTits h a) (Z i))
    (Z (P.reflectionPerm a i))

/-- The signed points come from a Chevalley system of the pinned dual group,
and even the two matrix conditions determine the pairs uniquely. -/
def WeakChevalleyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) [Finite I]
    (P : SplitPairing F K T I) [P.IsReduced] (b : P.Base)
    (W : Type w) [Group W] (L : MatrixLGroup W) (D : PinnedDualGroup P b L)
    (h : DualTits.SimpleLifts L.group b D.torusEmbedding D.rootEmbedding),
    ∃ x : ∀ α, D.pinning.RootParametrization α,
      D.pinning.IsChevalleySystem x ∧
      (∀ a : D.pinning.base.support, (x a).unitPoint =
        (D.pinning.normalizedSimpleRootParametrizations a).unitPoint) ∧
      let Z := fun i => D.matrix (x (D.datum.indexEquiv.symm i)).unitPoint
      IsWeakChevalley h Z ∧ ∀ Z', IsWeakChevalley h Z' → ∀ i, EqOrInv (Z' i) (Z i)

end Langlands.Endoscopy.Cover
