import Langlands.Endoscopy.Classification.LocalPrincipalRationalChamber

/-! # Ordinary and twisted norms on rational block embeddings -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer
open scoped PointInstances
universe u g m v r b

/-- The two matrix values used to test geometric chambers on rational Levi elements. -/
def matrixArgument {H : Type*} [Group H] (twisted : Bool) (τ : MulAut H) (x : H) : H :=
  if twisted then x * τ x else x

/-- A block embedding and its field projections give the radical and scalar
identities for ordinary values and for norms of an involutive twist. -/
def MatrixNormRayStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M}
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    (D : Descent U θ I τ) (i : OrbitModel I τ β) {L : LeviCoordinates α β}
    {n : ℕ} {B : BlockShape n} {K : Type v} [NormedField K] {J : Type r} [Nonempty J]
    (A : L.WeightMatrices B K J) {E : Type b} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    (ρ : U.X →ₜ* GeneralLinear n E) (f : J → E →+* K) (twisted : Bool),
    IsEmbedding ρ → (∀ j, IsEmbedding (f j)) →
    (∀ u ∈ D.chart.U, ρ u ∈ B.unipotentSubgroup E) →
    (∀ x, ρ (D.chart.i x) ∈ B.leviSubgroup E) →
    (if twisted then Function.Involutive θ else θ = 1) →
    (∀ j x, A.value j (L.geometricInclusion (i.extend x)) =
      Matrix.GeneralLinearGroup.map (f j) (ρ (D.chart.i (matrixArgument twisted τ x)))) →
    RadicalMatrices D i A ∧
    ∀ (z : Subgroup.center I.X) (c : Fin B.length → Eˣ) (π : Kˣ) (w : Fin B.length → ℤ),
      τ z.val = z.val → ρ (D.chart.i z.val) = B.blockScalar E c →
      (∀ j l, Units.map (f j).toMonoidHom (if twisted then c l * c l else c l) = π ^ (2 * w l)) →
      ∀ (k : ℕ) (j : J) (x : I.X),
        A.value j (L.geometricInclusion (i.extend (z.val ^ k * x))) =
          B.blockScalar K (fun l => π ^ (2 * w l)) ^ k * A.value j (L.geometricInclusion (i.extend x))

end Langlands.Endoscopy.Classification.PrincipalCuts
