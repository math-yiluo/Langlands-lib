import Langlands.Endoscopy.Classification.LocalPrincipalPairedCut
import Langlands.Endoscopy.Classification.LocalPrincipalMatrixRays

/-! # Rational powers and pinned chambers for paired cuts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits
open TwistedAubert Aubert.ActualCutComplex
open scoped PointInstances
universe u v r g m a b

set_option maxHeartbeats 1200000 in
/-- In compatible rational charts the paired geometric chamber construction gives
both families of matrix powers and pinned incidence at every positive exponent. -/
def PairedPowersStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {K : Type v} [NormedField K] [CharZero K]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType M.X.hom]
    {α : G ≅ G} {β : M ≅ M} {N : NormData α (Iso.refl H)} (L : LeviCoordinates α β)
    {Λ : Type r} {R : Index Λ} {l : Kind} {n : ℕ} (P : PairedAction N R l n K)
    (s : Cuts R.degree) (h : R.degree = l.dual.dim n), reflect s = s →
    let t : Cuts (l.dual.dim n) := h ▸ s
    let B := shape t
    let p := pairedProfile l (fun i : Fin n => cutWeight B (B.coordinateBlock (left l.dual i)))
    let T := BlockShape.ofLabels p
    let J := ↥(weyl R s)
    let W := fun j : J => weylBasis K l n j.val
    ∀ {O : J → GroupScheme (Spec (CommRingCat.of F))}
      [∀ j, IsAffine (O j).X.left] [∀ j, LocallyOfFiniteType (O j).X.hom]
      (Q : ∀ j, LeviCoordinates (Iso.refl H) (Iso.refl (O j)))
      {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
      {V : LocalGroup.{a}} {I' : J → LocalGroup.{b}}
      (D : Descent U θ I τ) (D' : ∀ j, Descent V 1 (I' j) 1)
      (e : OrbitModel U θ α) (f : OrbitModel V 1 (Iso.refl H))
      (i : OrbitModel I τ β) (i' : ∀ j, OrbitModel (I' j) 1 (Iso.refl (O j)))
      {E E' : Type v} [Field E] [TopologicalSpace E] [Field E'] [TopologicalSpace E']
      (ρ : U.X →* GeneralLinear (l.dual.dim n) E) (ρ' : J → V.X →* GeneralLinear (l.dim n) E')
      (φ : E →+* K) (ψ : E' →+* K) (π : Kˣ) (x : Eˣ) (y : E'ˣ),
      LeviModel L D e i → (∀ j, LeviModel (Q j) (D' j) f (i' j)) →
      (∀ z, z ∈ L.geometricGroupMap.range ↔ P.source z ∈ B.leviSubgroup K) →
      (∀ j z, z ∈ (Q j).geometricGroupMap.range ↔ (W j)⁻¹ * P.target z * W j ∈ T.leviSubgroup K) →
      IsEmbedding φ → IsEmbedding ψ →
      (∀ z, P.source (e.extend z) = Matrix.GeneralLinearGroup.map φ (ρ z)) →
      (∀ j z, (W j)⁻¹ * P.target (f.extend z) * W j = Matrix.GeneralLinearGroup.map ψ (ρ' j z)) →
      Units.map φ.toMonoidHom x = π → Units.map ψ.toMonoidHom y = π →
      ‖(π : K)‖ < 1 → (∀ σ, Units.map (P.coeff σ).toMonoidHom π = π) →
      ∃ (A : L.WeightMatrices B K Unit) (C : ∀ j, (Q j).WeightMatrices T K Unit)
        (Z : PairedWeights (k := l) (n := n) T (↑(B.length - 1))),
        (∀ z, A.value () z = P.source z * P.source (rationalPoints.mapEquiv (geometricTwist α) z)) ∧
        (∀ j z, (C j).value () z = (W j)⁻¹ * P.target z * W j) ∧
        (∀ q, Z.w (T.coordinateBlock q) = p q) ∧
        let X := fun k : ℕ => A.chamber (π ^ k) (cutWeight B)
        let Y := fun (j : J) (k : ℕ) => (C j).chamber (π ^ k) Z.w
        MatrixPowers G D e true B ρ (fun q => x ^ cutWeight B q) (fun k => i.chamber (X k)) ∧
        (∀ j, MatrixPowers H (D' j) f false T (ρ' j) (fun q => y ^ (2 * Z.w q))
          (fun k => (i' j).chamber (Y j k))) ∧
        ∀ k : ℕ, 0 < k → L.GeometricChamber (X k) ∧ (∀ j, (Q j).GeometricChamber (Y j k)) ∧
          PinnedChambers N e f (D.chart.i '' i.chamber (X k))
            (fun j => (D' j).chart.i '' (i' j).chamber (Y j k))

end Langlands.Endoscopy.Classification.PrincipalCuts
