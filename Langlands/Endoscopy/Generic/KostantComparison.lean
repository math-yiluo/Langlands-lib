import Langlands.Endoscopy.Generic.KostantTransfer
import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.TensorAveraging

/-! # Comparison on proper factors with the distinguished Kostant coefficient -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
open Packet ECR ClassicalPacket LieKernel LieTrace
open Whittaker
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u v w i g r o j b h z e a m p q k l d n s t y

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5500 in
/-- Factorwise geometric data for a fixed datum and splitting. The source
slice carries the distinguished coefficient of the ordinary Lie row. -/
inductive KostantInputs (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {C : Catalog.{u,v,w}}
    {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀) : Prop where
  | mk (_ : NonarchimedeanGroup X.G) (_ : NonarchimedeanGroup D.pos.G)
    (_ : NonarchimedeanGroup D.neg.G) (_ : NonarchimedeanGroup (D.pos.G × D.neg.G))
    (_ : X.μ.IsMulRightInvariant) (_ : D.pos.μ.IsMulRightInvariant) (_ : D.neg.μ.IsMulRightInvariant)
    (ψ : UnitaryAdditiveCharacter F)
    (O : Type m) (_ : Fintype O) (R : Type p) (_ : Fintype R)
    (R' : Type q) (_ : Fintype R')
    (plus : R → WhittakerDatum F D.pos.G) (minus : R' → WhittakerDatum F D.neg.G)
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
    (B' : GermModel.{h,j,z,q,d} ψ D.neg.μ D.neg.Q.characters R')
    (T : TensorExpansion D.tensor.adm D.tensor.irr B B')
    (_ : ContinuousSMul X.G A.Y) (_ : SMulCommClass X.G F A.Y)
    (_ : ContinuousSMul D.pos.G B.Y) (_ : SMulCommClass D.pos.G F B.Y)
    (_ : ContinuousSMul D.neg.G B'.Y) (_ : SMulCommClass D.neg.G F B'.Y)
    (a₀ : O) (b₀ b₁ b₂ : ℕ) (f : A.Y → Fin b₀ → F)
    (f₁ : B.Y → Fin b₁ → F) (f₂ : B'.Y → Fin b₂ → F)
    (I : Type y) (Y : I → OrbitRow X.μ A.Y) (Z : I → OrbitRow D.pos.μ B.Y)
    (Z' : I → OrbitRow D.neg.μ B'.Y) (r₁ r₂ : ℕ) (q₀ : I) (c : Fˣ)
    (K₀ : Type) (_ : Field K₀) (_ : Algebra F K₀) (G₀ H₀ : GroupScheme (Spec (CommRingCat.of F)))
    (_ : IsAffineHom G₀.X.hom) (_ : IsAffineHom H₀.X.hom)
    (_ : LocallyOfFiniteType G₀.X.hom) (_ : LocallyOfFiniteType H₀.X.hom)
    (D₀ : OrdinaryData G₀ H₀) (row : OrdinaryRow K₀ D₀) (i₀ : Fin row.X.n)
    (P₀ : Kernel G₀ ψ) (P₁ : Kernel H₀ ψ)
    (a : A.Y ≃ₜ+ Space G₀) (a' : T.model.Y ≃ₜ+ Space H₀)
    (forms : WeilData ψ A.β T.model.β) (Λ : O → ℂ)
    (E : A.Y ≃L[F] A.Y) (J : B.Y ≃L[F] B.Y) (J' : B'.Y ≃L[F] B'.Y) :
    (∀ x, A.β x x = P₀.pairing.form (a x) (a x)) →
    (∀ x, T.model.β x x = P₁.pairing.form (a' x) (a' x)) → forms.Kottwitz →
    D₀.Δ row.y (row.X.point i₀) = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    Λ a₀ = D₀.Δ row.y (row.X.point i₀) → (Y q₀).RegularSlices A.D c Λ →
    (Z q₀).RegularSlices B.D c (fun _ => 1) →
    (Z' q₀).RegularSlices B'.D c (fun _ => 1) →
    A.OrbitFiber f → B.OrbitFiber f₁ → B'.OrbitFiber f₂ →
    WhittakerLattices.{h,0,0,n} X.μ w'.U w'.χ ψ A.symm A.nondeg A.dY A.e (A.x a₀)
      (A.D.regular a₀) A.D.dim →
    (∀ x, WhittakerLattices.{h,0,0,s} D.pos.μ (plus x).U (plus x).χ ψ B.symm B.nondeg
      B.dY B.e (B.x x) (B.D.regular x) B.D.dim) →
    (∀ x, WhittakerLattices.{h,0,0,t} D.neg.μ (minus x).U (minus x).χ ψ B'.symm B'.nondeg
      B'.dY B'.e (B'.x x) (B'.D.regular x) B'.D.dim) →
    (letI := IsModuleTopology.isTopologicalAddGroup F A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F B.Y
     letI := IsModuleTopology.isTopologicalAddGroup F B'.Y
     ∀ x : LatticeCoset A.Y, ∃ m : ℕ, ∃ u : Fin m → LatticeCoset B.Y,
       ∃ v : Fin m → LatticeCoset B'.Y, ∀ S : Finset I, ∃ α : Fin m → ℂ, ∀ i ∈ S,
       (Y i).volume x = ∑ j, α j * ((Z i).volume (u j) * (Z' i).volume (v j))) →
    (letI := IsModuleTopology.isTopologicalAddGroup F A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F B.Y
     letI := IsModuleTopology.isTopologicalAddGroup F B'.Y
     let h₀ := isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg
     let h₁ := isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg
     let h₂ := isSelfDualBicharacter_pairingCharacter ψ B'.symm B'.nondeg
     ∀ (i : I) (U₀ : Finset (LatticeCoset A.Y)) (V₀ : Finset (LatticeCoset B.Y × LatticeCoset B'.Y)),
      ∃ S : Finset I, ∃ α : I → ℂ,
        (∀ x ∈ U₀, (P₀.gamma / P₁.gamma) * (Y i).gauss A.dY.measure h₀ x =
          ∑ j ∈ S, α j * (Y j).volume x) ∧
        (∀ x ∈ V₀, (Z i).gauss B.dY.measure h₁ x.1 * (Z' i).gauss B'.dY.measure h₂ x.2 =
          ∑ j ∈ S, α j * ((Z j).volume x.1 * (Z' j).volume x.2))) →
    Module.finrank F A.Y = A.D.dim + (r₁ + r₂) →
    Module.finrank F B.Y = B.D.dim + r₁ → Module.finrank F B'.Y = B'.D.dim + r₂ →
    FactorNeighborhoods (F := F) Y Z Z' A.e B.e B'.e A.D.dim B.D.dim B'.D.dim
      (fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)) →
    Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (∀ᶠ m in atTop, ∃ i z w, (Y q₀).ray A.D.dim c m = (z * w : ℂ) • (Y i).value ∧
      (Z q₀).ray B.D.dim c m = z • (Z i).value ∧ (Z' q₀).ray B'.D.dim c m = w • (Z' i).value) →
    A.OuterLift U.c E → B.OuterLift V.c J → B'.OuterLift N.c J' →
    TripleTransport Y Z Z' U.c V.c (.refl _) E J id →
    TripleTransport Y Z Z' U.c (.refl _) N.c E id J' →
    KostantInputs F X w' D U V N

/-- Separate orbit and lattice data with the signed ordinary transfer factor
suffice for comparison on the packet and its two factors. -/
def KostantComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {C : Catalog.{u,v,w}}
    {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀),
    KostantInputs.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} F X w' D U V N →
    (∀ i, ∀ Ω ℓ : functionals w'.U w'.χ (X.Q.π i), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) →
    (∀ wp : WhittakerDatum F D.pos.G, ∀ i, ∀ Ω ℓ : functionals wp.U wp.χ (D.pos.Q.π i),
      Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) →
    (∀ wn : WhittakerDatum F D.neg.G, ∀ i, ∀ Ω ℓ : functionals wn.U wn.χ (D.neg.Q.π i),
      Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω) →
    Nonempty (Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,max p q,k,max l d p q} X w' D)
end Langlands.Endoscopy.Generic
