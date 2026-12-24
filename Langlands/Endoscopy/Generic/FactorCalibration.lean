import Langlands.Endoscopy.Generic.TensorAveraging
import Langlands.Endoscopy.Generic.TensorTransfer
import Langlands.Endoscopy.Generic.TensorCharts
import Langlands.Endoscopy.Generic.TensorCosets
import Langlands.Endoscopy.Generic.CalibratedGerms

/-! # Comparison at an ordered split from three individual systems of orbital data -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
open LocalClassField LocalFactor.PadicAbelian Packet ECR ClassicalPacket

open Whittaker

universe u v w i g r o j b h z e a m p q k l d n s t y

variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀}
private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

/-- At most one independent functional on each individual representation.
There is no condition on the number of representations admitting one. -/
def ClassicalPacket.FunctionalBound {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier S P)
    (w' : WhittakerDatum F.Carrier X.G) : Prop :=
  ∀ i, ∀ Ω ℓ : functionals w'.U w'.χ (X.Q.π i), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω

/-- Local input for one ordered split with the two target groups treated
separately, before using the individual multiplicity bounds. -/
inductive FactorCalibration (F : PadicField.{0} p₀) {C : Catalog.{u,v,w}}
    {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier S P)
    (w' : WhittakerDatum F.Carrier X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F.Carrier S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀) : Prop where
  | mk (_ : NonarchimedeanGroup X.G) (_ : NonarchimedeanGroup D.pos.G)
    (_ : NonarchimedeanGroup D.neg.G) (_ : NonarchimedeanGroup (D.pos.G × D.neg.G))
    (_ : X.μ.IsMulRightInvariant) (_ : D.pos.μ.IsMulRightInvariant) (_ : D.neg.μ.IsMulRightInvariant)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (dF : SelfDualHaar F.canonicalTopologicalData ψ)
    (O : Type m) (_ : Fintype O) (R : Type p) (_ : Fintype R)
    (R' : Type q) (_ : Fintype R')
    (plus : R → WhittakerDatum F.Carrier D.pos.G) (minus : R' → WhittakerDatum F.Carrier D.neg.G)
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
    (B' : GermModel.{h,j,z,q,d} ψ D.neg.μ D.neg.Q.characters R')
    (_ : ContinuousSMul X.G A.Y) (_ : SMulCommClass X.G F.Carrier A.Y)
    (_ : ContinuousSMul D.pos.G B.Y) (_ : SMulCommClass D.pos.G F.Carrier B.Y)
    (_ : ContinuousSMul D.neg.G B'.Y) (_ : SMulCommClass D.neg.G F.Carrier B'.Y)
    (a₀ : O) (b₀ b₁ b₂ : ℕ) (f : A.Y → Fin b₀ → F.Carrier)
    (f₁ : B.Y → Fin b₁ → F.Carrier) (f₂ : B'.Y → Fin b₂ → F.Carrier)
    (I : Type y) (Y : I → OrbitRow X.μ A.Y) (Z : I → OrbitRow D.pos.μ B.Y)
    (Z' : I → OrbitRow D.neg.μ B'.Y) (r₁ r₂ : ℕ) (q₀ : I) (c : F.Carrierˣ)
    (C₀ C₁ C₂ : CartanLines F.Carrier)
    (W W₁ W₂ : Type)
    (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (_ : AddCommGroup W₁) (_ : Module ℂ W₁) (_ : FiniteDimensional ℂ W₁)
    (_ : AddCommGroup W₂) (_ : Module ℂ W₂) (_ : FiniteDimensional ℂ W₂)
    (τ : Module.End ℂ W) (τ₁ : Module.End ℂ W₁) (τ₂ : Module.End ℂ W₂)
    (Q Q' : Type) (Δ : Outer.WhittakerFactors Q Q')
    (Λ : O → ℂ) (t : Fin (Y q₀).count → Q) (δ : Fin (Y q₀).count → Q')
    (weights : Fin (Y q₀).count → ℂ) (E : A.Y ≃L[F.Carrier] A.Y)
    (J : B.Y ≃L[F.Carrier] B.Y) (J' : B'.Y ≃L[F.Carrier] B'.Y) :
    ClassicalTriple A.β B.β B'.β C₀ C₁ C₂ →
    TorusAction C₀ τ → TorusAction C₁ τ₁ → TorusAction C₂ τ₂ →
    (Δ.epsilon : ℂ) = spectralTate F.canonicalTopologicalData ψ dF C₀.a τ /
      (spectralTate F.canonicalTopologicalData ψ dF C₁.a τ₁ *
        spectralTate F.canonicalTopologicalData ψ dF C₂.a τ₂) →
    (∀ j, ((Y q₀).term j).weight = weights j * Δ.weight (t j) (δ j)) →
    ((Y q₀).withWeights (fun j => weights j * splittingWeight Δ (t j) (δ j))).RegularSlices A.D c Λ →
    Λ a₀ = 1 → (Z q₀).RegularSlices B.D c (fun _ => 1) →
    (Z' q₀).RegularSlices B'.D c (fun _ => 1) →
    A.OrbitFiber f → B.OrbitFiber f₁ → B'.OrbitFiber f₂ →
    WhittakerLattices.{h,0,0,n} X.μ w'.U w'.χ ψ A.symm A.nondeg A.dY A.e (A.x a₀)
      (A.D.regular a₀) A.D.dim →
    (∀ x, WhittakerLattices.{h,0,0,s} D.pos.μ (plus x).U (plus x).χ ψ B.symm B.nondeg
      B.dY B.e (B.x x) (B.D.regular x) B.D.dim) →
    (∀ x, WhittakerLattices.{h,0,0,t} D.neg.μ (minus x).U (minus x).χ ψ B'.symm B'.nondeg
      B'.dY B'.e (B'.x x) (B'.D.regular x) B'.D.dim) →
    (letI := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B'.Y
     ∀ x : LatticeCoset A.Y, ∃ m : ℕ, ∃ u : Fin m → LatticeCoset B.Y,
       ∃ v : Fin m → LatticeCoset B'.Y, ∀ S : Finset I, ∃ α : Fin m → ℂ, ∀ i ∈ S,
       (Y i).volume x = ∑ j, α j * ((Z i).volume (u j) * (Z' i).volume (v j))) →
    (letI := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B'.Y
     let h₀ := isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg
     let h₁ := isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg
     let h₂ := isSelfDualBicharacter_pairingCharacter ψ B'.symm B'.nondeg
     ∀ (i : I) (U₀ : Finset (LatticeCoset A.Y)) (V₀ : Finset (LatticeCoset B.Y × LatticeCoset B'.Y)),
      ∃ S : Finset I, ∃ α : I → ℂ,
        (∀ x ∈ U₀, (Δ.epsilon : ℂ)⁻¹ * (Y i).gauss A.dY.measure h₀ x =
          ∑ j ∈ S, α j * (Y j).volume x) ∧
        (∀ x ∈ V₀, (Z i).gauss B.dY.measure h₁ x.1 * (Z' i).gauss B'.dY.measure h₂ x.2 =
          ∑ j ∈ S, α j * ((Z j).volume x.1 * (Z' j).volume x.2))) →
    Module.finrank F.Carrier A.Y = A.D.dim + (r₁ + r₂) →
    Module.finrank F.Carrier B.Y = B.D.dim + r₁ → Module.finrank F.Carrier B'.Y = B'.D.dim + r₂ →
    FactorNeighborhoods (F := F.Carrier) Y Z Z' A.e B.e B'.e A.D.dim B.D.dim B'.D.dim
      (fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g)) →
    Tendsto (fun n : ℕ => ((c : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (∀ᶠ m in atTop, ∃ i z w, (Y q₀).ray A.D.dim c m = (z * w : ℂ) • (Y i).value ∧
      (Z q₀).ray B.D.dim c m = z • (Z i).value ∧ (Z' q₀).ray B'.D.dim c m = w • (Z' i).value) →
    A.OuterLift U.c E → B.OuterLift V.c J → B'.OuterLift N.c J' →
    TripleTransport Y Z Z' U.c V.c (.refl _) E J id →
    TripleTransport Y Z Z' U.c (.refl _) N.c E id J' →
    FactorCalibration F X w' D U V N

/-- The local calculation with separate orbits and Whittaker lattices gives
the connected comparison for the specified source datum and split. -/
def FactorCalibrationStatement : Prop :=
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{0} p₀) {C : Catalog.{u,v,w}}
    {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier S P)
    (w' : WhittakerDatum F.Carrier X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F.Carrier S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀),
    FactorCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,q,k,l,d,n,s,t,y} F X w' D U V N →
    X.FunctionalBound w' → (∀ wp, D.pos.FunctionalBound wp) → (∀ wn, D.neg.FunctionalBound wn) →
    Nonempty (Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,max p q,k,max l d p q} X w' D)

end Langlands.Endoscopy.Generic
