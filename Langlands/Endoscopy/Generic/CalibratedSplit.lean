import Langlands.Endoscopy.Generic.CalibratedGerms
import Langlands.Endoscopy.Generic.CoupledRows
import Langlands.Endoscopy.Generic.ProductMultiplicity

/-! # The local calculation for one ordered endoscopic split -/

noncomputable section
open scoped Topology Classical
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
open LocalClassField LocalFactor.PadicAbelian Packet ECR ClassicalPacket

universe u v w i g r o j b h z e a m p k l n q s

variable {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀}
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

/-- Orbit data for the comparison before averaging. The two Whittaker lattice
conditions omit the individual multiplicity bounds. -/
inductive SplitCalibration (F : PadicField.{0} p₀) {C : Catalog.{u,v,w}}
    {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier S P)
    (w' : WhittakerDatum F.Carrier X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F.Carrier S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀) : Prop where
  | mk (_ : NonarchimedeanGroup X.G) (_ : NonarchimedeanGroup (D.pos.G × D.neg.G))
    (ψ : UnitaryAdditiveCharacter F.Carrier) (dF : SelfDualHaar F.canonicalTopologicalData ψ)
    (O : Type m) (_ : Fintype O) (R : Type p) (_ : Fintype R)
    (plus : R → WhittakerDatum F.Carrier D.pos.G) (minus : R → WhittakerDatum F.Carrier D.neg.G)
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ (D.pos.μ.prod D.neg.μ) (D.tensor.characters D.pos D.neg) R)
    (_ : ContinuousSMul X.G A.Y) (_ : SMulCommClass X.G F.Carrier A.Y)
    (_ : ContinuousSMul (D.pos.G × D.neg.G) B.Y) (_ : SMulCommClass (D.pos.G × D.neg.G) F.Carrier B.Y)
    (a₀ : O) (d d' : ℕ) (f : A.Y → Fin d → F.Carrier) (f' : B.Y → Fin d' → F.Carrier)
    (I : Type s) (Y : I → OrbitRow X.μ A.Y) (Z : I → OrbitRow (D.pos.μ.prod D.neg.μ) B.Y)
    (rank : ℕ) (q₀ : I) (c : F.Carrierˣ) (L : GermBracket F.Carrier A.Y) (L' : GermBracket F.Carrier B.Y)
    (V₁ V₂ : Type)
    (_ : AddCommGroup V₁) (_ : Module F.Carrier V₁) (_ : FiniteDimensional F.Carrier V₁)
    (_ : TopologicalSpace V₁) (_ : IsModuleTopology F.Carrier V₁)
    (_ : AddCommGroup V₂) (_ : Module F.Carrier V₂) (_ : FiniteDimensional F.Carrier V₂)
    (_ : TopologicalSpace V₂) (_ : IsModuleTopology F.Carrier V₂)
    (β₁ : LinearMap.BilinForm F.Carrier V₁) (β₂ : LinearMap.BilinForm F.Carrier V₂)
    (C₀ C₁ C₂ : CartanLines F.Carrier) (ι : B.Y ≃ₗ[F.Carrier] V₁ × V₂)
    (W W₁ W₂ : Type)
    (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (_ : AddCommGroup W₁) (_ : Module ℂ W₁) (_ : FiniteDimensional ℂ W₁)
    (_ : AddCommGroup W₂) (_ : Module ℂ W₂) (_ : FiniteDimensional ℂ W₂)
    (τ : Module.End ℂ W) (τ₁ : Module.End ℂ W₁) (τ₂ : Module.End ℂ W₂)
    (Q Q' : Type) (Δ : Outer.WhittakerFactors Q Q')
    (Λ : O → ℂ) (t : Fin (Y q₀).count → Q) (δ : Fin (Y q₀).count → Q')
    (weights : Fin (Y q₀).count → ℂ) (E : A.Y ≃L[F.Carrier] A.Y) (E₁ E₂ : B.Y ≃L[F.Carrier] B.Y) :
    ClassicalTriple A.β β₁ β₂ C₀ C₁ C₂ →
    (∀ x y, B.β x y = β₁ (ι x).1 (ι y).1 + β₂ (ι x).2 (ι y).2) →
    TorusAction C₀ τ → TorusAction C₁ τ₁ → TorusAction C₂ τ₂ →
    (Δ.epsilon : ℂ) = spectralTate F.canonicalTopologicalData ψ dF C₀.a τ /
      (spectralTate F.canonicalTopologicalData ψ dF C₁.a τ₁ *
        spectralTate F.canonicalTopologicalData ψ dF C₂.a τ₂) →
    (∀ j, ((Y q₀).term j).weight = weights j * Δ.weight (t j) (δ j)) →
    ((Y q₀).withWeights (fun j => weights j * splittingWeight Δ (t j) (δ j))).RegularSlices A.D c Λ → Λ a₀ = 1 → A.OrbitFiber f → B.OrbitFiber f' →
    WhittakerLattices.{h,0,0,n} X.μ w'.U w'.χ ψ A.symm A.nondeg A.dY A.e (A.x a₀)
      (A.D.regular a₀) A.D.dim →
    (∀ r, WhittakerLattices.{h,0,0,q} (D.pos.μ.prod D.neg.μ) ((plus r).U.prod (minus r).U)
      (prodCharacter (plus r).χ (minus r).χ) ψ B.symm B.nondeg B.dY B.e (B.x r)
      (B.D.regular r) B.D.dim) →
    (letI := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B.Y
     CosetVolumes Y Z) →
    (letI := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B.Y
     CosetIntegrals Y Z A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      B.dY.measure (isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg)
      (fourierTransferFactor ψ A.β B.β)) →
    Module.finrank F.Carrier A.Y = A.D.dim + rank → Module.finrank F.Carrier B.Y = B.D.dim + rank →
    (letI := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
     letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B.Y
     OrbitalNeighborhoods Y Z F.Carrier A.e B.e A.D.dim B.D.dim
      (fun f g => D.transfer.matching _ _ _ D.xi (U.lift f).val (productTest D V N g))) →
    Tendsto (fun n : ℕ => ((c : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (letI := L.ring
     letI := L.algebra
     letI := L'.ring
     letI := L'.algebra
     ∀ᶠ n : ℕ in atTop, ∃ i, (Y q₀).SquareShift (Y i) A.D.dim (c ^ n) ∧
       (Z q₀).SquareShift (Z i) B.D.dim (c ^ n)) →
    (Z q₀).RegularSlices B.D c (fun _ => 1) →
    A.OuterLift U.c E → B.OuterLift (productAut V.c (.refl _)) E₁ → B.OuterLift (productAut (.refl _) N.c) E₂ →
    CoupledRows Y Z U.c (productAut V.c (.refl _)) E E₁ → CoupledRows Y Z U.c (productAut (.refl _) N.c) E E₂ →
    SplitCalibration F X w' D U V N

/-- Local comparison from orbital data and the three multiplicity bounds. -/
def CalibratedSplitStatement : Prop :=
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{0} p₀) {C : Catalog.{u,v,w}}
    {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F.Carrier S P)
    (w' : WhittakerDatum F.Carrier X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F.Carrier S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀),
    SplitCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q,s} F X w' D U V N →
    UnitMultiplicity w'.U w'.χ X.Q.π →
    (∀ wp : WhittakerDatum F.Carrier D.pos.G, UnitMultiplicity wp.U wp.χ D.pos.Q.π) →
    (∀ wn : WhittakerDatum F.Carrier D.neg.G, UnitMultiplicity wn.U wn.χ D.neg.Q.π) →
    Nonempty (SplitGerms.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q} X w' D U V N)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.CalibratedSplitStatement
