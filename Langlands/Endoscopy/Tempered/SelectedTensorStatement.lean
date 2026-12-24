import Langlands.Endoscopy.Tempered.SelectedSupportStatement
import Langlands.Endoscopy.Tempered.InducedOrbitStatement
import Langlands.Endoscopy.Generic.ClassicalStepProof
import Langlands.Endoscopy.Generic.TensorRegular
import Langlands.Endoscopy.Generic.TensorTransfer

/-! # The connected regular test from the two endoscopic factors -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open Langlands.Endoscopy.Generic Generic.ClassicalPacket Induction

universe u v w i g r o a j x k s t h j' b' v' e' p q m d l l' n n₁ n₂ z

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

/-- The two packets and their individual Whittaker data, indexed separately
by the two sets of regular orbits. -/
structure TensorPackets where
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [value : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  left : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j',b',h,v',e'} F P.B.S P.pair.split.pos.param
  right : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j',b',h,v',e'} F P.B.S P.pair.split.neg.param
  pos : left.full left.w₀ = P.pair.posPacket
  neg : right.full right.w₀ = P.pair.negPacket
  product : ProductData left right
  first : TableChart P.B left left.w₀
  second : TableChart P.B right right.w₀
  R : Type p
  S : Type q
  [finiteR : Fintype R]
  [finiteS : Fintype S]
  plus : R → WhittakerDatum F left.G
  minus : S → WhittakerDatum F right.G
  genericLeft : ∀ b, left.GenericAt (plus b)
  genericRight : ∀ b, right.GenericAt (minus b)

attribute [instance] TensorPackets.field TensorPackets.charZero TensorPackets.value
  TensorPackets.topology TensorPackets.localField TensorPackets.finiteR TensorPackets.finiteS

variable {P} (X : P.TensorPackets.{u,v,w,i,g,r,o,a,h,j',b',v',e',p,q})

/-- Use the product character and the product of the two component pairings. -/
def TensorPackets.target : P.SelectedTarget.{u,v,w,i,g,r,o,a,h,j',b',v',e',max p q,b'} where
  F := X.F
  left := X.left
  right := X.right
  pos := X.pos
  neg := X.neg
  product := X.product
  first := X.first
  second := X.second
  B := X.R × X.S
  U b := (X.plus b.1).U.prod (X.minus b.2).U
  χ b := prodCharacter (X.plus b.1).χ (X.minus b.2).χ
  param := X.left.T × X.right.T
  labels b i t := (X.left.d (X.plus b.1)).value i.1 t.1 * (X.right.d (X.minus b.2)).value i.2 t.2
  weight b i := by
    dsimp only [Prod.fst_one, Prod.snd_one]
    rw [X.left.trace_one, X.right.trace_one, one_mul]
  strong b := (productStrong (X.plus b.1).U (X.minus b.2).U (X.plus b.1).χ (X.minus b.2).χ).2
    X.left.Q.π X.right.Q.π (X.left.d (X.plus b.1)).value (X.right.d (X.minus b.2)).value
    (X.genericLeft b.1) (X.genericRight b.2)

variable [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H]
    (Y : P.SelectedSource.{u,v,w,i,g,r,o,a,j,x,t})

set_option maxHeartbeats 2500000 in
/-- Joint matching through a tensor product of orbital rows. The two ranks
add on the source and the two scalar factors multiply on the common ray. -/
def TensorRows (D : ∀ b, Splitting.{g,max g x,s,k} (Y.Y b))
    {ψ : UnitaryAdditiveCharacter X.F} {O : Type m} [Fintype O]
    (A : GermModel.{g,max j k,s,m,d} ψ P.haar (occurrenceFamily D) O)
    (B : GermModel.{h,j',v',p,l} ψ X.left.μ X.left.Q.characters X.R)
    (C : GermModel.{h,j',v',q,l'} ψ X.right.μ X.right.Q.characters X.S)
    (T : TensorExpansion X.product.adm X.product.irr B C)
    (a₀ : O) (Δ : O → ℂ) : Prop :=
  letI := t2Space_of_finiteDimensional X.F B.Y
  letI := t2Space_of_finiteDimensional X.F C.Y
  letI : MulAction (X.left.G × X.right.G) (B.Y × C.Y) := T.model.act
  letI := IsModuleTopology.isTopologicalAddGroup X.F A.Y
  letI := IsModuleTopology.isTopologicalAddGroup X.F T.model.Y
  ∃ (Q : Type z) (J : Q → OrbitRow P.haar A.Y) (K : Q → OrbitRow X.left.μ B.Y)
    (L : Q → OrbitRow X.right.μ C.Y) (M : Q → OrbitRow (X.left.μ.prod X.right.μ) T.model.Y)
    (r₁ r₂ : ℕ) (q₀ : Q) (c : X.Fˣ),
    (∀ i, TensorRow (K i) (L i) (M i)) ∧ CosetVolumes J M ∧
    CosetIntegrals J M A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      T.model.dY.measure (isSelfDualBicharacter_pairingCharacter ψ T.model.symm T.model.nondeg)
      (Δ a₀)⁻¹ ∧
    Module.finrank X.F A.Y = A.D.dim + (r₁ + r₂) ∧
    Module.finrank X.F B.Y = B.D.dim + r₁ ∧ Module.finrank X.F C.Y = C.D.dim + r₂ ∧
    OrbitalNeighborhoods J M X.F A.e T.model.e A.D.dim T.model.D.dim X.target.matchTest ∧
    Tendsto (fun m : ℕ => ((c : X.F) ^ 2) ^ m) atTop (𝓝 0) ∧ ‖dilationRadius c‖ < 1 ∧
    (∀ᶠ m in atTop, ∃ i z w, (J q₀).ray A.D.dim c m = (z * w : ℂ) • (J i).value ∧
      (K q₀).ray B.D.dim c m = z • (K i).value ∧ (L q₀).ray C.D.dim c m = w • (L i).value) ∧
    (J q₀).RegularSlices A.D c Δ ∧ (K q₀).RegularSlices B.D c (fun _ => 1) ∧
    (L q₀).RegularSlices C.D c (fun _ => 1)

end TablePlace

set_option maxHeartbeats 2500000 in
/-- Produce a regular test on the connected induction with all three outer
compatibilities and compute the Fourier factor for the given additive character. -/
def SelectedTensorStatement : Prop :=
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}} [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H] [SigmaCompactSpace P.H] [P.haar.Regular] [P.haar.IsMulRightInvariant]
    (X : P.TensorPackets.{u,v,w,i,g,r,o,a,h,j',b',v',e',p,q})
    [X.left.μ.IsMulRightInvariant] [X.right.μ.IsMulRightInvariant]
    [NonarchimedeanGroup (X.left.G × X.right.G)]
    (Y : P.SelectedSource.{u,v,w,i,g,r,o,a,j,x,t})
    (D : ∀ b, Splitting.{g,max g x,s,k} (Y.Y b))
    (ψ : UnitaryAdditiveCharacter X.F) {O : Type m} [Fintype O]
    (A : GermModel.{g,max j k,s,m,d} ψ P.haar (occurrenceFamily D) O)
    (B : GermModel.{h,j',v',p,l} ψ X.left.μ X.left.Q.characters X.R)
    (C : GermModel.{h,j',v',q,l'} ψ X.right.μ X.right.Q.characters X.S)
    (T : TensorExpansion X.product.adm X.product.irr B C)
    [ContinuousSMul P.H A.Y] [SMulCommClass P.H X.F A.Y]
    [ContinuousSMul X.left.G B.Y] [SMulCommClass X.left.G X.F B.Y]
    [ContinuousSMul X.right.G C.Y] [SMulCommClass X.right.G X.F C.Y]
    {b b₁ b₂ : ℕ} (f : A.Y → Fin b → X.F) (f₁ : B.Y → Fin b₁ → X.F) (f₂ : C.Y → Fin b₂ → X.F)
    (a₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ),
    InducedWhittaker.Cells Y.par.P Y.par.split.projection Y.par.half Y.U Y.χ Y.M Y.ξ →
    (∀ b, IsSmooth ((Y.ρ.rep b).comp Y.par.split.projection)) →
    (∀ b, Nontrivial (functionals Y.M Y.ξ (Y.ρ.rep b)) →
      Module.finrank ℂ (functionals Y.M Y.ξ (Y.ρ.rep b)) = 1) →
    A.OrbitFiber f → B.OrbitFiber f₁ → C.OrbitFiber f₂ →
    WhittakerLattices.{g,0,0,n} P.haar Y.U Y.χ ψ A.symm A.nondeg A.dY A.e (A.x a₀)
      (A.D.regular a₀) A.D.dim →
    (∀ b, GermModel.Lattices.{h,j',v',p,l,n₁} B b (X.plus b).U (X.plus b).χ) →
    (∀ b, GermModel.Lattices.{h,j',v',q,l',n₂} C b (X.minus b).U (X.minus b).χ) →
    A.Symmetry P.c → B.Symmetry X.first.c → C.Symmetry X.second.c →
    forms.Kottwitz → Δ a₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    TablePlace.TensorRows.{u,v,w,i,g,r,o,a,j,x,k,s,t,h,j',b',v',e',p,q,m,d,l,l',z}
      X Y D A B C T a₀ Δ →
    fourierTransferFactor ψ A.β T.model.β * Δ a₀ = 1 ∧
      TablePlace.SelectedTest.{u,v,w,i,g,r,o,a,j,x,k,s,t,h,j',b',v',e',max p q,m,d,max l l' p q,b'}
        Y X.target

end Langlands.Endoscopy.Tempered
