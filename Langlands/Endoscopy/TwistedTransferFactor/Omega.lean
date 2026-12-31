import Langlands.Endoscopy.TwistedTransferFactor.Absolute
import Langlands.Endoscopy.TwistedTransferFactor.ReductivePairing
import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrix

/-! # The twisting character in the two conventions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open TransferFactor CentreLattice

universe u
attribute [local instance] pointsTopology

/-- The two normalizations of the character of rational points. -/
def Convention.normalize {A : Type*} [Group A] (n : Convention) (χ : A →* ℂˣ) : A →* ℂˣ :=
  match n with
  | .prime => χ
  | .renormalized => χ⁻¹

namespace CentralPairing

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (σ : W →* (K ≃ₐ[F] K)) (P : TorusPairingFamily F K W)

/-- The character attached to a dual central cocycle with the indicated normalization. -/
def Corresponds (n : Convention) (hG : IsConnectedReductive G) (b : Cochain K W hG)
    (χ : rationalPoints G →* ℂˣ) : Prop := Pairs σ P hG b (n.normalize χ)

/-- A topological realization of the dual centre of `G` in the matrix model, intertwining
Galois action with conjugation by lifts in the L-group. -/
structure CentreChart (hG : IsConnectedReductive G) (L : TwistedMatrixLGroup W) where
  j : Points (fundamentalGroup F G K hG) →* ComplexGL L.n
  embedding : IsClosedEmbedding j
  image : j.range = center L.toMatrixLGroup
  action : ∀ x ∈ L.group, ∀ t, j (dualAct σ (fundamentalGroupGalois F G K hG) x.2 t) =
    x.1 * j t * x.1⁻¹

variable {σ} {L : TwistedMatrixLGroup W} {hG : IsConnectedReductive G}

/-- Realize the parameter by its matrix coordinates. -/
def Represents (e : CentreChart σ hG L) (a : W → ComplexGL L.n) (b : Cochain K W hG) : Prop :=
  ∀ w, e.j (b w) = a w

/-- KS twisting character of a matrix parameter. -/
def Omega (n : Convention) (e : CentreChart σ hG L) (a : W → ComplexGL L.n)
    (χ : rationalPoints G →* ℂˣ) : Prop :=
  ∃ b, Represents e a b ∧ Corresponds σ P n hG b χ

end CentralPairing

open CentralPairing

/-- Recover the twisting parameter from the given datum and identify the characters
of the two representatives in both conventions. -/
def OmegaStatement : Prop :=
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
    [TopologicalSpace W] (σ : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ)
    (P : TorusPairingFamily F K W), Toral.IsTorusCorrespondence F K σ art P →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
      (L : TwistedMatrixLGroup W) (e : CentreChart σ hG L) (a : W → ComplexGL L.n)
      (D : EndoscopicDatum L a),
    IsCocycle L.toMatrixLGroup a ∧
    (∃! b : Cochain K W hG, Represents e a b ∧ Continuous b ∧ Cocycle σ hG b) ∧
    (∀ n, ∃! χ, Omega P n e a χ) ∧
    (∀ n χ, Omega P n e a χ ↔ Omega P n e D.cocycle χ) ∧
    (∀ χ, Omega P .renormalized e a χ ↔ Omega P .prime e a χ⁻¹) ∧
    (a = 1 → ∀ n χ, Omega P n e a χ ↔ χ = 1)

end Langlands.Endoscopy.TwistedTransferFactor
