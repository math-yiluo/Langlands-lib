import Langlands.Endoscopy.Generic.Induction
import Langlands.Endoscopy.Generic.SplitTrace
import Langlands.Endoscopy.Generic.Product
import Langlands.Endoscopy.Generic.Descent

/-! # Classical packets and the two factors of connected endoscopy -/

noncomputable section
open scoped Classical TensorProduct
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Whittaker Tempered Packet ECR ECR.Parabolic

universe u v w i g r o j b h z e a m p k l

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}

/-- A connected classical packet and the full spectral realizations at
each Whittaker datum. The connected representation family is fixed. -/
structure ClassicalPacket (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (S : Spectrum.{u,v,w,g,r} C) (P : ECR.Parameter.{u,v,w,i} C) where
  G : Type h
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [hausdorff : T2Space G]
  [lc : LocallyCompactSpace G]
  [td : TotallyDisconnectedSpace G]
  [second : SecondCountableTopology G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  μ : Measure G
  [haar : μ.IsHaarMeasure]
  φ : FiniteParameter F
  T : Type b
  [groupT : Group T]
  [finiteT : Fintype T]
  comp : φ.Components T
  w₀ : WhittakerDatum F G
  Q : SmoothPacket.{0,h,j,b,z,e} w₀ comp
  d : WhittakerDatum F G → PacketPairing.{0,j,b,e} comp Q.I
  base : d w₀ = Q.pairing
  full : WhittakerDatum F G → Spectrum.PacketAt.{u,v,w,i,g,r,o} S P
  labels : ∀ w', ConnectedLabels.{u,v,w,i,g,r,o,j,b} (full w') Q.I
  equiv : ∀ w', Multiplicative (labels w').B ≃* T
  trace : ∀ w' i x, (d w').value i (equiv w' (Multiplicative.ofAdd x)) =
    (labels w').η i x
  onto : ∀ w', Function.Surjective (labels w').η

namespace ClassicalPacket
attribute [instance] group top topGroup hausdorff lc td second meas borel haar groupT finiteT

variable (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    {P₁ P₂ : ECR.Parameter.{u,v,w,i} C}
    (Y : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P₁)
    (Z : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P₂)

/-- D.1.1 with all normalizations. -/
def GenericAt (w' : WhittakerDatum F X.G) : Prop :=
  SmoothConjecture w' (X.Q.relabel w' (X.d w'))

/-- Trace of an individual member. -/
def θ (f : SchwartzBruhat X.G) (i : X.Q.I) : ℂ :=
  Character.distribution X.μ (X.Q.π i) (X.Q.adm i) f

/-- Admissibility and irreducibility of the actual external tensor products. -/
structure ProductData where
  adm : ∀ i j, IsAdmissible (MixedProductTensor.external (Y.Q.π i) (Z.Q.π j))
  irr : ∀ i j, (MixedProductTensor.external (Y.Q.π i) (Z.Q.π j)).IsIrreducible

def ProductData.characters (A : ProductData Y Z) :
    CharacterFamily.{h,j,z} (Y.G × Z.G) (Y.Q.I × Z.Q.I) where
  V a := Y.Q.V a.1 ⊗[ℂ] Z.Q.V a.2
  rep a := MixedProductTensor.external (Y.Q.π a.1) (Z.Q.π a.2)
  adm a := A.adm a.1 a.2
  irr a := A.irr a.1 a.2

/-- An endoscopic split realized by two connected packets. -/
structure Factors (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (S : Spectrum.{u,v,w,g,r} C) (s : A P.I) where
  split : P.Split s
  pos : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S split.pos.param
  neg : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S split.neg.param
  transfer : Transfer.{u,v,w,g,r,a} S
  xi : transfer.Embedding P.group split.pos.param.group split.neg.param.group
  induced : transfer.induced _ _ _ split.pos.eta split.neg.eta xi
  tensor : ProductData pos neg

variable {s : A P.I} (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s)

/-- Use the lower stable characters at their chosen base normalizations. -/
def Factors.datum : Endoscopic.{u,v,w,i,g,r,a,o,o} S P s where
  split := D.split
  posPacket := D.pos.full D.pos.w₀
  negPacket := D.neg.full D.neg.w₀
  transfer := D.transfer
  xi := D.xi
  induced := D.induced

/-- Pure tensor expansion on the product with the two component tests.
The last condition is the individual external tensor character formula. -/
def Factors.ExpandsTest (f' : SchwartzBruhat (D.pos.G × D.neg.G)) {n : ℕ}
    (t : Fin n → D.datum.Tests) : Prop :=
  ∃ (u : Fin n → SchwartzBruhat D.pos.G) (v : Fin n → SchwartzBruhat D.neg.G),
    (∀ y, f' y = ∑ b, u b y.1 * v b y.2) ∧
    (∀ b, (D.pos.labels D.pos.w₀).Reads (t b).1 (D.pos.θ (u b))) ∧
    (∀ b, (D.neg.labels D.neg.w₀).Reads (t b).2 (D.neg.θ (v b))) ∧
    ∀ y : D.pos.Q.I × D.neg.Q.I,
      Character.distribution (D.pos.μ.prod D.neg.μ)
        (MixedProductTensor.external (D.pos.Q.π y.1) (D.neg.Q.π y.2))
        (D.tensor.adm y.1 y.2) f' =
      ∑ b, D.pos.θ (u b) y.1 * D.neg.θ (v b) y.2

/-- A regular comparison using matching in the spectrum. -/
structure Comparison (w' : WhittakerDatum F X.G) (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a}
    F S (P := P) s) where
  R : Type p
  [finite : Fintype R]
  plus : R → WhittakerDatum F D.pos.G
  minus : R → WhittakerDatum F D.neg.G
  M : SchwartzBruhat X.G → SchwartzBruhat (D.pos.G × D.neg.G) → Prop
  test : RegularTest.{h,h,j,j,z,z,m,p,k,l} X.μ (D.pos.μ.prod D.neg.μ)
    X.Q.characters (D.tensor.characters D.pos D.neg) M w'.U w'.χ
    (fun r => (plus r).U.prod (minus r).U)
    (fun r => prodCharacter (plus r).χ (minus r).χ)
  fieldEquiv : test.F ≃+* F
  continuous : Continuous fieldEquiv
  continuous_symm : Continuous fieldEquiv.symm
  realize : ∀ f f', M f f' → ∃ F₀ : S.ConnectedTest P.group,
    (X.labels w').Reads F₀ (X.θ f) ∧ ∃ (n : ℕ) (t : Fin n → D.datum.Tests),
      MatchesSum D.datum F₀.val t ∧ D.ExpandsTest f' t

attribute [instance] Comparison.finite
end ClassicalPacket
end Langlands.Endoscopy.Generic
