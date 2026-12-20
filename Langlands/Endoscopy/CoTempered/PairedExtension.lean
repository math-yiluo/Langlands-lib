import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.CoTempered.MaximalReduction
import Langlands.Endoscopy.ECR.ParabolicDescent
import Langlands.Endoscopy.Parameter.ArthurTwist
import Langlands.Endoscopy.TwistedGL.StandardDescent
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # The two paired Levi extensions of AGIKMS Lemma 6.3.1 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairedExtension
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet HarmonicAnalysis
open MeasureTheory Whittaker
open scoped TensorProduct Classical

universe u v w i g r o a

/-- Inflation in exactly the section model of `ParabolicModel.ind`. -/
def ind {G M : Type g} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
    {V : Type r} [AddCommGroup V] [Module ℂ V] (P : ParabolicModel G M)
    (π : Representation ℂ M V) (h : IsSmooth π) : Inducing.{g,r} G :=
  ⟨P.P, P.half, SmoothRep.of _ (isSmooth_comp P.project P.contProject h)⟩

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {G X : LocalGroup.{g}}
  {gl : LocalGroup.Irr.{g,r} X}

/-- One fixed GL factor and the full residual classes on the common table. -/
abbrev levi (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) {X : LocalGroup.{g}}
    (gl : LocalGroup.Irr.{g,r} X) (c : (B.packet x).Support) :=
  Induction.BinaryTensor.external (X.model gl).representation ((B.group x).model c.val).representation

/-- Actual maps for a lift on one maximal Levi. The Haar measure in these
coordinates is the product of the two specified measures. -/
structure Model (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (G X : LocalGroup.{g})
    (gl : LocalGroup.Irr.{g,r} X) where
  [countGL : SecondCountableTopology X.X]
  [countRes : SecondCountableTopology (B.group x).X]
  P : ParabolicModel G.X (X.X × (B.group x).X)
  w : P.Lift
  adm : ∀ c, IsAdmissible (levi B x gl c)
  simple : ∀ c, (levi B x gl c).IsIrreducible
  op : ∀ c, ParabolicModel.Operator (levi B x gl c) w

namespace Model
variable (M : Model B x G X gl)

abbrev inducing (c : (B.packet x).Support) := ind M.P (levi B x gl c) (M.adm c).1

abbrev paired (c : (B.packet x).Support) :
    (M.inducing c).act.IntertwiningMap (M.inducing c).act := (M.op c).selfMap

/-- The extension on an arbitrary section of the Weyl-translated induction. -/
def atMaximal (c : (B.packet x).Support) :
    (M.P.ind ((levi B x gl c).comp M.w.act.symm.toMonoidHom)).IntertwiningMap
      (M.inducing c).act :=
  let e : Representation.IntertwiningMap
      (((levi B x gl c).comp M.w.act.symm.toMonoidHom).comp M.P.project)
      ((levi B x gl c).comp M.P.project) :=
    { toLinearMap := (M.op c).extension.toLinearEquiv.toLinearMap
      isIntertwining' p := (M.op c).extension.toIntertwiningMap.isIntertwining' (M.P.project p) }
  Langlands.Induction.smoothInducedMap M.P.P (twistIntertwining M.P.half.toMonoidHom e)

/-- The extension appears exactly once, including its pairing. -/
def ActsBy (c : (B.packet x).Support)
    (T : Module.End ℂ ((X.model gl) ⊗[ℂ] (B.group x).model c.val)) : Prop :=
  (M.op c).extension.toLinearMap = T ∧
  (∀ f g, (M.atMaximal c f).1.1 g = T (f.1.1 g)) ∧
  ∀ f g, (M.paired c f).1.1 g = T (((M.op c).normalized f).1.1 g)

/-- Conjugation by the lift, before inverse pullback on the inducing representation. -/
def Lifts (θ : MulAut X.X) (ε : (B.group x).X) : Prop :=
  ∀ l, M.w.act l = (θ l.1, ε * l.2 * ε⁻¹)

/-- The §1.10 left Levi trace in row coordinates, on an actual binary product test. -/
def trace (f : SchwartzBruhat X.X) (h : SchwartzBruhat (B.group x).X) : ℂ :=
  letI := M.countGL
  letI := M.countRes
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
    ∑ j : (B.packet x).Occ, B.sign x j (B.P x).sArthur *
      let c := (B.packet x).toSupport j
      BaseChange.twistedDistribution (X.haar.prod (B.group x).haar) (levi B x gl c) (M.adm c)
        (M.op c).extension.toLinearMap (SchwartzBruhat.tensor f h)

/-- The determinant partner has the same paired operator after identifying its
connected restriction. The intertwiner on the residual space changes the action
of the outer component by minus one. -/
def Compatible (s : A (B.P x).I) (ε : (B.group x).X) : Prop :=
  B.C.kind (B.P x).group = .evenO →
    B.S.ComponentTests (B.P x).group ∧
    B.S.component (B.P x).group ε = (B.P x).family.det s ∧
    ∃ (t : B.S.DetTwist (B.P x).group) (a : t.PacketAction (B.packet x)),
      ∀ j, let c := (B.packet x).toSupport j
           let d := (B.packet x).toSupport (a.perm j)
           ∃ e : (B.group x).model c.val ≃ₗ[ℂ] (B.group x).model d.val,
             (∀ y v, e (((B.group x).model c.val).representation y v) =
               parityCharacter (B.S.component (B.P x).group y) •
                 ((B.group x).model d.val).representation y (e v)) ∧
             ∀ v, TensorProduct.map (LinearMap.id (R := ℂ) (M := X.model gl)) e.toLinearMap
               ((M.op c).extension v) =
                 (M.op d).extension (TensorProduct.map LinearMap.id e.toLinearMap v)

/-- A residual match may require a sum of tensors. The single tensor identity
is supplied by ordinary ECR2. The other admitted sizes require its extension. -/
def ResidualIdentity (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : A (B.P x).I)
    (ε : (B.group x).X) (allowed : ℕ → Prop) : Prop :=
  M.Lifts 1 ε ∧ M.w.rep = (M.P.lift (1, ε) : G.X) ∧
  (ε = 1 ∨ (B.C.kind (B.P x).group = .evenO ∧ ε ∉ (B.group x).identity ∧ ε ^ 2 = 1)) ∧
  M.Compatible s ε ∧
  (∀ n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet x) (D.E x s) n) ∧
  (∀ h, B.S.Support (B.P x) s h → ∃ n, (n = 1 ∨ allowed n) ∧
    ∃ k : Fin n → (D.E x s).Tests, ECR.Parabolic.MatchesSum (D.E x s) h k) ∧
  ∀ (f : SchwartzBruhat X.X) h, B.S.Support (B.P x) s h →
    ∀ n, (n = 1 ∨ allowed n) → ∀ k : Fin n → (D.E x s).Tests,
      ECR.Parabolic.MatchesSum (D.E x s) h k →
      M.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h) =
        X.theta gl f * ∑ l, (D.E x s).value (k l)

end Model

/-- The total Arthur weight of a full isomorphism class. -/
def weight (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (c : (B.packet x).Support) : ℂ :=
  ∑ j, if (B.packet x).toSupport j = c then B.sign x j (B.P x).sArthur else 0

variable {K' : Option (Quadratic W)} {C : PacketTable.{u,v,w,i,g,r,o} K'} {y : Key K'}

/-- The §1.4 normalization on a standard module with its specified projection. -/
structure Standard (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K') where
  V : Type r
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  I : Representation ℂ (D.gl y).glGroup.X V
  N : Subgroup (D.gl y).glGroup.X
  χ : N →* ℂˣ
  Ω : functionals N χ I
  T : WhittakerTwist (D.gl y).twist I Ω
  square : Function.Involutive T.op
  q : I.IntertwiningMap ((D.gl y).glGroup.model (D.gl y).rep).representation
  projection : TwistedGL.IsStandardProjection q
  chart : ∀ v, (D.gl y).extension (q v) = q (T.op v)

attribute [instance] Standard.add Standard.mod

/-- The product specialization of the defining identity for the reflection. -/
def ReflectionIdentity (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K')
    (M : Model B x G (D.gl y).glGroup (D.gl y).rep) : Prop :=
  M.Lifts (D.gl y).twist 1 ∧ M.Compatible 0 1 ∧
  Continuous (D.gl y).twist ∧ Function.Involutive (D.gl y).twist ∧
  (∀ f, ∃ k, (D.L y).matching (D.L y).principal f k) ∧
  ∀ f k, (D.L y).matching (D.L y).principal f k → ∀ h : B.S.ConnectedTest (B.P x).group,
    M.trace f h.val = C.S.connectedValue (C.P y) (C.packet y) k *
      B.S.connectedValue (B.P x) (B.packet x) h

/-- Conjugation over the field of the GL block, trivial in the split case. -/
def conjugation (Y : Index (Quadratic W)) :
    ConjugationData (ASource nonarchimedean Y.Weil) :=
  match Y with
  | .unitary q _ => quadraticAction q
  | .sp _ | .oddSO _ | .evenO _ _ _ => .untwisted _

/-- Compare the block in the common catalog with the principal image of the
endoscopic parameter. The standard coordinates can include a Weil character. -/
def BlockImage (B : PacketTable.{u,v,w,i,g,r,o} K) (b : B.C.Block)
    (Y : Index (Quadratic W)) (h : Y.extension = K) (ψ₁ : Y.Param) : Prop :=
  let ψGL := B.block Y h b
  0 < Y.degree ∧ (matrixObject ψGL.val).IsIrreducible ∧
  IsConjugateSelfDual (conjugation Y) ψGL.val ∧
  ∃ (d : B.C.dim b = Y.degree) (χ : Y.Weil →ₜ* ℂˣ)
    (hc : IsCompact (closure (Set.range χ))) (ρ : ARep nonarchimedean Y.Weil Y.degree),
    aClassOf ρ = ψ₁.val ∧
      (d ▸ aClassOf ψGL : AClass nonarchimedean Y.Weil Y.degree) = aClassOf (twistA χ hc ρ)

/-- Pointwise conclusions for a residual key and a GL chart. -/
def Formulas (D₀ : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (G : LocalGroup.{g})
    (D : C.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K') : Prop :=
  let A₁ := D.gl y
  ∀ k : (B.packet x).Occ,
  let c := (B.packet x).toSupport k
  weight B x c ≠ 0 →
    (∀ (M : Model B x G A₁.glGroup A₁.rep)
      (s : A (B.P x).I) (ε : (B.group x).X) (allowed : ℕ → Prop),
      M.ResidualIdentity D₀ s ε allowed →
      (∀ l, (B.packet x).toSupport l = c → B.sign x l s = B.sign x k s) →
      M.ActsBy c (B.sign x k s • levi B x A₁.rep c (1, ε))) ∧
    (∀ (M : Model B x G A₁.glGroup A₁.rep) (S : Standard D y),
      ReflectionIdentity D y M →
      M.ActsBy c (TensorProduct.map A₁.extension.toLinearMap LinearMap.id) ∧
      TwistedGL.IsArthurDescent (A₁.glGroup.model A₁.rep).representation S.T A₁.extension)

/-- AGIKMS Lemma 6.3.1 in product coordinates, with explicit detection
hypotheses on the marked full class and independent lifts for the two parts. -/
def PairedExtensionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param), L.PacketInput G →
  let B := L.table G.extension
  let t := G.key ψ
  ∀ (p : B.Presentation t) (j : Fin p.t), p.t = 1 →
    ∀ (Y : Index (Quadratic W)) (h : Y.extension = G.extension) (ψ₁ : Y.Param),
    BlockImage B (p.gl j) Y h ψ₁ →
  let x := p.residual
  let D := L.transfer Y.extension
  let y := Y.key ψ₁
  Formulas (L.transfer G.extension) x (B.group t) D y

end Langlands.Endoscopy.CoTempered.PairedExtension
