import Langlands.Endoscopy.ECR.SupportedPackets

/-! # Tempered parabolic induction on supported tests -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Parabolic
open Packet Packet.BlockProjection
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i g r o a t l
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
  {P Q : Parameter.{u,v,w,i} C}

/-- The residual parameter has good parity. `B` is the GL summand, with one
copy of the repeated good block in the second alternative. -/
structure Cut (P Q : Parameter.{u,v,w,i} C) (e : P.I ↪ Q.I) (B : Multiset C.Block) : Prop where
  residual : P.bad = 0
  same : ∀ j, P.block j = Q.block (e j)
  shape : (Finset.univ.map e = Finset.univ ∧ B = Q.bad) ∨
    ∃ j k, j ≠ k ∧ Q.block j = Q.block k ∧ C.dualConj (Q.block j) = Q.block j ∧
      Finset.univ.map e = (Finset.univ.erase j).erase k ∧ B = Q.bad + {Q.block j}
  temperedP : ∀ j, C.arthurDim (P.block j) = 1
  temperedQ : ∀ j, C.arthurDim (Q.block j) = 1
  temperedBad : ∀ b ∈ Q.bad, C.arthurDim b = 1 ∧ C.arthurDim (C.dualConj b) = 1

/-- The precise ordered split before applying the two character twists. -/
def Sides (P Q : Parameter.{u,v,w,i} C) (e : P.I ↪ Q.I) (B : Multiset C.Block) (x : A P.I) : Prop :=
  let y := pad e x + Q.sArthur
  let z := x + P.sArthur
  Q.minus y = P.minus z ∧ Q.plus y = B + P.plus z + B.map C.dualConj

/-- The number of components of the inducing quotient. A trivial orthogonal
factor has a connected kind. -/
def sheets (G H : Kind) : ℕ := if G = .evenO ∧ H ≠ .evenO then 2 else 1

/-- The GL distribution for `B`, with determinant in the character domain. -/
structure GeneralLinearData (C : Catalog.{u,v,w}) (B : Multiset C.Block) where
  K : Type l
  [field : Field K]
  units : Kˣ ≃* C.U
  test : (Matrix.GeneralLinearGroup (Fin (C.dimension B)) K → ℂ) → Prop
  theta : {f // test f} → ℂ
  twist : ∀ (η : C.U →* ℂˣ), C.character η → ∀ f, test f →
    test (fun x => (η (units x.det) : ℂ) * f x)

attribute [instance] GeneralLinearData.field
variable {B : Multiset C.Block} (T : GeneralLinearData C B)

abbrev GeneralLinearData.Test := {f // T.test f}

/-- Evaluation for the parameter twisted by the positive character. -/
def GeneralLinearData.twisted (η : C.U →* ℂˣ) (hη : C.character η) (f : T.Test) : ℂ :=
  T.theta ⟨_, T.twist η hη _ f.property⟩

/-- A finite expansion of the sum of the constant terms over the components. -/
structure Expansion (Y : Type*) where
  n : ℕ
  gl : Fin n → T.Test
  rest : Fin n → Y

/-- Contract with a GL character and average the sum over components. -/
def Expansion.average {Y Z : Type*} (U : Expansion T Y) (d : ℕ)
    (χ : T.Test → ℂ) (val : Y → Z → ℂ) (z : Z) : ℂ :=
  (d : ℂ)⁻¹ * ∑ j, χ (U.gl j) * val (U.rest j) z

/-- Linearity on the actual tests whenever the indicated sum is a test. -/
def TestLinearity (S : Spectrum C) (G : C.G) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℂ) (h : Fin n → S.Test G) (f : S.Test G),
    (∀ x, f.val x = ∑ j, c j * (h j).val x) →
    ∀ π, S.theta G π f = ∑ j, c j * S.theta G π (h j)

/-- A normalized constant term on full tests, including the induction character
formula on individual labels. The restriction on components is pointwise. -/
structure Induction (S : Spectrum C) (P Q : Parameter C)
    (I : S.Irr P.group → S.Irr Q.group →₀ ℂ) where
  index : C.kind P.group = .evenO → C.kind Q.group = .evenO
  linear : TestLinearity S P.group
  ct : S.Test Q.group → Expansion T (S.Test P.group)
  trace : ∀ π f, S.realize Q.group (I π) f =
    ∑ j, T.theta ((ct f).gl j) * S.theta P.group π ((ct f).rest j)
  component : ∀ f j x, (∀ y, (S.inIdentity Q.group y ↔ S.inIdentity P.group x) → f.val y = 0) →
    ((ct f).rest j).val x = 0

variable {T : GeneralLinearData.{u,v,w,l} C B} {I : S.Irr P.group → S.Irr Q.group →₀ ℂ}

def Induction.contract (J : Induction T S P Q I) (f : S.Test Q.group) : S.Point P.group → ℂ :=
  (J.ct f).average T (sheets (C.kind Q.group) (C.kind P.group)) T.theta Subtype.val

variable {z : A P.I} {y : A Q.I}

def MatchesSum (D : Endoscopic S P z) (f : S.Test P.group) {n : ℕ} (h : Fin n → D.Tests) : Prop :=
  D.transfer.matching _ _ _ D.xi f (∑ j, S.tensor (h j).1 (h j).2)

/-- Use the ordinary ECR2 for a single tensor. In other sizes require its
extension to the matching of the sum, including the empty sum. -/
def TensorRelation (L : S.PacketAt P) (D : Endoscopic S P z) (n : ℕ) : Prop :=
  if n = 1 then ECR2Statement L D else
    ∀ f, S.Support P z f → ∀ h : Fin n → D.Tests, MatchesSum D f h →
      ∑ j, D.value (h j) = S.distribution P L z f

/-- Principal transfer with ECR1 at the specified packet. -/
structure Stable (L : S.PacketAt P) where
  datum : Principal.{u,v,w,i,g,r,t,a} S P
  ecr : ECR1Statement L datum

abbrev Stable.Test {L : S.PacketAt P} (A : Stable L) := {f // A.datum.test f}

def Stable.Matches {L : S.PacketAt P} (A : Stable L) (z : A.Test)
    (h : S.ConnectedTest P.group) : Prop := A.datum.matching A.datum.principal z h

/-- Ordered factor data. The positive constant term is a sum over components
before division. The negative factor has the same parameter on both sides. -/
structure Factors (T : GeneralLinearData.{u,v,w,l} C B)
    (D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P z) (H : Endoscopic.{u,v,w,i,g,r,a,o,o} S Q y) where
  posEta : H.split.pos.eta = D.split.pos.eta
  negEta : H.split.neg.eta = D.split.neg.eta
  posIndex : C.kind D.split.pos.param.group = .evenO → C.kind H.split.pos.param.group = .evenO
  negKind : C.kind H.split.neg.param.group = C.kind D.split.neg.param.group
  pos : Stable.{u,v,w,i,g,r,t,a,o} H.posPacket
  pos₀ : Stable.{u,v,w,i,g,r,t,a,o} D.posPacket
  neg : Stable.{u,v,w,i,g,r,t,a,o} H.negPacket
  neg₀ : Stable.{u,v,w,i,g,r,t,a,o} D.negPacket
  ct : S.ConnectedTest H.split.pos.param.group → Expansion T (S.ConnectedTest D.split.pos.param.group)
  linear : TestLinearity S D.split.pos.param.group

variable {D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P z} {H : Endoscopic.{u,v,w,i,g,r,a,o,o} S Q y}

/-- Matching principal tests for the Whittaker extensions. The GL character
formula uses the same expansion as the positive contraction. -/
def Factors.Linked (F : Factors T D H) (h : H.Tests) (k : D.Tests) : Prop :=
  let d := sheets (C.kind H.split.pos.param.group) (C.kind D.split.pos.param.group)
  let U := F.ct h.1
  let χ := T.twisted H.split.pos.eta H.split.pos.isCharacter
  k.1.val.val = U.average T d χ (fun f => f.val.val) ∧
  (∃ (b : F.pos.Test) (c : Fin U.n → F.pos₀.Test), F.pos.Matches b h.1 ∧
    (∀ j, F.pos₀.Matches (c j) (U.rest j)) ∧
    (d : ℂ) * F.pos.datum.extendedTheta b = ∑ j, χ (U.gl j) * F.pos₀.datum.extendedTheta (c j)) ∧
  (∃ (b : F.neg.Test) (c : F.neg₀.Test), F.neg.Matches b h.2 ∧ F.neg₀.Matches c k.2 ∧
    F.neg.datum.extendedTheta b = F.neg₀.datum.extendedTheta c)

/-- After contracting the constant terms by the GL traces, the resulting
tests must still match, now for the residual embedding. -/
structure Diagram (J : Induction T S P Q I) (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q)
    (z : A P.I) (y : A Q.I) where
  small : Endoscopic.{u,v,w,i,g,r,a,o,o} S P z
  large : Endoscopic.{u,v,w,i,g,r,a,o,o} S Q y
  factors : Factors.{u,v,w,i,g,r,o,a,t,l} T small large
  transfer : ∀ f, S.Support Q y f → ∃ (n : ℕ) (h : Fin n → large.Tests)
    (k : Fin n → small.Tests) (f₀ : S.Test P.group),
    MatchesSum large f h ∧ f₀.val = J.contract f ∧ MatchesSum small f₀ k ∧
    (∀ j, factors.Linked (h j) (k j)) ∧ TensorRelation M large n ∧ TensorRelation L small n

/-- Existence of compatible diagrams for all occurrence vectors. -/
def Diagrams (J : Induction T S P Q I) (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q) (e : P.I ↪ Q.I) : Prop :=
  ∀ x, Sides P Q e B x → Nonempty (Diagram.{u,v,w,i,g,r,o,a,t,l} J L M
    (x + P.sArthur) (pad e x + Q.sArthur))

/-- Both twisted parameter comparisons and all three component ratios. -/
def FactorIdentities {L : S.PacketAt P} {M : S.PacketAt Q} {J : Induction T S P Q I}
    (d : Diagram J L M z y) : Prop :=
  let U := d.large.split
  let V := d.small.split
  let twist := C.twist U.pos.eta
  let ratio := fun G H : C.G => sheets (C.kind G) (C.kind H) * (C.kind H).index = (C.kind G).index
  U.neg.param.blocks = V.neg.param.blocks ∧
  U.pos.param.blocks = B.map twist + V.pos.param.blocks + (B.map C.dualConj).map twist ∧
  ratio Q.group P.group ∧ ratio U.pos.param.group V.pos.param.group ∧
  (C.kind U.neg.param.group).index = (C.kind V.neg.param.group).index

/-- Distributional form for any of the group kinds in the catalog. -/
def SupportedStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P Q : Parameter.{u,v,w,i} C}
    {B : Multiset C.Block} {e : P.I ↪ Q.I} {T : GeneralLinearData.{u,v,w,l} C B}
    {I : S.Irr P.group → S.Irr Q.group →₀ ℂ} (J : Induction T S P Q I)
    (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q),
    Cut P Q e B → Diagrams.{u,v,w,i,g,r,o,a,t,l} J L M e →
      (∀ x, Sides P Q e B x) ∧
      (∀ x (d : Diagram.{u,v,w,i,g,r,o,a,t,l} J L M (x + P.sArthur) (pad e x + Q.sArthur)),
        FactorIdentities d) ∧ S.SupportedIdentity L M (pad e) I

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
  {s : QuadraticWeilLift F E} {R : WeilCatalog C s}

/-- Exchange back to the tempered side in the same catalog. -/
structure Exchange (R : WeilCatalog C s) where
  swap : Equiv.Perm C.Block
  realize : ∀ b, (⟨_, R.realize (swap b)⟩ : SizedArthur F E) = ⟨_, swapClass (R.realize b)⟩

/-- Data to read a swapped parameter on the original, tempered side. -/
structure Original (σ : Exchange R) (P : Parameter C) where
  good : ∀ j, C.goodType P.group (σ.swap (P.block j))
  fixed : ∀ j, C.dualConj (σ.swap (P.block j)) = σ.swap (P.block j)
  other : ∀ b ∈ P.bad.map σ.swap, ¬ C.goodType P.group b ∧ ¬ C.goodType P.group (C.dualConj b)
  dual : ∀ b ∈ P.bad, C.dualConj (σ.swap b) = σ.swap (C.dualConj b)
  admissible : C.belongs P.group (C.expand (P.bad.map σ.swap) (σ.swap ∘ P.block))
  goodLength : ∀ j, C.arthurDim (σ.swap (P.block j)) = 1
  badLength : ∀ b ∈ P.bad.map σ.swap, C.arthurDim b = 1 ∧ C.arthurDim (C.dualConj b) = 1

variable {σ : Exchange R}

def Original.param (U : Original σ P) : Parameter C where
  group := P.group
  I := P.I
  block := σ.swap ∘ P.block
  bad := P.bad.map σ.swap
  good := U.good
  other := U.other
  admissible := U.admissible

/-- Transport is on every occurrence, with the same label and the same
character on the common occurrence coordinates. -/
structure Transport (U : Original σ P) (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) where
  packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S U.param
  occ : L.Occ ≃ packet.Occ
  label : ∀ j, packet.label (occ j) = L.label j
  pairing : ∀ j x, packet.pairing (occ j) (U.param.family.centralRelations.mkQ x) =
    L.pairing j (P.family.centralRelations.mkQ x)

/-- The test comparison and the resulting inducing occurrence, using the
existing constructor from a supported identity. -/
def LeviStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E} {R : WeilCatalog C s}
    {S : Spectrum.{u,v,w,g,r} C} {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S}
    {keep : Finset X.param.I} (A : X.LeviDeletion keep)
    (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S A.param)
    (σ : Exchange R) (U : Original σ A.param) (V : Original σ X.param)
    (N : Transport U L) (M : Transport V X.old),
    (∃ B : Multiset C.Block, Cut U.param V.param A.f B) ∧
    ∀ {B : Multiset C.Block}, Cut U.param V.param A.f B →
    ∀ (T : GeneralLinearData.{u,v,w,l} C B) (I : S.Irr A.param.group → S.Irr X.param.group →₀ ℂ)
      (J : Induction T S U.param V.param I),
      Diagrams.{u,v,w,i,g,r,o,a,t,l} J N.packet M.packet A.f →
      ∃ hc : S.SupportedIdentity L X.old (pad A.f) I,
        ∀ (sign : S.Irr A.param.group → ℂ) (hs : Function.Injective L.pairing)
          (hm : X.old.MultiplicityFree) (hi : LinearIndependent ℂ (S.theta X.param.group))
          (ht : C.kind X.param.group = .evenO → S.TwistComparison L X.old I),
          let K := SignOccurrence.LeviPacket.ofSupported A L sign I hs hm hi ht hc
          ∃! j, K.Occurs j ∧ X.old.pairing X.index
            (X.param.family.centralRelations.mkQ X.param.sArthur) =
              L.pairing j (A.param.family.centralRelations.mkQ A.param.sArthur)

/-- The general comparison and its application to the sign induction. -/
def ParabolicDescentStatement : Prop :=
  SupportedStatement.{u,v,w,i,g,r,o,a,t,l} ∧ LeviStatement.{u,v,w,i,g,r,o,a,t,l}

end Langlands.Endoscopy.ECR.Parabolic
