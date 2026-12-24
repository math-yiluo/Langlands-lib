import Langlands.Endoscopy.CoTempered.MixedComponentScalarInputs
import Langlands.Endoscopy.CoTempered.MixedHatted
import Langlands.Endoscopy.CoTempered.MixedBlockShape
import Langlands.Endoscopy.CoTempered.MixedRows
import Langlands.Endoscopy.CoTempered.MixedAssemblyProof

/-! # The hatted family and its row pairs for the ambient comparison of case (c) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedKeyRows
open scoped Classical
universe u g r i o w t v k a l uc ul n

namespace MixedAmbientFamily

section Rows
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {lift : Option (QuadraticWeilLift F E)} {dA dG : ℕ}
  {A₀ : ARep nonarchimedean (weilSubgroup F E) dA} {G : ARep nonarchimedean (weilSubgroup F E) dG}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ) (hσl : σ = 1 ↔ lift = none)
  (ψW : AdditiveCharacter F E) (hψW : ∀ e, ψW (σ e) = ψW e)
  (cor : Correspondence.FullMap.{u,uc,max u ul} (E.asPadicField (p := p)))
  (full : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) cor)
  (Y : MixedSplit.Family lift A₀ G)

/-- A family whose members have positive degrees has positive total degree. -/
theorem pos_whole (hd : ∀ j, 0 < Y.d j) : 0 < ∑ j, Y.d j :=
  lt_of_lt_of_le (hd (Fin.last Y.m))
    (Finset.single_le_sum (fun j _ => Nat.zero_le (Y.d j)) (Finset.mem_univ _))

/-- The family without its last member still contains the mixed member, so it has
positive total degree. -/
theorem pos_plus (hd : ∀ j, 0 < Y.d j) : 0 < ∑ j : Fin Y.m, Y.d j.castSucc :=
  lt_of_lt_of_le (hd Y.k.castSucc)
    (Finset.single_le_sum (f := fun j : Fin Y.m => Y.d j.castSucc)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y.k))

/-- The members of the family without its last member other than the mixed one are
tempered. -/
theorem temp_plus : ∀ j : Fin Y.m, j ≠ Y.k → TemperedA (Y.X j.castSucc) :=
  fun j hj => Y.temp j.castSucc fun h => hj (Fin.castSucc_injective _ h)

include hc hσl hψW full in
/-- Arthur rows of the family and of its swap (`ArthurRowStatement`). The members have
the common parity `Y.ε`, and swapping keeps it (`MixedOperators.swap_parity`). -/
theorem arthurRows_whole (hR : ArthurRowStatement.{u,uc,ul}) (hd : ∀ j, 0 < Y.d j) :
    Nonempty (MixedOperators.ArthurRow.{u,uc,ul} σ hσ ψW cor Y.X) ∧
    Nonempty (MixedOperators.ArthurRow.{u,uc,ul} σ hσ ψW cor (fun j => swapRep (Y.X j))) :=
  ⟨hR lift Y.base Y.X (fun j => ⟨Y.ε, Y.parity j⟩) (pos_whole Y hd) σ hσ hc hσl ψW hψW cor full,
    hR lift Y.base (fun j => swapRep (Y.X j))
      (fun j => ⟨Y.ε, MixedOperators.swap_parity lift _ (Y.parity j)⟩) (pos_whole Y hd)
      σ hσ hc hσl ψW hψW cor full⟩

include hc hσl hψW full in
/-- Arthur rows of the family without its last member and of its swap. -/
theorem arthurRows_plus (hR : ArthurRowStatement.{u,uc,ul}) (hd : ∀ j, 0 < Y.d j) :
    Nonempty (MixedOperators.ArthurRow.{u,uc,ul} σ hσ ψW cor
      (fun j : Fin Y.m => Y.X j.castSucc)) ∧
    Nonempty (MixedOperators.ArthurRow.{u,uc,ul} σ hσ ψW cor
      (fun j : Fin Y.m => swapRep (Y.X j.castSucc))) :=
  ⟨hR lift Y.base (fun j : Fin Y.m => Y.X j.castSucc) (fun j => ⟨Y.ε, Y.parity j.castSucc⟩)
      (pos_plus Y hd) σ hσ hc hσl ψW hψW cor full,
    hR lift Y.base (fun j : Fin Y.m => swapRep (Y.X j.castSucc))
      (fun j => ⟨Y.ε, MixedOperators.swap_parity lift _ (Y.parity j.castSucc)⟩)
      (pos_plus Y hd) σ hσ hc hσl ψW hψW cor full⟩

variable {W₀ : Type t} [Group W₀] [TopologicalSpace W₀] {K₀ : Option (Quadratic W₀)}
  {B₀ : PacketTable.{t,v,k,i,g,r,o} K₀} (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B₀)

/-- The GL matching of a family at a key `a`: every Arthur row of the family is the GL row
of `a`. -/
def GLMatching {n : ℕ} {d : Fin n → ℕ} (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (a : Key K₀) : Prop :=
  ∀ src : MixedOperators.ArthurRow.{u,uc,ul} σ hσ ψW cor Z,
    Nonempty (MixedOperators.Row σ hσ src.rep src.action (D.gl a))

include hc hσl hψW full in
/-- A row pair of the family from `a` to `b`, with the terminal sign of
`MixedOrdinarySwapStatement` (`RowPair.ofOrdinary`): the Arthur rows exist, and the GL
matchings at `a` and, for the swapped family, at `b` identify them with the GL rows. -/
theorem exists_rowPair_whole (hR : ArthurRowStatement.{u,uc,ul})
    (hO : MixedOrdinarySwapStatement.{u,uc,ul}) (hd : ∀ j, 0 < Y.d j)
    (hshape : MixedOperators.Shape (Y.X Y.k.castSucc)) {a b : Key K₀}
    (degree : ∑ j, Y.d j = b.G.degree) (ha : GLMatching σ hσ ψW cor D Y.X a)
    (hb : GLMatching σ hσ ψW cor D (fun j => swapRep (Y.X j)) b) :
    Nonempty (RowPair σ hσ hc ψW cor Y.X D a b) := by
  obtain ⟨⟨src⟩, ⟨tgt⟩⟩ := arthurRows_whole σ hσ hc hσl ψW hψW cor full Y hR hd
  obtain ⟨srcRow⟩ := ha src
  obtain ⟨tgtRow⟩ := hb tgt
  exact ⟨RowPair.ofOrdinary hO Y.k.castSucc Y.temp hshape hd full src tgt degree srcRow tgtRow⟩

include hc hσl hψW full in
/-- A row pair of the family without its last member from `a` to `b`. -/
theorem exists_rowPair_plus (hR : ArthurRowStatement.{u,uc,ul})
    (hO : MixedOrdinarySwapStatement.{u,uc,ul}) (hd : ∀ j, 0 < Y.d j)
    (hshape : MixedOperators.Shape (Y.X Y.k.castSucc)) {a b : Key K₀}
    (degree : ∑ j : Fin Y.m, Y.d j.castSucc = b.G.degree)
    (ha : GLMatching σ hσ ψW cor D (fun j : Fin Y.m => Y.X j.castSucc) a)
    (hb : GLMatching σ hσ ψW cor D (fun j : Fin Y.m => swapRep (Y.X j.castSucc)) b) :
    Nonempty (RowPair σ hσ hc ψW cor (fun j : Fin Y.m => Y.X j.castSucc) D a b) := by
  obtain ⟨⟨src⟩, ⟨tgt⟩⟩ := arthurRows_plus σ hσ hc hσl ψW hψW cor full Y hR hd
  obtain ⟨srcRow⟩ := ha src
  obtain ⟨tgtRow⟩ := hb tgt
  exact ⟨RowPair.ofOrdinary hO Y.k (temp_plus Y) hshape (fun j => hd j.castSucc) full src tgt
    degree srcRow tgtRow⟩

end Rows

section Hatted
variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {X : StarData.{u,g,r,i,o}} {E : MixedGamma.Expansion c.X C X}

/-- A hatted family of `E.A` exists. This is the last conclusion of `MixedHattedStatement`
for the realization `c.blocks`, a common parity `ε` of the original blocks and of the GL
block, and Weil models `τ` of the labels with `E.A` conjugate to `τ C.ρ ⊠ S_(d-1) ⊠ S₂`. -/
theorem exists_hatted (hH : MixedHattedStatement.{u,g,r,i,o,w,t,v,k}) (hC : C.CaseC) (ε : ℂ)
    (hold : ∀ j, HasParity c.X.D.factors.action (c.blocks.block j).A.val ε)
    (hgl : HasParity c.X.D.factors.action c.X.D.factors.gl.val ε)
    {m : W → ℕ} (τ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m b))
    (hτ : ∀ b (y : SL₂), (τ b).val (1, y) = 1)
    (hτc : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (τ C.ρ)) =
      {c.blocks.basis C.ρ})
    (hA : SimConj (fun t => (E.A.val t).val) (arthurBlock (τ C.ρ) (C.d - 1).toPNat' 2)) :
    ∃ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y := by
  obtain ⟨Y, z, hdiag, hz, hpos, hb⟩ :=
    (hH c.X C hC c.blocks ε hold hgl τ hτ hτc E.A hA).2.2.2 dual hρ hg
  exact ⟨Y, hdiag, hpos, z, hz, hb⟩

/-- A member equal (`HEq`) to a block of shape `φ₀ ⊠ S₂` has that shape. -/
theorem shape_of_heq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E' : Extension F} {n n' : ℕ} (A : ARep nonarchimedean (weilSubgroup F E') n)
    (A' : ARep nonarchimedean (weilSubgroup F E') n') (hn : n = n') (h : HEq A A')
    (s : MixedOperators.Shape A') : Nonempty (MixedOperators.Shape A) := by
  subst hn
  cases h
  exact ⟨s⟩

/-- The mixed member of a family of `E.A` has the shape `φ₀ ⊠ S₂` of AGIKMS
Proposition 4.5.2 (`MixedBlockShapeStatement`). -/
theorem shape (hS : MixedBlockShapeStatement.{u})
    {m : W → ℕ} (τ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m b))
    (hτ : ∀ b (y : SL₂), (τ b).val (1, y) = 1)
    (hτc : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (τ C.ρ)) =
      {c.blocks.basis C.ρ})
    (hA : SimConj (fun t => (E.A.val t).val) (arthurBlock (τ C.ρ) (C.d - 1).toPNat' 2))
    (Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)) :
    Nonempty (MixedOperators.Shape (Y.X Y.k.castSucc)) := by
  obtain ⟨s⟩ := hS (τ C.ρ) (c.blocks.basis C.ρ) (hτ C.ρ) hτc (C.d - 1).toPNat' E.A hA
  exact shape_of_heq _ _ Y.mixedDim Y.mixed s

end Hatted

section Inputs
open PacketTable PrincipalCuts
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open MixedComparisonKeys

variable
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}

set_option maxHeartbeats 1600000 in
/-- The fields of `MixedBranchRows.AmbientInputs` for the pair `(y, x)` that do not involve
the families of the row pairs: the comparison data, the Weil-group data `σ`, `ψW`, `cor`
over `E`, the co-tempered negative factors, the classes of the negative block, the common
parity of the blocks, and the nonvanishing at the target keys at `0` and at
`s₁ = move.symm (p.component p.flipAll)`. -/
structure LocalInputs where
  R₀ : InfinitesimalData.{t,v,k,n} B.C
  Jd : B.Duality
  onto : ∀ H, Function.Surjective (Jd.dual H)
  hG : (B.P x).group = (B.P y).group
  move : A (B.P y).I ≃+ A (B.P x).I
  det : ∀ s, (B.P x).family.det (move s) = (B.P y).family.det s
  sign_sq : ∀ π, Jd.sign (B.P y).group π ^ 2 = 1
  evenO : B.C.kind (B.P x).group = .evenO →
    B.S.ComponentTests (B.P x).group ∧
    ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
      Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
      (∀ π, irrEquiv Jd onto hG.symm (t.twist π) = t'.twist (irrEquiv Jd onto hG.symm π)) ∧
      ∀ π, Jd.sign _ (t.twist π) = Jd.sign _ π
  hp : ∀ s, (J.E x (move s)).split.pos.param.group = (J.E y s).split.pos.param.group
  σ : c.X.D.factors.E.field ≃ₐ[c.X.D.factors.F.Carrier] c.X.D.factors.E.field
  hσ : σ * σ = 1
  continuous : letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology; Continuous σ
  split : σ = 1 ↔ c.X.D.factors.lift = none
  ψW : AdditiveCharacter c.X.D.factors.F c.X.D.factors.E
  invariant : ∀ e, ψW (σ e) = ψW e
  cor : Correspondence.FullMap.{u,uc,max u ul}
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p))
  full : Correspondence.IsFullCorrespondence
    (c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)) cor
  pos_sign_sq : ∀ s π, Jd.sign (J.E y s).split.pos.param.group π ^ 2 = 1
  ecr1 : ∀ s, J.ECR1 (J.choice y s).pos.key
  ecr1' : ∀ s, J.ECR1 (J.choice x (move s)).pos.key
  matching : ∀ s (t : B.S.ConnectedTest (J.choice x (move s)).pos.factor.param.group), ∃ f,
    (J.L (J.choice y s).pos.key).matching (J.L (J.choice y s).pos.key).principal f
      ((J.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest (hp s)) t))
  virtual_pos : ∀ s π (f : B.S.ConnectedTest (B.P (J.choice y s).pos.key).group),
    Jd.virtual (B.P (J.choice y s).pos.key) 0 π f.val =
      Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f.val
  neg : ∀ s, J.Negative R₀ Jd y x s (move s)
  virtual_neg : ∀ s π (f : B.S.ConnectedTest (B.P (J.choice y s).neg.key).group),
    Jd.virtual (B.P (J.choice y s).neg.key) 0 π f.val =
      Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f.val
  decompose : ∀ s (f : B.S.Test (B.P x).group), B.S.Support (B.P x) (move s) f →
    ∃ (m : ℕ) (t : Fin m → B.S.Test (B.P x).group) (h : Fin m → (J.E x (move s)).Tests),
      (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
      ∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (J.E x (move s)).Matches (t j) (h j)
  transport : ∀ s (f : B.S.Test (B.P x).group) (h : (J.E x (move s)).Tests),
    B.S.Support (B.P x) (move s) f → (J.E x (move s)).Matches f h →
      B.S.Support (B.P y) s (hG ▸ f) ∧
      ∃ h' : (J.E y s).Tests, (J.E y s).Matches (hG ▸ f) h' ∧ HEq h'.1 h.1 ∧ HEq h'.2 h.2
  endoscopic : ∀ s, J.EndoscopicAubert y Jd s
  ecr2 : J.ECR2 y
  virtual : ∀ s π f, B.S.Support (B.P y) s f →
    Jd.virtual (B.P y) s π f = Jd.sign _ π * B.S.theta _ (Jd.dual _ π) f
  block : B.C.Block
  minus : (B.P x).minus (p.component p.flipAll) = {block}
  classes : R₀.Class ≃ IrreducibleBasis.{u,0} (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
  classes_dual : ∀ cl, (match c.X.D.factors.lift with
    | none => dualBasisEquiv (classes cl)
    | some q => q.conjugateDual (classes cl)) = classes (R₀.dual cl)
  classes_block : (R₀.classes block).map classes = infinitesimalClasses (aClassOf c.X.D.factors.gl)
  parity : ℂ
  oldParity : ∀ i, HasParity c.X.D.factors.action (c.blocks.block i).A.val parity
  glParity : HasParity c.X.D.factors.action c.X.D.factors.gl.val parity
  nonvanishing : MixedFactorSign.Nonvanishing J (J.choice x (move 0)).pos.key
  nonvanishing' : MixedFactorSign.Nonvanishing J
    (J.choice x (move (move.symm (p.component p.flipAll)))).pos.key

namespace LocalInputs

variable (L : LocalInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (c := c) (y := y) (p := p))

/-- The row data of the local inputs at a label `s` of `y`: a family of A-parameters of the
Weil group of `E`, a row pair of the family from the positive key of `y` at `s` to that of
`x` at `move s`, the change of the positive key with the sign `β` of the row pair,
`β ^ 2 = 1`, and the principal Aubert identity at the positive key of `y`. -/
structure RowsAt (s : A (B.P y).I) where
  size : ℕ
  dims : Fin size → ℕ
  family : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (dims j)
  rows : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor family J
    (J.choice y s).pos.key (J.choice x (L.move s)).pos.key
  keys : KeyChange.{g,r,i,o,t,v,k,a,u,ul} J (fieldData c.X.D.factors.F c.X.D.factors.E)
    (J.choice y s).pos.key (J.choice x (L.move s)).pos.key rows.β
  beta_sq : rows.β ^ 2 = 1
  principal : J.PrincipalAubert (J.choice y s).pos.key L.Jd
    (J.L (J.choice y s).pos.key).extendedTheta keys.twisted

/-- The label `s₁ = move.symm (p.component p.flipAll)` of `y`. -/
abbrev s₁ : A (B.P y).I := L.move.symm (p.component p.flipAll)

set_option maxHeartbeats 1600000 in
/-- The inputs `MixedBranchRows.AmbientInputs` at an expansion `E` from the local inputs,
row data at every label, and the total characters of the families at `0` and at `s₁`. -/
def toAmbient (E : MixedGamma.Expansion c.X C X) (rows : ∀ s, L.RowsAt s)
    (whole : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y → SameTrace (rows 0).family Y.X)
    (plus : ∀ Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
      MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
      SameTrace (rows L.s₁).family (fun i : Fin Y.m => Y.X i.castSucc)) :
    MixedBranchRows.AmbientInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (y := y) (p := p)
      (hρ := hρ) (hg := hg) E where
  R₀ := L.R₀
  Jd := L.Jd
  onto := L.onto
  hG := L.hG
  move := L.move
  det := L.det
  sign_sq := L.sign_sq
  evenO := L.evenO
  hp := L.hp
  σ := L.σ
  hσ := L.hσ
  continuous := L.continuous
  split := L.split
  ψW := L.ψW
  invariant := L.invariant
  cor := L.cor
  full := L.full
  size s := (rows s).size
  dims s := (rows s).dims
  family s := (rows s).family
  rows s := (rows s).rows
  keys s := (rows s).keys
  pos_sign_sq := L.pos_sign_sq
  beta_sq s := (rows s).beta_sq
  ecr1 := L.ecr1
  ecr1' := L.ecr1'
  principal s := (rows s).principal
  matching := L.matching
  virtual_pos := L.virtual_pos
  neg := L.neg
  virtual_neg := L.virtual_neg
  decompose := L.decompose
  transport := L.transport
  endoscopic := L.endoscopic
  ecr2 := L.ecr2
  virtual := L.virtual
  block := L.block
  minus := L.minus
  classes := L.classes
  classes_dual := L.classes_dual
  classes_block := L.classes_block
  parity := L.parity
  oldParity := L.oldParity
  glParity := L.glParity
  nonvanishing := L.nonvanishing
  nonvanishing' := L.nonvanishing'
  whole := whole
  plus := plus

theorem toAmbient_move (E : MixedGamma.Expansion c.X C X) (rows : ∀ s, L.RowsAt s) whole plus :
    (L.toAmbient (hρ := hρ) (hg := hg) E rows whole plus).move = L.move :=
  rfl

theorem toAmbient_Jd (E : MixedGamma.Expansion c.X C X) (rows : ∀ s, L.RowsAt s) whole plus :
    (L.toAmbient (hρ := hρ) (hg := hg) E rows whole plus).Jd = L.Jd :=
  rfl

/-- Row data at every label from row data at `0`, at `s₁` and at the other labels. -/
def glue (r₀ : L.RowsAt 0) (r₁ : L.RowsAt L.s₁) (other : ∀ s, s ≠ 0 → s ≠ L.s₁ → L.RowsAt s)
    (s : A (B.P y).I) : L.RowsAt s :=
  if h : s = 0 then by subst h; exact r₀
  else if h' : s = L.s₁ then by subst h'; exact r₁
  else other s h h'

omit [DecidableEq W] in
theorem glue_zero (r₀ : L.RowsAt 0) (r₁ : L.RowsAt L.s₁)
    (other : ∀ s, s ≠ 0 → s ≠ L.s₁ → L.RowsAt s) : L.glue r₀ r₁ other 0 = r₀ := by
  unfold glue
  split_ifs with h
  · rfl
  all_goals exact absurd rfl h

omit [DecidableEq W] in
include L in
/-- The flip of the presentation has a nonzero component: the negative side at the
component is the block `L.block`, while the negative side at `0` is empty. -/
theorem component_ne_zero : p.component p.flipAll ≠ 0 := by
  intro h
  have hm := L.minus
  rw [h] at hm
  have h0 : (B.P x).minus 0 = 0 := by simp [ECR.Parameter.minus]
  rw [h0] at hm
  exact Multiset.singleton_ne_zero _ hm.symm

omit [DecidableEq W] in
/-- The label `s₁` is nonzero, and the glued row data at `s₁` are `r₁`. -/
theorem glue_s₁ (r₀ : L.RowsAt 0) (r₁ : L.RowsAt L.s₁)
    (other : ∀ s, s ≠ 0 → s ≠ L.s₁ → L.RowsAt s) : L.glue r₀ r₁ other L.s₁ = r₁ := by
  have hs : L.s₁ ≠ 0 := fun h => L.component_ne_zero (by simpa [s₁] using congrArg L.move h)
  unfold glue
  split_ifs with h h'
  · exact absurd h hs
  · rfl
  · exact absurd rfl h'

/-- The key data at a label `s` for a row pair `P` of a family: a change of the positive
key with the sign `P.β`, `P.β ^ 2 = 1`, and the principal Aubert identity at the positive key
of `y` for that change. -/
def KeyData (s : A (B.P y).I) {m : ℕ} {d : Fin m → ℕ}
    {Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j)}
    (P : RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key) : Prop :=
  ∃ Kc : KeyChange.{g,r,i,o,t,v,k,a,u,ul} J (fieldData c.X.D.factors.F c.X.D.factors.E)
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key P.β,
    P.β ^ 2 = 1 ∧ J.PrincipalAubert (J.choice y s).pos.key L.Jd
      (J.L (J.choice y s).pos.key).extendedTheta Kc.twisted

omit [DecidableEq W] in
/-- Row data at `s` whose family is a given family `Z`, from a row pair of `Z` and key data
for every row pair of `Z`. Its family is `Z`, so it has the total character of every family
with the total character of `Z`. -/
theorem exists_rowsAt (s : A (B.P y).I) {m : ℕ} {d : Fin m → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d j))
    (hP : Nonempty (RowPair.{u,uc,ul} L.σ L.hσ L.continuous L.ψW L.cor Z J
      (J.choice y s).pos.key (J.choice x (L.move s)).pos.key))
    (hk : ∀ P, L.KeyData s (Z := Z) P) :
    ∃ r : L.RowsAt s, HEq r.family Z ∧ ∀ {m' : ℕ} {d' : Fin m' → ℕ}
      (Z' : ∀ j, ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (d' j)),
      SameTrace Z Z' → SameTrace r.family Z' := by
  obtain ⟨P⟩ := hP
  obtain ⟨Kc, hsq, hpr⟩ := hk P
  exact ⟨⟨m, d, Z, P, Kc, hsq, hpr⟩, HEq.rfl, fun _ h => h⟩

end LocalInputs

end Inputs

section Statement
open PacketTable PrincipalCuts

set_option maxHeartbeats 1600000 in
/-- The ambient comparison inputs of case (c) of AGIKMS §7.6 from a hatted family.
Assume `HattedTraceStatement`, `MixedBlockShapeStatement`, `ArthurRowStatement` and
`MixedOrdinarySwapStatement`. Let `L` be local inputs for the pair `(y, x)`, `E` an
expansion, `τ` Weil models of the labels with `E.A` conjugate to `τ C.ρ ⊠ S_(d-1) ⊠ S₂`, and
`Y₀` a hatted family of `E.A`. Suppose that the total degrees of `Y₀` and of `Y₀` without
its last member are the degrees of the target positive keys at `0` and at
`s₁ = move.symm (p.component p.flipAll)`, that these two families and their swaps have the
GL matchings at the source and target positive keys, that every row pair of the two
families has key data, and that there are row data at every label other than `0` and `s₁`.
Then there are inputs `MixedBranchRows.AmbientInputs` at `E` with the identification
`L.move` and the duality `L.Jd`; their families at `0` and at `s₁` are `Y₀` and `Y₀`
without its last member. -/
def HattedAmbientStatement : Prop :=
  HattedTraceStatement.{u,t,v,k,i,g,r,o,w} → MixedBlockShapeStatement.{u} →
  ArthurRowStatement.{u,uc,ul} → MixedOrdinarySwapStatement.{u,uc,ul} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y : Key K} {p : B.Presentation x} {X : StarData.{u,g,r,i,o}}
    (L : LocalInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (c := c) (y := y) (p := p))
    (E : MixedGamma.Expansion c.X C X) {m : W → ℕ}
    (τ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m b)),
    (∀ b (z : SL₂), (τ b).val (1, z) = 1) →
    matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (τ C.ρ)) =
      {c.blocks.basis C.ρ} →
    SimConj (fun t => (E.A.val t).val) (arthurBlock (τ C.ρ) (C.d - 1).toPNat' 2) →
    ∀ Y₀ : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y₀ →
    ∑ j, Y₀.d j = (J.choice x (L.move 0)).pos.key.G.degree →
    ∑ j : Fin Y₀.m, Y₀.d j.castSucc = (J.choice x (L.move L.s₁)).pos.key.G.degree →
    GLMatching L.σ L.hσ L.ψW L.cor J Y₀.X (J.choice y 0).pos.key →
    GLMatching L.σ L.hσ L.ψW L.cor J (fun j => swapRep (Y₀.X j))
      (J.choice x (L.move 0)).pos.key →
    GLMatching L.σ L.hσ L.ψW L.cor J (fun j : Fin Y₀.m => Y₀.X j.castSucc)
      (J.choice y L.s₁).pos.key →
    GLMatching L.σ L.hσ L.ψW L.cor J (fun j : Fin Y₀.m => swapRep (Y₀.X j.castSucc))
      (J.choice x (L.move L.s₁)).pos.key →
    (∀ P, L.KeyData 0 (Z := Y₀.X) P) →
    (∀ P, L.KeyData L.s₁ (Z := fun j : Fin Y₀.m => Y₀.X j.castSucc) P) →
    (∀ s, s ≠ 0 → s ≠ L.s₁ → L.RowsAt s) →
    ∃ I : MixedBranchRows.AmbientInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (y := y) (p := p)
        (hρ := hρ) (hg := hg) E,
      I.move = L.move ∧ I.Jd = L.Jd ∧ HEq (I.family 0) Y₀.X ∧
      HEq (I.family L.s₁) (fun j : Fin Y₀.m => Y₀.X j.castSucc)

end Statement

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
