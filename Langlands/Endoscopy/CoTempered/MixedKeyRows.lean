import Langlands.Endoscopy.CoTempered.MixedKeyChange
import Langlands.Endoscopy.CoTempered.MixedMarkedSplit

/-! # Rows of the positive key changes and of the factor inputs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys
open scoped Classical
universe u uc l t v k i g r o a w

namespace MixedKeyRows

section Cast
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

/-- A representation space of `GL_N(E)` read at an equal degree `N'`. -/
def castSpace {N N' : ℕ} (h : N = N') (V : MixedSign.Space.{u, max u l} F E N) :
    MixedSign.Space.{u, max u l} F E N' := h ▸ V

/-- A linear automorphism read on the space at an equal degree. -/
def castEquiv {N N' : ℕ} (h : N = N') {V : MixedSign.Space.{u, max u l} F E N}
    (op : V ≃ₗ[ℂ] V) : castSpace h V ≃ₗ[ℂ] castSpace h V := by
  subst h
  exact op

theorem castEquiv_twists {N N' : ℕ} (h : N = N') {V : MixedSign.Space.{u, max u l} F E N}
    (op : V ≃ₗ[ℂ] V)
    (tw : letI := (fieldData F E).topology
      ∀ g v, op (V.representation g v) = V.representation (glTwist σ N hσ g) (op v)) :
    letI := (fieldData F E).topology
    ∀ g v, castEquiv h op ((castSpace h V).representation g v) =
      (castSpace h V).representation (glTwist σ N' hσ g) (castEquiv h op v) := by
  subst h
  exact tw

theorem castSpace_finite {N N' : ℕ} (h : N = N') {V : MixedSign.Space.{u, max u l} F E N}
    (hf : letI := (fieldData F E).topology; V.HasFiniteLength) :
    letI := (fieldData F E).topology; (castSpace h V).HasFiniteLength := by
  subst h
  exact hf

theorem castSpace_irreducible {N N' : ℕ} (h : N = N') {V : MixedSign.Space.{u, max u l} F E N}
    (hi : letI := (fieldData F E).topology; V.representation.IsIrreducible) :
    letI := (fieldData F E).topology; (castSpace h V).representation.IsIrreducible := by
  subst h
  exact hi

/-- Arthur's normalization read at an equal degree. -/
def castNormalized {ψW : AdditiveCharacter F E} {N N' : ℕ} (h : N = N')
    {V : MixedSign.Space.{u, max u l} F E N} {op : V ≃ₗ[ℂ] V}
    (n : MixedOperators.ArthurNormalized σ hσ ψW V op) :
    MixedOperators.ArthurNormalized σ hσ ψW (castSpace h V) (castEquiv h op) := by
  subst h
  exact n

/-- A GL row read at an equal degree. -/
def castRow {N N' : ℕ} (h : N = N') {V : MixedSign.Space.{u, max u l} F E N}
    {op : V ≃ₗ[ℂ] V} {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}
    {R : PacketTable.PrincipalData.{t,v,k,i,g,r,o,a} B x}
    (row : MixedOperators.Row σ hσ V op R) :
    MixedOperators.Row σ hσ (castSpace h V) (castEquiv h op) R := by
  subst h
  exact row

/-- A terminal sign read at an equal degree. -/
theorem castTerminal (hc : letI := (fieldData F E).topology; Continuous σ) {N N' : ℕ}
    (h : N = N') {V : MixedSign.Space.{u, max u l} F E N}
    (hf : letI := (fieldData F E).topology; V.HasFiniteLength) (op : V ≃ₗ[ℂ] V)
    (tw : letI := (fieldData F E).topology
      ∀ g v, op (V.representation g v) = V.representation (glTwist σ N hσ g) (op v))
    {U : MixedSign.Space.{u, max u l} F E N} {A : U ≃ₗ[ℂ] U} {β : ℂ}
    (hT : MixedOperators.TerminalSign (MixedOperators.sourceComplex σ hσ hc V hf op tw) U A β) :
    MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc (castSpace h V) (castSpace_finite h hf)
        (castEquiv h op) (castEquiv_twists h op tw))
      (castSpace h U) (castEquiv h A) β := by
  subst h
  exact hT

end Cast

section Trace
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Two families of A-parameters of the Weil group of `E` have the same total character:
the sums of the traces of their members agree at every point. -/
def SameTrace {n n' : ℕ} {d : Fin n → ℕ} {d' : Fin n' → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d' j)) : Prop :=
  ∀ w b c, ∑ j, Matrix.trace ((X j).val ((w, b), c)).val =
    ∑ j, Matrix.trace ((X' j).val ((w, b), c)).val

variable {n n' : ℕ} {d : Fin n → ℕ} {d' : Fin n' → ℕ}
  {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
  {X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d' j)}

/-- Families with the same total character have the same total degree. -/
theorem SameTrace.degree (h : SameTrace X X') : ∑ j, d j = ∑ j, d' j := by
  have h1 := h 1 1 1
  have e : ∀ {m : ℕ} {e : Fin m → ℕ} (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (e j)),
      ∑ j, Matrix.trace ((Y j).val ((1, 1), 1)).val = ((∑ j, e j : ℕ) : ℂ) := by
    intro m e Y
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Prod.mk_one_one, Prod.mk_one_one, map_one, Units.val_one, Matrix.trace_one,
      Fintype.card_fin]
  rw [e X, e X'] at h1
  exact_mod_cast h1

/-- The swapped families of two families with the same total character have the same
total character. -/
theorem SameTrace.swap (h : SameTrace X X') :
    SameTrace (fun j => swapRep (X j)) (fun j => swapRep (X' j)) :=
  fun w b c => h w c b

/-- The associated L-parameters of two families with the same total character have the
same total character. -/
theorem SameTrace.associated (h : SameTrace X X')
    (w : weilSubgroup F E) (b : SL₂) :
    ∑ j, Matrix.trace ((associatedArtinRep (X j)).val (w, b)).val =
      ∑ j, Matrix.trace ((associatedArtinRep (X' j)).val (w, b)).val :=
  h w b _

/-- Removing the last member of two families with the same total character, when the
two last members agree, leaves families with the same total character. -/
theorem SameTrace.castSucc {m m' : ℕ} {e : Fin (m + 1) → ℕ} {e' : Fin (m' + 1) → ℕ}
    {Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (e j)}
    {Y' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (e' j)} (h : SameTrace Y Y')
    (hd : e (Fin.last m) = e' (Fin.last m')) (hl : HEq (Y (Fin.last m)) (Y' (Fin.last m'))) :
    SameTrace (fun j : Fin m => Y j.castSucc) (fun j : Fin m' => Y' j.castSucc) := by
  intro w b c
  have h1 := h w b c
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h1
  have hlast : Matrix.trace ((Y (Fin.last m)).val ((w, b), c)).val =
      Matrix.trace ((Y' (Fin.last m')).val ((w, b), c)).val := by
    generalize Y (Fin.last m) = A at hl
    generalize Y' (Fin.last m') = A' at hl
    generalize e (Fin.last m) = N at A hd
    subst hd
    cases eq_of_heq hl
    rfl
  rw [hlast] at h1
  exact add_right_cancel h1

end Trace

section Parameter
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- `MixedOperators.HasParameter` at a degree `N` and a prescribed total character `S`
of the associated L-parameter. -/
def ParameterAt (c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))) (N : ℕ)
    (S : localWeilGroup (E.asPadicField (p := p)) → SL₂ → ℂ)
    (rep : MixedSign.Space.{u, max u l} F E N) (pos : 0 < N) : Prop :=
  ∃ φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) N,
    (∀ w b, Matrix.trace (φ.val (w, b)).val = S w b) ∧
    letI : TopologicalSpace (E.asPadicField (p := p)).Carrier :=
      (E.asPadicField (p := p)).canonicalTopologicalData.topology
    letI : TopologicalSpace (GeneralLinear N (E.asPadicField (p := p)).Carrier) :=
      (E.asPadicField (p := p)).canonicalGeneralLinearTopology _
    haveI := (E.asPadicField (p := p)).canonicalGeneralLinearTopologicalGroup N
    ∃ A : Correspondence.AutomorphicObject.{u, max u l} (E.asPadicField (p := p)) ⟨_, pos⟩,
      GLNormalization.onLClasses (E.asPadicField (p := p))
        (GLNormalization.artinMap (E.asPadicField (p := p)) c) ⟨_, pos⟩ (lClassOf φ) =
          Correspondence.automorphicClassOf (E.asPadicField (p := p)) A ∧
      Nonempty (A.obj.representation.Equiv rep.representation)

theorem hasParameter_iff (c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p)))
    {n : ℕ} {d : Fin n → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (rep : MixedSign.Space.{u, max u l} F E (∑ j, d j)) (pos : 0 < ∑ j, d j) :
    MixedOperators.HasParameter c X rep pos ↔
      ParameterAt c (∑ j, d j) (fun w b => ∑ j,
        Matrix.trace ((associatedArtinRep (X j)).val (standaloneWeilEquiv F E w, b)).val)
        rep pos :=
  Iff.rfl

theorem ParameterAt.cast {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
    {N N' : ℕ} (h : N = N') {S S' : localWeilGroup (E.asPadicField (p := p)) → SL₂ → ℂ}
    (hS : ∀ w b, S w b = S' w b) {rep : MixedSign.Space.{u, max u l} F E N} {pos : 0 < N}
    (pos' : 0 < N') (hp : ParameterAt c N S rep pos) :
    ParameterAt c N' S' (castSpace h rep) pos' := by
  subst h
  obtain ⟨φ, hφ, rest⟩ := hp
  exact ⟨φ, fun w b => (hφ w b).trans (hS w b), rest⟩

end Parameter

section Reindex
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {n n' : ℕ} {d : Fin n → ℕ} {d' : Fin n' → ℕ}
  {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
  {X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d' j)}

/-- An Arthur row of a family is an Arthur row of every family with the same total
character: the same representation with the same action, read at the equal degree. -/
def reindex (h : SameTrace X X') (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X) :
    MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X' where
  rep := castSpace h.degree src.rep
  action := castEquiv h.degree src.action
  twists := castEquiv_twists h.degree src.action src.twists
  finite := castSpace_finite h.degree src.finite
  irreducible := castSpace_irreducible h.degree src.irreducible
  pos := h.degree ▸ src.pos
  parameter := (hasParameter_iff c X' _ _).mpr
    (ParameterAt.cast h.degree (fun _ _ => h.associated _ _) _
      ((hasParameter_iff c X src.rep src.pos).mp src.parameter))
  normalized := castNormalized h.degree src.normalized

end Reindex

section Pairs
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ) (ψW : AdditiveCharacter F E)
  (c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p)))
  {n : ℕ} {d : Fin n → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)

/-- The GL rows of a change from the key `a` to the key `b` for a family `X`: the
representation `π_ψ` of `⊕ X j` and the representation `π_ψ̂` of the swapped family, each
with Arthur's action, read as the GL rows of `a` and `b`, and a terminal sign `β` of the
actual Aubert complex of the first on the second. These are the fields of
`MixedSplitInput.FactorInput` that do not involve a factor comparison. -/
structure RowPair (a b : Key K) where
  src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X
  tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j))
  degree : ∑ j, d j = b.G.degree
  srcRow : MixedOperators.Row σ hσ src.rep src.action (D.gl a)
  tgtRow : MixedOperators.Row σ hσ tgt.rep tgt.action (D.gl b)
  β : ℂ
  terminal : MixedOperators.TerminalSign
    (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists)
    tgt.rep tgt.action β

variable {σ hσ hc ψW c X D}

/-- The row pair whose terminal sign is `ordinaryBeta` of `MixedOrdinarySwapStatement`. -/
def RowPair.ofOrdinary (h : MixedOrdinarySwapStatement.{u,uc,l}) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : MixedOperators.Shape (X k))
    (hd : ∀ j, 0 < d j) (hfull : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c)
    {a b : Key K} (src : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c X)
    (tgt : MixedOperators.ArthurRow.{u,uc,l} σ hσ ψW c (fun j => swapRep (X j)))
    (degree : ∑ j, d j = b.G.degree)
    (srcRow : MixedOperators.Row σ hσ src.rep src.action (D.gl a))
    (tgtRow : MixedOperators.Row σ hσ tgt.rep tgt.action (D.gl b)) :
    RowPair σ hσ hc ψW c X D a b where
  src := src
  tgt := tgt
  degree := degree
  srcRow := srcRow
  tgtRow := tgtRow
  β := MixedSplitInput.FactorInput.ordinaryBeta h k htemp hshape hd hfull hc src tgt
  terminal := MixedSplitInput.FactorInput.ordinaryBeta_terminal h k htemp hshape hd hfull hc
    src tgt

/-- The row pair of a family read for every family with the same total character. The
representations, actions, GL rows and the terminal sign are the same. -/
def RowPair.reindex {n' : ℕ} {d' : Fin n' → ℕ}
    {X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d' j)} {a b : Key K}
    (P : RowPair σ hσ hc ψW c X D a b) (h : SameTrace X X') :
    RowPair σ hσ hc ψW c X' D a b where
  src := MixedKeyRows.reindex h P.src
  tgt := MixedKeyRows.reindex h.swap P.tgt
  degree := h.degree.symm.trans P.degree
  srcRow := castRow h.degree P.srcRow
  tgtRow := castRow h.swap.degree P.tgtRow
  β := P.β
  terminal := castTerminal hc h.degree P.src.finite P.src.action P.src.twists P.terminal

theorem RowPair.reindex_β {n' : ℕ} {d' : Fin n' → ℕ}
    {X' : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d' j)} {a b : Key K}
    (P : RowPair σ hσ hc ψW c X D a b) (h : SameTrace X X') : (P.reindex h).β = P.β :=
  rfl

/-- The key change of a row pair (`KeyChange.ofTerminal`). -/
def RowPair.keyChange {a b : Key K} (P : RowPair σ hσ hc ψW c X D a b)
    (hg : (B.P a).group = (B.P b).group) (rows : D.PrincipalRows a) (rows' : D.PrincipalRows b)
    (presents : D.PresentsRows a rows) (presents' : D.PresentsRows b rows')
    (change : ∀ S ∈ rows', ∃ R ∈ rows,
      Nonempty (R.Change (rowChange P.srcRow P.tgtRow).symm
        (rowChange_symm_twist P.srcRow P.tgtRow) (connectedMap (B := B) hg) S))
    (haar : (D.gl b).glGroup.haar.map (rowChange P.srcRow P.tgtRow) = (D.gl a).glGroup.haar) :
    KeyChange.{g,r,i,o,t,v,k,a,u,l} D (fieldData F E) a b P.β :=
  KeyChange.ofTerminal D hc P.degree P.src.rep P.src.finite P.src.action P.src.twists
    P.srcRow P.tgtRow P.terminal hg rows rows' presents presents' change haar

/-- The factor input of a row pair for a factor comparison `F₀` whose scalar is the
terminal sign of the pair, with ECR1 and the nonvanishing at the target key. -/
def RowPair.factorInput {a b : Key K} {P' Q' : ECR.Parameter.{t,v,k,i} B.C}
    {ea : B.P a = P'} {eb : B.P b = Q'} (P : RowPair σ hσ hc ψW c X D a b)
    (F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b))
    (hβ : F₀.beta = P.β) (ecr1 : D.ECR1 b) (nonvanishing : MixedFactorSign.Nonvanishing D b) :
    MixedSplitInput.FactorInput.{u,uc,l} σ hσ hc ψW c X D ea eb F₀ where
  src := P.src
  tgt := P.tgt
  degree := P.degree
  srcRow := P.srcRow
  tgtRow := P.tgtRow
  β := P.β
  terminal := P.terminal
  signed := MixedFactorSign.signed_of_beta_eq hc P.degree P.src.rep P.src.finite P.src.action
    P.src.twists P.srcRow P.tgtRow P.terminal F₀ hβ ecr1
  ecr1 := ecr1
  nonvanishing := nonvanishing

end Pairs

end MixedKeyRows

open MixedKeyRows

/-- Two hatted families in the sense of `MixedMarkedSplit.Hatted` for the same case data
have the same total character. Each member of a hatted family is conjugate to the tensor
block `τ ⊠ S_a ⊠ S_b` of an L-representation `τ`, trivial on `SL₂`, whose Weil
constituents are the single catalog class of its label `(w, a, b)`, and the labels of the
members list the ambient blocks of the replacement. -/
def HattedTraceStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W)
    (C : StarChain X.φ₀ X.p₀) {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}
    {p : B.Presentation x} {T : StarKeyData X.D B p} (R : StarCaseRealization X T)
    (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual X.block = X.block) {n : ℕ}
    {A : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n}
    (Y Y' : MixedSplit.Family X.D.factors.lift A (swapRep X.D.factors.gl)),
    MixedMarkedSplit.Hatted X C R dual hρ hg Y → MixedMarkedSplit.Hatted X C R dual hρ hg Y' →
      SameTrace Y.X Y'.X

end Langlands.Endoscopy.CoTempered
