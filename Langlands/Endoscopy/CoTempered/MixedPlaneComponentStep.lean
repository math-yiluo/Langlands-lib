import Langlands.Endoscopy.CoTempered.MixedPlaneComponentOrder
import Langlands.Endoscopy.CoTempered.MixedPlaneComponentTable
import Langlands.Endoscopy.CoTempered.MixedPlaneTempered

/-! # The mixed packet step at a split plane with component temperedness -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open MixedComponentSelectionTable MainDiagram MixedScalar SmoothRep MixedRealization
open scoped Classical
universe u g r i o w t v k a l h s y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ f₂ s₂
set_option maxHeartbeats 5500000

-- The enlargement uses the common universe of the two sets of labels.
set_option linter.checkUnivs false in
/-- The Jacquet bounds, product computations and GL operator statements used
at the marked summand. -/
structure ComponentBranchLemmas : Prop where
  tail : MixedTailFamilyStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
  character : MixedCharacterFamilyStatement.{w,max o t,g,r}
  enlarge : MixedEnlargementFamilyStatement.{w,max o t,g,r}
  products : MixedComponentProductsFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,u,f,j₁,z₂}
  standard : MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁}
  insertion : MixedInsertionStatement.{g,r,l,z₂,j₁}
  hatted : MixedHattedStatement.{u,g,r,i,o,w,t,v,k}
  block : MixedBlockShapeStatement.{u}
  operators : MixedOperatorsGLStatement.{u,uc,ul}

namespace ComponentTable
private theorem transport {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) m}
    {B : ARep nonarchimedean (weilSubgroup F E) n} (hd : m = n) (h : HEq A B)
    (P : ∀ {d : ℕ}, ARep nonarchimedean (weilSubgroup F E) d → Prop) : P A ↔ P B := by
  subst n
  rw [eq_of_heq h]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {W : Type w} [DecidableEq W] {Λ : Type l}
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} {P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg)}
    {i₀ : Fin P.q.t} {D₀ : InnerKeys P.q i₀} {N : P.p.Counts} {H : P.q.Counts}
    {A : MixedPlane R P.p N P.q H D₀.base D₀.z (MixedShift.replacement c.X C dual hρ hg).blocks}
    {I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg
      P.p.residual P.q.residual D₀.base A.d}
    {T : MixedPairing.Comparison J P.y P.x}
    (D : ComponentTable D₀ A I T)

include D in
/-- Compute the two endpoints at the same member and normalize the split factors. -/
theorem branch (range : StandardRange B) (pres : ∀ x, B.Presents x)
    (dim : B.C.dim (P.q.gl i₀) = 1) (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (lem : ComponentBranchLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,f,j₁,z₂,uc,ul})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1)
    (sel : MixedComponentSelect.FamilySelected I)
    (M : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s,y₁,z₁} c C P.p N sel.occ)
    {X : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion c.X C X)
    {U : StarKeyData X B P.p} {j : N.Summand ((B.packet P.p.residual).label sel.occ)}
    (mark : StarMarked R S U N ⟨sel.occ,j⟩)
    (factors : X.factors = M.factors) (residual : X.residual = c.X.D.residual)
    (line : mark.ρ = c.mark.ρ) (kept : mark.hnt.m₀ = M.m)
    {b : Λ} (basis : JacquetBasisA c C b) (eq : M.b = b)
    (shape : SimConj (fun t => (E.A.val t).val) (arthurBlock (basis.ρ C.ρ) (C.d - 1).toPNat' 2))
    (first : MixedComponentProducts.FamilyFirst.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,u,f} sel M)
    (second : MixedComponentProducts.FamilySecond.{u,g,r,i,o,w,t,v,k,a,l,h,s,y₁,z₁,u,f,j₁,z₂} sel M X
      (N.matchOcc ⟨sel.occ,j⟩))
    (G : MixedBranch.Factors.{u,g,r,i,o,w,t,v,k,a,l,uc,ul} (p := P.p) (hρ := hρ) (hg := hg) E T) :
    Nonempty (Same.{u,g,r,i,o,w,t,v,k,a,max u ul,max o t,o} E ⟨sel.occ,j⟩ A) := by
  have labels : c.mark.ρ = M.b → c.X.block = C.ρ := by
    intro same
    apply c.blocks.basis.injective
    have src := congrArg (fun δ => matrixConstituents (c.mark.ordinary.weil δ)) (same.trans eq)
    simpa using (c.mark.ordinary.marked.trans c.blocks.gl).symm.trans (src.trans basis.line.source)
  let tgt : TableIrr B := ⟨(B.P P.y).group,A.J.ambient ((B.packet P.x).label (N.matchOcc ⟨sel.occ,j⟩))⟩
  have endClass : I.run.U.symm tgt = ⟨(B.P P.x).group,(B.packet P.x).label (N.matchOcc ⟨sel.occ,j⟩)⟩ := by
    dsimp only [tgt]
    rw [D.read, D.ambient]
  have endpoints := lem.products lem.standard lem.insertion hc sel M mark factors residual line kept
    labels first D.amb tgt endClass (fun _ => second)
  have hd : c.X.D.b < C.d := by rw [length_one P i₀ dim]; exact C.hd
  have wd : wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (basis.ρ C.ρ) =
      (basis.ρ C.ρ).val.comp (MonoidHom.inl _ SL₂) := by
    ext w : 1
    let a := (artinNorm c.X.D.factors.F c.X.D.factors.E).diagonal w
    change (basis.ρ C.ρ).val (w,a) = (basis.ρ C.ρ).val (w,1)
    have prod : (w,a) = (w,(1 : SL₂)) * (1,a) := by simp
    rw [prod, map_mul, basis.second, mul_one]
  have target : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) (basis.ρ C.ρ)) =
      {c.blocks.basis C.ρ} := by rw [wd]; exact basis.line.target
  obtain ⟨-, -, -, last⟩ := lem.hatted c.X C hc c.blocks G.parity G.oldParity G.glParity
    basis.ρ basis.second target E.A shape
  obtain ⟨Y,labels',⟨diag⟩,list,pos,blocks⟩ := last dual hρ hg
  have hY : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y :=
    ⟨⟨diag⟩,pos,labels',list,blocks⟩
  obtain ⟨hshape⟩ : Nonempty (MixedOperators.Shape (Y.X Y.k.castSucc)) := by
    apply (transport Y.mixedDim Y.mixed (fun A => Nonempty (MixedOperators.Shape A))).mpr
    exact lem.block (basis.ρ C.ρ) (c.blocks.basis C.ρ) (basis.second C.ρ) target
      (C.d - 1).toPNat' E.A shape
  let s := T.move.symm (P.p.component P.p.flipAll)
  have minus : (T.neg s).beta = MixedCross.sign c.X.D.factors.lift
      (d := fun _ : Fin 1 => Y.d (Fin.last Y.m)) (fun _ => Y.X (Fin.last Y.m)) := by
    apply (transport Y.glDim Y.gl (fun X => (T.neg s).beta =
      MixedCross.sign c.X.D.factors.lift (fun _ : Fin 1 => X))).mpr
    exact G.singleton
  obtain ⟨norm⟩ := MixedSplitInput.normalizations lem.operators c.X.D.factors.lift
    c.X.D.factors.ψE c.X.D.factors.μ c.X.D.factors.selfDual Y hshape pos G.σ G.hσ G.continuous
    G.split G.ψW G.invariant G.cor G.full T s (G.whole Y hY) (G.plus Y hY) G.zero minus
  exact D.same range pres dim good lem.enlarge lem.character hc lem.tail fixed sel j
    (endpoints.2 (.inr hd)) E Y diag norm

end ComponentTable

-- The Jacquet enlargement uses a common universe for both labels.
set_option linter.checkUnivs false in
/-- Inputs for preparing and comparing the same marked member. -/
structure ComponentStepLemmas : Prop where
  embedding : MixedComponentEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h}
  inducing : MixedInducingStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  models : MixedModelsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
  member : MixedMemberStatement.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
  branch : ComponentBranchLemmas.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,f,j₁,z₂,uc,ul}

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
variable {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))
    {j : Fin P.q.t} (D : InnerKeys P.q j) (N : P.p.Counts) (H : P.q.Counts)

/-- The two comparisons of standard modules use the same residual family as
selection. Reordering is relative to the smooth induction of a torus character. -/
structure ComponentRow where
  J : MixedAubert.Comparison P.p N P.q H
  d : Key K
  e : Key K
  groupD : d.G = P.q.residual.G
  groupE : e.G = P.y.G
  diagD : d.G.Tempered d.ψ
  diagE : e.G.Tempered e.ψ
  I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg P.p.residual P.q.residual D.base d
  family : MixedHead.Family (L.table K) D.z P.y
  U : MixedHead.Comparison D.z P.y e (L.transfer K)
    { (MixedShift.replacement c.X C dual hρ hg).blocks with base :=
      (MixedShift.replacement c.X C dual hρ hg).blocks.extend (MixedShift.replacement c.X C dual hρ hg).blocks.base } family
  param₀ : IrreducibleIsoClass.{0,g,r} ℂ ((L.table K).group P.q.residual).X → Option (TemperedBlockMultiset W)
  param : IrreducibleIsoClass.{0,g,r} ℂ ((L.table K).group P.y).X → Option (TemperedBlockMultiset W)
  detects₀ : ∀ π : LocalGroup.Irr.{g,r} ((L.table K).group P.q.residual),
    ((L.table K).group P.q.residual).Tempered π → param₀ π.val ≠ none
  detects : ∀ π : LocalGroup.Irr.{g,r} ((L.table K).group P.y),
    param π.val ≠ none → ((L.table K).group P.y).Tempered π
  diagonal : ∀ i, param₀ (MixedHead.identify P.q.residual d I.Q.same (((L.table K).packet d).label i)).val =
    some (MixedShift.replacement c.X C dual hρ hg).blocks.diagonal
  tempered : TemperedInduction (L.ops K) P.q (MixedShift.replacement c.X C dual hρ hg).blocks param₀ param
  weight : D.Weight
  reorder : ∀ i, Reordering (L.ops K) P.q (I.F.standard i) (((L.table K).group D.z).binaryInduced weight.χ)
    ((L.table K).packet D.z).label family.standard

variable {P D N H}

/-- Only the split inner induction uses the binary packet decomposition.
Both diagonal packets are in the ordinary tempered range. -/
def ComponentRow.models (A : ComponentRow.{u,g,r,i,o,w,t,v,k,a,l,h} P D N H)
    (split : BinaryPairingStatement.{g,r,i,o}) (binary : BinaryTempered V) (bound : BinaryBound (L.table K))
    (point : (L.table K).TrivialEndpoint) (temp : L.ComponentTemperedInput c.key.G)
    (range : StandardRange (L.table K)) (base : D.base.G = Index.splitEven 0)
    (hd : (L.table K).C.dim (P.q.gl j) = 1)
    (good : (L.table K).C.goodType ((L.table K).P c.key).group (c.pres.gl c.T.j))
    (real : (L.ops K).Realizes P.q H) (norm : PacketCoordinates.Normalized (L.ops K) P.p) :
    MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C dual hρ hg).blocks := by
  have hi : P.y.G.degree ≤ c.key.G.degree := by rw [P.group]; exact P.smaller.le
  have packet := D.splitPacket temp point hi P.one' base hd
  have line := D.goodLine (P := P) range hd good
  have diag := diagonalMembers P D base binary bound temp A.groupD A.groupE A.diagD A.diagE
  exact ⟨packet.single,P.group,A.J,A.I.F,A.family,A.d,A.e,A.groupD,A.groupE,A.I.Q,A.U,
    diag.1,diag.2,real,finiteAction norm,A.param₀,A.param,A.detects₀,A.detects,A.diagonal,A.tempered,
    A.weight.joint (F := A.I.F) (U := A.family) split hd line packet A.reorder⟩

end

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : Coordinates L c C}
    {P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)}
    {j : Fin P.q.t} (D : InnerKeys P.q j) {N : P.p.Counts} {H : P.q.Counts}
    (Z : MixedPlane (L.ops K) P.p N P.q H D.base D.z (MixedShift.replacement c.X C id rfl rfl).blocks)
    (I : MixedComponentSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C id rfl rfl
      P.p.residual P.q.residual D.base Z.d)
    (U : c.blocks.WeilFamily)

/-- Analytic model and second product at the chosen occurrence. The comparison
is fixed before choosing a realization of the marked summand. -/
def AtComponentOrder (O : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I U)
    (T : MixedPairing.Comparison (L.transfer K) P.y P.x) : Prop :=
  ∀ Y : ComponentOrder.Prepared N O,
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L Y.data.T Y.data.mark.hnt Y.data.paired ∧
    MixedComponentProducts.FamilySecond.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f,j₁,z₂}
      O.sel Y.M Y.data.X (N.matchOcc ⟨O.sel.occ,Y.data.j⟩) ∧
    Nonempty (MixedBranch.Factors.{u,g,max g r,i,o,w,t,v,k,a,l,uc,ul}
      (p := P.p) (hρ := (rfl : id C.ρ = C.ρ)) (hg := (rfl : id c.X.block = c.X.block)) Y.data.E T)

/-- Data for one order over one fixed family table. -/
structure ComponentApplication where
  existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b
  order : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P I U
  outside : JacquetOccurrence.Outside I.T C.ρ I.swap.occ
  T : MixedPairing.Comparison (L.transfer K) P.y P.x
  table : ComponentTable D Z I T
  atOrder : AtComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Z I U order T

variable {D Z I U}

variable {F : Type f₂} [Field F] [TopologicalSpace F] {T : JacquetTable (L.table K) W}
    {G : Index (Quadratic V)} {J : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    {Q : Diagrams.{u,g,max g r,i,o,w,t,v,k,a,l,h} T G c C id rfl rfl
      P.p.residual P.q.residual D.base Z.d J}
    {cmp : MixedPairing.Comparison (L.transfer K) P.y P.x}
    {H' : TableJacquetData (L.table K) F W} {Ω : MixedTail.Scope T.spectrum}

/-- A selection result supplies both the missing-block vanishing and the
operator on the plane. Only the bottom segment of the extension is used. -/
def ComponentApplication.ofResult (X : ComponentExtension D Z Q cmp H' Ω)
    (selection : MixedComponentSelectionTableStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f₂,s₂})
    (bounded : MixedBoundedStatement.{t,v,k,i,g,max g r,o,w,f₂,s₂})
    (projection : MixedProjectionStatement.{t,v,k,i,g,max g r,o,w,f₂})
    (system : MixedComponentSelectionTable.System.{g,max g r,i,o,w,t,v,k,f₂,s₂} T H' Ω G)
    (hd : C.d = 2) (ht : C.t = 2) (result : Result Ω Q)
    (existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
    (O : ComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P result.input U)
    (atOrder : AtComponentOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
      D Z result.input U O cmp) :
    ComponentApplication.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Z result.input U :=
  ⟨existence,O,result.outside _,cmp,X.table selection bounded projection system (ht.trans hd.symm) result,
    atOrder⟩

/-- Apply both products at the member prepared from this order. The first
projection fixes the occurrence used by the analytic paths and the second product. -/
theorem ComponentApplication.mixed
    (B : ComponentApplication.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} D Z I U)
    (lem : ComponentStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul})
    (E : Conditions P D) (hd : C.d = 2) (hc : C.CaseC)
    (packet : L.PacketInput c.key.G) (cat : BlockTraceCatalog (L.table K))
    (hn : (L.ops K).Realizes P.p N) :
    P.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  have empty : natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0 := by
    rw [← B.order.sel.param]
    apply Multiset.card_eq_zero.mp
    change Multiset.card (Finset.univ.val.map (I.T.L.label D.base)) = 0
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ((L.table K).no_block D.empty).2]
  obtain ⟨Y⟩ := B.order.prepare lem.embedding ⟨lem.inducing,lem.models,lem.branch.standard,lem.member⟩
    hc E.range cat hn B.existence B.outside
  obtain ⟨refined,second,⟨factors⟩⟩ := B.atOrder Y
  have temp := E.temperedPair hd empty
  obtain ⟨col,paths⟩ := starRefined.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁}
    oneBlock residualDuality diagramRegularity L (p := P.p) (N := N)
    (y := ⟨B.order.sel.occ,Y.data.j⟩) (T := Y.data.T) Y.data.mark Y.data.paired Y.data.operator
    E.norm (((L.table K).subset_iff P.p.residual).mp temp.inducingPacket).1 refined
  let basis := JacquetBasisA.ofFamily (C := C) U (L.presents K c.pres.residual)
    A.H.infinitesimal A.H.line.source
  have same := B.table.branch E.range (L.presents K) E.dim E.good lem.branch hc (fun _ _ => rfl)
    B.order.sel Y.M Y.data.E Y.data.mark Y.data.factors Y.data.residual Y.data.line Y.data.kept
    basis Y.eq Y.data.shape Y.first second factors
  let lift : MixedPlaneLift.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁} L c C :=
    ⟨P.x,P.y,D.base,D.z,P.p,N,⟨B.order.sel.occ,Y.data.j⟩,P.q,H,id,fun _ _ => rfl,rfl,Y.data.X,Y.data.E,
      Y.data.T,Y.data.mark,Y.data.paired,Y.data.operator,col,paths,P.gl _,Y.M.types,
      Y.data.residual,Y.data.generator,P.degree,Z,fun _ => same⟩
  obtain ⟨lt,mixed⟩ := lift.mixed hc packet
  exact ⟨lt,mixed,mixed.equation⟩

/-- The rows are indexed by realized counts, with a single specified torus weight. -/
def Conditions.ComponentRows (E : Conditions P D) (weight : D.Weight) : Prop :=
  ∀ (N : P.p.Counts) (H : P.q.Counts), (L.ops K).Realizes P.p N →
    ∀ real : (L.ops K).Realizes P.q H,
    ∃ (R : ComponentRow.{u,g,max g r,i,o,w,t,v,k,a,l,h} P D N H) (U : c.blocks.WeilFamily),
      R.weight = weight ∧ Nonempty (ComponentApplication.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
        D (R.models E.split E.binary E.bound E.point E.temp E.range E.base E.dim E.good real E.norm) R.I U)

/-- Recover both smaller inductions from the packet input before selecting a row. -/
theorem Conditions.mixedComponent (E : Conditions P D)
    (lem : ComponentStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul})
    (hd : C.d = 2) (hc : C.CaseC) (packet : L.PacketInput c.key.G)
    (cat : BlockTraceCatalog (L.table K)) {weight : D.Weight}
    (rows : E.ComponentRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} weight) :
    P.x.G.degree < c.key.G.degree ∧ StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  obtain ⟨⟨N,hn⟩,⟨H,hh⟩⟩ := counts P packet
  obtain ⟨_,_,_,⟨B⟩⟩ := rows N H hn hh
  exact B.mixed lem E hd hc packet cat hn

end Langlands.Endoscopy.CoTempered.MixedPlane
