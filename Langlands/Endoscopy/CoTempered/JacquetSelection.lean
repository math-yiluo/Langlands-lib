import Langlands.Endoscopy.CoTempered.JacquetChoice

/-! # Selecting the residual packet with its assigned duality -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open JacquetSegments JacquetInsertion
open scoped Classical

universe u g r i o w t v k a l h s₁ s₂ s₃
namespace JacquetSelection
variable {W : Type w} {F F' : StarFactors.{u}}

private theorem transportGL (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : W)
    (h : matrixConstituents F.ρ = {b z}) :
    matrixConstituents F'.ρ = {StarFactors.transportNames e b z} := by
  cases e
  exact h

private theorem transportDim (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : W) :
    (StarFactors.transportNames e b z).1.val = (b z).1.val := by
  cases e
  rfl

private theorem baseDim {m n : ℕ+} (X : WeilArthurBlock F.F F.E m n) :
    X.base.1.val = m.val := by
  change Module.finrank ℂ (Fin m.val → ℂ) = m.val
  simp

private theorem dimOnBlocks {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (E : StarCaseRealization X T) {z : W × ℕ} (h : z ∈ X.φ₀) :
    X.dim z.1 = (E.basis z.1).1.val := by
  rw [E.blocks, ofFamily] at h
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h
  change X.dim (E.label j) = (E.basis (E.label j)).1.val
  rw [E.dim, E.weil]
  exact (baseDim (F := X.D.factors) (E.block j)).symm

end JacquetSelection

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} {δ : Λ} {m n : ℕ}

/-- The retained standard parameter and selected summand, with the Weil labels
on the smaller key checked against the assigned row. -/
structure JacquetSelection (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L) (A : JacquetRank c.T p)
    (N : p.Counts) (Q : StarSource (A.inducing cat) S Z.inducing) (δ : Λ) (m n : ℕ) where
  line : Q.ρ = c.mark.ρ
  parts : c.mark.hnt.m₀ = Q.m₀ + removed δ C.d m n
  below : Below δ C.d Q.m₀
  M : A.Selected R N Q
  range : StandardRange B
  valid : ok M.mark
  G : StarGoodBlocks M.U
  aligned : ∀ j, StarFactors.transportNames M.factors c.blocks.basis (Z.label j) = (G.block j).base
  keep : JacquetBlocks.Retains c.X.φ₀ (TableOcc.param T.L Z.occ)

namespace JacquetSelection

/-- Recover the tempered pair, select the summand and identify its Weil labels. -/
theorem select (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (range : StandardRange B) (realization : R.Realizes p N)
    (inputs : ExistenceInputs N S Q.ρ c.X.D.factors.a c.X.D.factors.b)
    (line : Q.ρ = c.mark.ρ) (hm : 0 < m)
    (recov : JacquetRecovery.{g,r,l,s₁,s₂,s₃} S
      (c.X.D.inducing.packet.label c.X.D.inducing.occ) ((B.packet Q.key).label Q.occ)
      Q.m₀ δ C.d m n)
    (blocks : ∀ M : A.Selected R N Q, ok M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
      Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
        Z.row.swap.original M.U.field₀))
    (swapped : ∀ j w d, Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
      Matrix.trace ((B.block p.residual.G p.residual.field_eq
        ((B.P p.residual).block j)).val ((w,1),d)).val)
    (retains : JacquetBlocks.Retains c.X.φ₀ (TableOcc.param T.L Z.occ)) :
    Nonempty (JacquetSelection c C T Z A N Q δ m n) := by
  obtain ⟨tail,parts,below⟩ := recov.recover C.hd hm c.mark.hnt.standard₀ Q.standard
  obtain ⟨M⟩ := A.select sel range realization Q inputs c.mark.hnt line tail
  obtain ⟨inRange,⟨G⟩,⟨labels⟩⟩ := blocks M
  have names := (trace (B := B)).2.2 Z G _ labels swapped
  exact ⟨⟨line, parts, below, M, range, inRange, G, names, retains⟩⟩

variable (H : JacquetSelection c C T Z A N Q δ m n)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})

omit [DecidableEq W] in
private theorem signs (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (cat : BlockTraceCatalog B) {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B p}
    (G : StarGoodBlocks U) (names : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.factors.F X.factors.E))
    (label : (B.P p.residual).I → W) (aligned : ∀ j, names (label j) = (G.block j).base) :
    ∃ f : W → ℕ → ℂ, ∀ j, f (label j) (B.C.arthurDim ((B.P p.residual).block j)) =
      B.sign p.residual U.inducingOcc (e j) := by
  obtain ⟨f, _, _, rc, _, labels⟩ := good cat U G (Equiv.refl _)
  refine ⟨fun z => f (names z), ?_⟩
  intro j
  have v := rc.values j
  rw [labels] at v
  change f (names (label j)) _ = _
  rw [aligned]
  exact v

omit [DecidableEq W] in
private theorem realizeGood {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B p}
    (G : StarGoodBlocks U) (names : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.factors.F X.factors.E))
    (label : (B.P p.residual).I → W) (aligned : ∀ j, names (label j) = (G.block j).base)
    (w : W → ℕ) (z : W) (gl : matrixConstituents X.factors.ρ = {names z})
    (dimGL : w z = X.factors.h.val) (dim : ∀ j, w (label j) = B.C.lDim ((B.P p.residual).block j))
    (φ : Multiset (W × ℕ)) (param : φ = ofFamily label (fun j => B.C.arthurDim ((B.P p.residual).block j)))
    (degree : (φ.map fun x => w x.1 * x.2).sum = X.factors.n)
    (f : W → ℕ → ℂ) (values : ∀ j, f (label j) (B.C.arthurDim ((B.P p.residual).block j)) =
      B.sign p.residual U.inducingOcc (e j)) :
    ∃ E : StarCaseRealization (⟨X, φ, f, w, z, degree, G.gl, G.co⟩ : StarCaseData.{u,g,r,i,o,w} W) U,
      E.label = label := by
  let Y : StarCaseData.{u,g,r,i,o,w} W := ⟨X, φ, f, w, z, degree, G.gl, G.co⟩
  let E : StarCaseRealization Y U :=
    { good := G.good
      basis := names
      gl := gl
      dimGL := dimGL
      label := label
      block := G.block
      identifies := G.identifies
      trivialDeligne := G.trivialDeligne
      dual := by
        intro j
        have h := G.dual j
        dsimp only [Y]
        cases he : X.factors.lift <;> rw [he] at h <;> exact h
      weil := aligned
      dim := dim
      blocks := param
      values := values
      parity := by
        intro l hl
        change (z, l) ∈ φ at hl
        rw [param, ofFamily] at hl
        obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hl
        obtain ⟨hb, he⟩ := Prod.mk.inj hj
        subst l
        apply G.parity j
        rw [gl, ← aligned j, hb] }
  exact ⟨E, rfl⟩

omit [DecidableEq W] in
private theorem realization (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    {L : TableLabels B W} (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p L)
    (A : JacquetRank c.T p) {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} (M : A.Selected R N Q)
    (G : StarGoodBlocks M.U)
    (aligned : ∀ j, StarFactors.transportNames M.factors c.blocks.basis (Z.label j) = (G.block j).base)
    (keep : JacquetBlocks.Retains c.X.φ₀ (TableOcc.param L Z.occ)) :
    ∃ (f : W → ℕ → ℂ) (degree : ((TableOcc.param L Z.occ).map fun z => c.X.dim z.1 * z.2).sum =
      M.Y.factors.n) (E : StarCaseRealization
        (⟨M.Y, TableOcc.param L Z.occ, f, c.X.dim, c.X.block, degree, G.gl, G.co⟩ :
          StarCaseData.{u,g,r,i,o,w} W) M.U), E.label = Z.label := by
  let names := StarFactors.transportNames M.factors c.blocks.basis
  have gl : matrixConstituents M.Y.factors.ρ = {names c.X.block} :=
    transportGL M.factors c.blocks.basis c.X.block c.blocks.gl
  have dim : ∀ j, c.X.dim (Z.label j) = B.C.lDim ((B.P p.residual).block j) := by
    intro j
    obtain ⟨m, hm, _⟩ := keep (Z.label j) (B.C.arthurDim ((B.P p.residual).block j)) (by
      rw [Z.param, ofFamily]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    exact (dimOnBlocks c.blocks hm).trans
      (((transportDim M.factors c.blocks.basis (Z.label j)).symm.trans
        (congrArg (fun b => b.1.val) (aligned j))).trans
          (baseDim (F := M.Y.factors) (G.block j)))
  have degree : ((TableOcc.param L Z.occ).map fun z => c.X.dim z.1 * z.2).sum =
      M.Y.factors.n := by
    refine Eq.trans ?_ ((B.degree p.residual).trans M.U.degree₀)
    simp only [Z.param, ofFamily, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
      G.good, Multiset.map_zero, zero_add, add_zero, Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro j _
    exact congrArg (· * _) (dim j)
  have dimGL : c.X.dim c.X.block = M.Y.factors.h.val := by
    rw [M.factors]
    exact c.blocks.dimGL
  obtain ⟨f,hf⟩ := signs good cat G names Z.label aligned
  exact ⟨f, degree, realizeGood G names Z.label aligned c.X.dim c.X.block gl dimGL dim
    _ Z.param degree f hf⟩

/-- Construct the smaller packet with the assigned row and duality defining
its inducing occurrence. The realization of its Weil labels is chosen first. -/
def choice (H : JacquetSelection c C T Z A N Q δ m n)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k}) :
    JacquetChoice c C T Z A N Q δ m n := by
  let M := H.M
  let aux := realization good c Z A H.M H.G H.aligned H.keep
  let Y : StarCaseData.{u,g,r,i,o,w} W :=
    ⟨M.Y, TableOcc.param T.L Z.occ, aux.choose, c.X.dim, c.X.block,
      aux.choose_spec.choose, H.G.gl, H.G.co⟩
  let E : StarCaseRealization Y M.U := aux.choose_spec.choose_spec.choose
  have labels : E.label = Z.label := aux.choose_spec.choose_spec.choose_spec
  have keep := H.keep
  have par : ∀ z n m, (z,n) ∈ Y.φ₀ → (z,m) ∈ Y.φ₀ → n % 2 = m % 2 := by
    intro z n m hn hm
    obtain ⟨n', hn', en⟩ := keep z n hn
    obtain ⟨m', hm', em⟩ := keep z m hm
    exact en.trans ((c.lengthParity z n' m' hn' hm').trans em.symm)
  let b : StarPacketCase R S W ok := ⟨y, p, N, ⟨Z.inducing, M.s⟩, Y, M.U, M.mark, H.valid, E, par⟩
  have len := congrArg (fun F : StarFactors => F.b.val) M.factors
  refine ⟨H.line, H.parts, H.below, M, b, Z.swap E labels, Z.swap_occ E labels M.mark.inducing, rfl, HEq.rfl, rfl, HEq.rfl,
    rfl, rfl, rfl, M.factors, len,
    M.residual, M.generator, ?_⟩
  change _ ↔ B.C.goodType (B.P y).group (p.gl M.U.j)
  rw [M.place]
  exact A.good H.range

theorem choice_dual : (H.choice good).E.dual = Z.dual := rfl

theorem choice_I : (H.choice good).E.I = Z.I := rfl

end JacquetSelection
end Langlands.Endoscopy.CoTempered
