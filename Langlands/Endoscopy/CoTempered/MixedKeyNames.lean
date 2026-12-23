import Langlands.Endoscopy.CoTempered.MixedScalarCoordinates

/-! # Names of the tensor blocks from their characters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l

section Trace

/-- The character of a tensor formula is the product of the two characters. -/
theorem trace_tensorFormula {k : LocalKind} {G : Type*} [Group G] [TopologicalSpace G]
    {m n : ℕ+} {φ : LRep k G m} {ψ : AHom k G ((m : ℕ) * (n : ℕ))}
    (h : GlobalGL.TensorFormula m n φ ψ) (s : LSource k G) (a : SL₂) :
    Matrix.trace (ψ (s,a)).val =
      Matrix.trace (φ.val s).val * Matrix.trace (GlobalGL.arthurHom n a).val := by
  rw [Matrix.trace, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Matrix.diag, Fintype.sum_prod_type]
  rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => h s a i i r r

theorem trace_arthurHom_one (d : SL₂) : Matrix.trace (GlobalGL.arthurHom 1 d).val = 1 := by
  show (∑ i : Fin 1, GlobalGL.arthurEntry 1 d i i) = 1
  rw [Fin.sum_univ_one]
  simp [GlobalGL.arthurEntry]

theorem trace_unit {n : ℕ} : Matrix.trace (1 : ComplexGL n).val = n := by
  rw [Units.val_one, Matrix.trace_one, Fintype.card_fin]

/-- The character of an `A`-parameter at the identity is its dimension. -/
theorem trace_at_one {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}
    (ψ : ARep nonarchimedean G n) : Matrix.trace (ψ.val ((1,1),1)).val = n := by
  have h : ψ.val ((1,1),1) = 1 := map_one ψ.val
  rw [h, trace_unit]

/-- An irreducible matrix representation whose only constituent is `b` has the
character of `b`. -/
theorem trace_of_constituents {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}
    {τ : G →* ComplexGL n} (simple : (matrixObject τ).IsIrreducible)
    {b : IrreducibleBasis.{u,0} G} (h : matrixConstituents τ = {b}) (w : G) :
    Matrix.trace (τ w).val = traceFunction (representative b) w := by
  unfold matrixConstituents at h
  split at h
  case isFalse => simp at h
  rename_i cont
  let V : ContinuousObjects.{u,0} G := ⟨matrixObject τ, cont⟩
  have he : basisOf V simple = b := by
    simpa only [Multiset.singleton_inj] using (weilConstituents_irreducible V simple).symm.trans h
  obtain ⟨f⟩ := (basisOf_eq_iff V simple b).mp he
  rw [← traceFunction_eq_of_equiv f]
  exact (Matrix.trace_toLin'_eq _).symm

end Trace

namespace MixedKeys
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

/-- The labels on which the block names are constrained: the GL line and the
lines of the original parameter. -/
def Relevant (b : W) : Prop := b = c.X.block ∨ ∃ n, (b,n) ∈ c.X.φ₀

/-- The block `block (b,l,m)` has, at every key and in every coordinates of
its Weil group, the character of `ρ_b ⊠ S_l ⊠ S_m`, where `ρ_b` is the basis
class of the label `b`. -/
def TensorTraces (block : W × ℕ+ × ℕ+ → B.C.Block) : Prop :=
  ∀ b, Relevant c b → ∀ (l m : ℕ+) (x : Key K)
    (e : StarCoordinates c.X.D.factors x.G c.T.base) w (d z : SL₂),
    Matrix.trace ((B.block x.G x.field_eq (block (b,l,m))).val ((w,d),z)).val =
      traceFunction (representative (c.blocks.basis b)) (e.move w) *
        Matrix.trace (GlobalGL.arthurHom l d).val * Matrix.trace (GlobalGL.arthurHom m z).val

variable {c}

omit [DecidableEq W] in
theorem label_mem (j : (B.P c.pres.residual).I) :
    (c.blocks.label j, B.C.arthurDim ((B.P c.pres.residual).block j)) ∈ c.X.φ₀ := by
  rw [c.blocks.blocks]
  exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩

omit [DecidableEq W] in
/-- The character of an inducing block, read from the realization. -/
theorem trace_residual (j : (B.P c.pres.residual).I) w (d z : SL₂) :
    Matrix.trace ((B.block c.pres.residual.G c.pres.residual.field_eq
      ((B.P c.pres.residual).block j)).val ((w,d),z)).val =
      traceFunction (representative (c.blocks.basis (c.blocks.label j))) (c.T.field₀.move w) *
        Matrix.trace (GlobalGL.arthurHom ⟨_, B.C.arthurPos ((B.P c.pres.residual).block j)⟩ z).val := by
  have hw : StarCaseRealization.ModelsWeil (c.blocks.block j).base (c.blocks.block j).φ :=
    ⟨c.blocks.trivialDeligne j, (c.blocks.block j).simple, (c.blocks.block j).singleton⟩
  rw [c.blocks.identifies, trace_tensorFormula (c.blocks.block j).tensor, hw.trace,
    c.blocks.weil j]

omit [DecidableEq W] in
private theorem move_eq {x : Key K} (e : StarCoordinates c.X.D.factors x.G c.T.base)
    {w w'} (h : ground x.G w = ground x.G w') : e.move w = e.move w' :=
  Subtype.ext (by rw [e.agrees, e.agrees, h])

variable {block : W × ℕ+ × ℕ+ → B.C.Block}

omit [DecidableEq W] in
/-- A name of an original line is the block of the inducing presentation. -/
theorem original_of_tensor (cat : BlockTraceCatalog B) (tensor : TensorTraces c block)
    (j : (B.P c.pres.residual).I) :
    block (c.blocks.label j, 1,
      (⟨_, B.C.arthurPos ((B.P c.pres.residual).block j)⟩ : ℕ+)) =
      (B.P c.pres.residual).block j := by
  refine (cat c.pres.residual c.pres.residual _ _).mpr fun w w' hw d z => ?_
  rw [tensor _ (Or.inr ⟨_, label_mem j⟩) 1
      (⟨_, B.C.arthurPos ((B.P c.pres.residual).block j)⟩ : ℕ+) c.pres.residual c.T.field₀ w d z,
    trace_residual j w' d z, move_eq c.T.field₀ hw, trace_arthurHom_one, mul_one]

omit [DecidableEq W] in
/-- A permutation that exchanges the two copies of `SL₂` exchanges the names. -/
theorem swap_of_tensor (cat : BlockTraceCatalog B) (tensor : TensorTraces c block)
    (flip : Equiv.Perm B.C.Block)
    (flips : ∀ a (x : Key K) w (d z : SL₂),
      Matrix.trace ((B.block x.G x.field_eq (flip a)).val ((w,d),z)).val =
        Matrix.trace ((B.block x.G x.field_eq a).val ((w,z),d)).val)
    (b : W) (hb : Relevant c b) (l m : ℕ+) :
    flip (block (b,l,m)) = block (b,m,l) := by
  refine (cat c.pres.residual c.pres.residual _ _).mpr fun w w' hw d z => ?_
  rw [flips, tensor b hb l m _ c.T.field₀ w z d, tensor b hb m l _ c.T.field₀ w' d z,
    move_eq c.T.field₀ hw]
  ring

omit [DecidableEq W] in
/-- Every label of an original block is the label of an inducing block. -/
theorem label_of_mem {b : W} (hb : ∃ n, (b, n) ∈ c.X.φ₀) : ∃ j, c.blocks.label j = b := by
  obtain ⟨n,hm⟩ := hb
  rw [c.blocks.blocks, CoTempered.ofFamily] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j,(Prod.mk.inj hj).1⟩

omit [DecidableEq W] in
/-- The dimension of the basis class of an original label. -/
theorem basis_dim_original (j : (B.P c.pres.residual).I) :
    traceFunction (representative (c.blocks.basis (c.blocks.label j))) 1 =
      c.X.dim (c.blocks.label j) := by
  have h := trace_residual j 1 1 1
  rw [trace_at_one, map_one, map_one, trace_unit] at h
  simp only [PNat.mk_coe, ECR.Catalog.dim, Nat.cast_mul] at h
  rw [c.blocks.dim j]
  have ha : (B.C.arthurDim ((B.P c.pres.residual).block j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (B.C.arthurPos _).ne'
  exact mul_right_cancel₀ ha h.symm

omit [DecidableEq W] in
/-- The dimension of a named block, as a complex number. -/
theorem dim_eq (tensor : TensorTraces c block) (b : W) (hb : Relevant c b) (l m : ℕ+) :
    (B.C.dim (block (b,l,m)) : ℂ) =
      traceFunction (representative (c.blocks.basis b)) 1 * (l : ℕ) * (m : ℕ) := by
  have h := tensor b hb l m c.pres.residual c.T.field₀ 1 1 1
  rw [trace_at_one, map_one, map_one, map_one, trace_unit, trace_unit] at h
  exact h

omit [DecidableEq W] in
/-- The dimension of the basis class of the GL label, read from the GL block. -/
theorem basis_dim_gl (tensor : TensorTraces c block)
    (gl : block (c.X.block,1,c.X.D.factors.b) = c.pres.gl c.T.j) :
    traceFunction (representative (c.blocks.basis c.X.block)) 1 = c.X.dim c.X.block := by
  have h := dim_eq tensor c.X.block (Or.inl rfl) 1 c.X.D.factors.b
  rw [gl, ECR.Catalog.dim, c.T.ldim, c.T.adim, c.X.gl] at h
  rw [c.blocks.dimGL]
  have hb : ((c.X.D.factors.b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.X.D.factors.b.pos.ne'
  refine mul_right_cancel₀ hb ?_
  simp only [PNat.one_coe, Nat.cast_one, Nat.cast_mul, mul_one] at h
  exact h.symm

omit [DecidableEq W] in
/-- The dimension of a named block is the product of the three dimensions. -/
theorem dim_of_tensor (tensor : TensorTraces c block)
    (gl : block (c.X.block,1,c.X.D.factors.b) = c.pres.gl c.T.j)
    (b : W) (hb : Relevant c b) (l m : ℕ+) :
    B.C.dim (block (b,l,m)) = c.X.dim b * l.val * m.val := by
  have h := dim_eq tensor b hb l m
  have hd : traceFunction (representative (c.blocks.basis b)) 1 = c.X.dim b := by
    rcases (hb : b = c.X.block ∨ ∃ n, (b,n) ∈ c.X.φ₀) with rfl | hb
    · exact basis_dim_gl tensor gl
    · obtain ⟨j, rfl⟩ := label_of_mem hb
      exact basis_dim_original j
  rw [hd] at h
  exact_mod_cast h

variable (block) in
/-- Names whose blocks have the characters of the tensor products. The
original lines, the swap and the dimensions follow from the characters; the
remaining fields are inputs. -/
def Names.ofTensor (cat : BlockTraceCatalog B) (tensor : TensorTraces c block)
    (flip : Equiv.Perm B.C.Block)
    (flips : ∀ a (x : Key K) w (d z : SL₂),
      Matrix.trace ((B.block x.G x.field_eq (flip a)).val ((w,d),z)).val =
        Matrix.trace ((B.block x.G x.field_eq a).val ((w,z),d)).val)
    (gl : block (c.X.block,1,c.X.D.factors.b) = c.pres.gl c.T.j)
    (self : B.C.dualConj (block (c.X.block,c.X.D.factors.b,1)) =
      block (c.X.block,c.X.D.factors.b,1))
    (good : ∀ b (l m : ℕ+), allowed c b ((l.val + m.val - 1) % 2) →
      B.C.goodType (B.P c.pres.residual).group (block (b,l,m)))
    (χ : W → B.C.U →* ℂˣ)
    (square : K = none → ∀ z ∈ c.X.φ₀, χ z.1 ^ 2 = 1)
    (det : K = none → ∀ M : MixedReplacement.Blocks W,
      (∀ z ∈ M, allowed c z.1 ((z.2.1.val + z.2.2.val - 1) % 2)) →
      B.C.det (M.map block) = (M.map fun z => χ z.1 ^ (z.2.1.val * z.2.2.val)).prod) :
    Names c where
  block := block
  flip := flip
  original := original_of_tensor cat tensor
  gl := gl
  swap := swap_of_tensor cat tensor flip flips
  dim := dim_of_tensor tensor gl
  self := self
  good := good
  χ := χ
  square := square
  det := det

end MixedKeys

namespace MixedScalar.Coordinates

variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}

/-- Coordinates whose names have the characters of the tensor products: the
catalog characters are those of `TensorTraces`, read at the inducing key of
each pair. -/
def ofTensor (names : MixedKeys.Names c) (tensor : MixedKeys.TensorTraces c names.block)
    (δ : Λ) (size : (S.deg δ).val = c.X.dim C.ρ)
    (pres : (L.table K).Presents c.pres.residual)
    (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors)
    (source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ}) :
    Coordinates L c C :=
  ofBasis names δ size pres infinitesimal source fun P b hb l m w d a =>
    tensor b (Or.inr hb) l m P.p.residual ((c.T.field.atRank P.change.same).atRank P.p.same)
      w d a

/-- `ofTensor` with the size of the cuspidal label derived from `source`: an
irreducible Weil representation with the class of `C.ρ` has degree
`c.X.dim C.ρ`, because `C.ρ` is the label of an inducing block. -/
def ofSource (names : MixedKeys.Names c) (tensor : MixedKeys.TensorTraces c names.block)
    (δ : Λ) (source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ})
    (pres : (L.table K).Presents c.pres.residual)
    (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors) :
    Coordinates L c C :=
  ofTensor (C := C) names tensor δ (by
    obtain ⟨j, hj⟩ := MixedKeys.label_of_mem (c := c) ⟨C.d, C.mem C.d le_rfl C.dt rfl⟩
    have h := trace_of_constituents (c.mark.ordinary.simple δ) source 1
    rw [map_one, trace_unit] at h
    rw [← hj] at h ⊢
    rw [MixedKeys.basis_dim_original j] at h
    exact_mod_cast h) pres infinitesimal source

end MixedScalar.Coordinates
end Langlands.Endoscopy.CoTempered
