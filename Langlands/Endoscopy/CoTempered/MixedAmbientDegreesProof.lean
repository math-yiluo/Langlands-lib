import Langlands.Endoscopy.CoTempered.MixedAmbientDegrees
import Langlands.Endoscopy.CoTempered.MixedKeyNames

/-! # Proof of the degrees of the positive keys at `0` and at `s₁` in case (c) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u g r i o w t v k a l

namespace MixedAmbientFamily
namespace Degrees

/-- Two matrix representations with the same nonzero multiset of Jordan–Hölder
constituents have the same degree. -/
theorem dim_eq_of_constituents {G : Type u} [Group G] [TopologicalSpace G] {n n' : ℕ}
    {τ : G →* ComplexGL n} {τ' : G →* ComplexGL n'}
    (h : matrixConstituents τ = matrixConstituents τ') (hne : matrixConstituents τ ≠ 0) :
    n = n' := by
  have cont : (matrixObject τ).IsContinuous := by
    by_contra hc
    apply hne
    unfold matrixConstituents
    split
    · exact absurd ‹_› hc
    · rfl
  have cont' : (matrixObject τ').IsContinuous := by
    by_contra hc
    apply hne
    rw [h]
    unfold matrixConstituents
    split
    · exact absurd ‹_› hc
    · rfl
  let X : ContinuousObjects.{u,0} G := ⟨matrixObject τ, cont⟩
  let X' : ContinuousObjects.{u,0} G := ⟨matrixObject τ', cont'⟩
  have he : weilConstituents X = weilConstituents X' := by
    have h' := h
    unfold matrixConstituents at h'
    split at h'
    · exact h'
    · exact absurd cont ‹_›
  have hco : coefficients X = coefficients X' := by
    ext b
    exact (weilConstituents_count X b).symm.trans
      ((congrArg (fun M => ((M.count b : ℕ) : ℤ)) he).trans (weilConstituents_count X' b))
  have hx : X.val.representation.character 1 = X'.val.representation.character 1 := by
    rw [← weilExactTrace_coefficients 1 X, ← weilExactTrace_coefficients 1 X', hco]
  have ht : Matrix.trace (τ 1).val = Matrix.trace (τ' 1).val := by
    rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq]
    exact hx
  rw [map_one, map_one, Units.val_one, Units.val_one, Matrix.trace_one, Matrix.trace_one,
    Fintype.card_fin, Fintype.card_fin] at ht
  exact_mod_cast ht

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}

omit [DecidableEq W] in
/-- An L-representation whose only Weil constituent is the basis class of a relevant
label `b` has the degree `c.X.dim b`. -/
theorem dim_of_basis {b : W} (hb : MixedKeys.Relevant c b) {h : ℕ}
    (τ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) h)
    (hτ : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) τ) =
      {c.blocks.basis b}) :
    h = c.X.dim b := by
  have hne : matrixConstituents (wdWeil (artinNorm c.X.D.factors.F c.X.D.factors.E) τ) ≠ 0 := by
    rw [hτ]
    exact Multiset.singleton_ne_zero _
  rcases hb with rfl | hb
  · rw [dim_eq_of_constituents (hτ.trans c.blocks.gl.symm) hne, c.blocks.dimGL]
  · obtain ⟨j, rfl⟩ := MixedKeys.label_of_mem hb
    have hs := (c.blocks.block j).singleton
    rw [← c.blocks.weil j] at hs
    rw [dim_eq_of_constituents (hτ.trans hs.symm) hne, c.blocks.dim j]
    rfl

/-- Each ambient block of the replacement has the GL label or a label of the original
parameter. -/
theorem relevant_ambient {C : StarChain c.X.φ₀ c.X.p₀} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {z : W × ℕ+ × ℕ+}
    (hz : z ∈ (MixedShift.replacement c.X C dual hρ hg).ambient) :
    MixedKeys.Relevant c z.1 := by
  have hρmem : (C.ρ, C.d) ∈ c.X.φ₀ := C.mem C.d le_rfl C.dt rfl
  simp only [MixedReplacement.ambient, MixedReplacement.plus, MixedReplacement.minus,
    MixedReplacement.blocks, MixedBlocks.residual, MixedShift.replacement, StarChain.mixed,
    Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map] at hz
  rcases hz with (rfl | (⟨w, hw, rfl⟩ | rfl)) | rfl
  · exact Or.inl rfl
  · obtain ⟨y, hy, rfl⟩ := hw
    rcases hy with hy | hy
    · exact Or.inr ⟨y.2, Multiset.mem_of_le tsub_le_self hy⟩
    · unfold MixedReplacement.lower at hy
      split_ifs at hy
      · rw [Multiset.eq_of_mem_replicate hy]
        exact Or.inr ⟨C.d, hρmem⟩
      · simp at hy
  · exact Or.inr ⟨C.d, hρmem⟩
  · exact Or.inl hg

/-- The total degree of a hatted family is the degree of the ambient blocks. -/
theorem hatted_sum {C : StarChain c.X.φ₀ c.X.p₀} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {N : ℕ} {A : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) N}
    (Y : MixedSplit.Family c.X.D.factors.lift A (swapRep c.X.D.factors.gl))
    (hY : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y) :
    ∑ j, Y.d j =
      MixedReplacement.degree c.X.dim (MixedShift.replacement c.X C dual hρ hg).ambient := by
  obtain ⟨-, -, z, hz, hτ⟩ := hY
  have hd : ∀ j, Y.d j = c.X.dim (z j).1 * (z j).2.1.val * (z j).2.2.val := by
    intro j
    obtain ⟨h, τ, -, hc, e, -, -⟩ := hτ j
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hmem : z j ∈ (MixedShift.replacement c.X C dual hρ hg).ambient := by
      rw [← hz]
      exact Multiset.mem_map_of_mem z (Finset.mem_univ_val j)
    rw [← hcard, dim_of_basis (relevant_ambient hmem) τ hc]
  rw [Finset.sum_congr rfl (fun j _ => hd j), MixedReplacement.degree, ← hz, Multiset.map_map]
  rfl

/-- The degree of the key `P.x` is the degree of the ambient blocks. -/
theorem degree_x {C : StarChain c.X.φ₀ c.X.p₀} {dual : W → W}
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {I : MixedKeys.Names c}
    (P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)) :
    P.x.G.degree =
      MixedReplacement.degree c.X.dim (MixedShift.replacement c.X C dual hρ hg).ambient := by
  rw [← B.degree P.x, P.ambient, ECR.Catalog.dimension, Multiset.map_map,
    MixedReplacement.swap, Multiset.map_map, MixedReplacement.degree]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  simp only [Function.comp_apply]
  rw [I.dim z.1 (relevant_ambient hz) z.2.2 z.2.1]
  ring

/-- The degree of the positive key at `s` is the dimension of the positive side. -/
theorem pos_degree (x : Key K) (s : A (B.P x).I) :
    (J.choice x s).pos.key.G.degree = B.C.dimension ((B.P x).plus s) := by
  rw [← B.degree, (J.choice x s).pos.eq, (J.choice x s).pos.factor.twisted,
    ECR.Catalog.dimension, ECR.Catalog.dimension, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  exact B.twist_dim _ (J.choice x s).pos.factor.isCharacter b

/-- The positive and negative sides at `s` together have the degree of the key. -/
theorem dimension_plus_add_minus (x : Key K) (s : A (B.P x).I) :
    B.C.dimension ((B.P x).plus s) + B.C.dimension ((B.P x).minus s) = x.G.degree := by
  rw [← B.degree x]
  have hsplit : Finset.univ.val.map (B.P x).block =
      (Finset.univ.filter fun j => s j = 0).val.map (B.P x).block +
        (Finset.univ.filter fun j => s j ≠ 0).val.map (B.P x).block := by
    rw [Finset.filter_val, Finset.filter_val, ← Multiset.map_add, Multiset.filter_add_not]
  simp only [ECR.Parameter.plus, ECR.Parameter.minus, ECR.Parameter.blocks, ECR.Catalog.expand,
    ECR.Catalog.dimension, hsplit, Multiset.map_add, Multiset.sum_add]
  ring

/-- The positive key at `0` has the degree of the key. -/
theorem pos_degree_zero (x : Key K) : (J.choice x 0).pos.key.G.degree = x.G.degree := by
  have hm := dimension_plus_add_minus x (0 : A (B.P x).I)
  have h0 : (B.P x).minus 0 = 0 := by simp [ECR.Parameter.minus]
  simp only [h0, ECR.Catalog.dimension, Multiset.map_zero, Multiset.sum_zero, add_zero] at hm
  rw [pos_degree]
  exact hm

/-- A negative block at the flip of a presentation is one of its GL blocks. -/
theorem mem_minus_component {x : Key K} (p : B.Presentation x) {b : B.C.Block}
    (hb : b ∈ (B.P x).minus (p.component p.flipAll)) : ∃ j, p.gl j = b := by
  simp only [ECR.Parameter.minus, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  by_contra hne
  rw [not_exists] at hne
  apply hi
  simp only [PacketTable.Presentation.component, PacketTable.Presentation.flipAll, map_zero,
    zero_add, one_smul, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only [e]
  rw [ite_eq_right_iff]
  intro h
  exact (hne j.val (by rw [h, p.inserts])).elim

omit [DecidableEq W] in
/-- The GL block of the case has the dimension of the GL member of the hatted family. -/
theorem dim_gl : B.C.dim (c.pres.gl c.T.j) =
    c.X.D.factors.h.val * c.X.D.factors.a.val * c.X.D.factors.b.val := by
  rw [ECR.Catalog.dim, c.T.ldim, c.T.adim, c.X.gl]

end Degrees

open Degrees in
/-- The positive key at `0` has the degree of the full hatted family. When the negative
side at the flip is a singleton, the positive key there has the degree of the family
with its last GL member omitted. -/
theorem hattedDegrees : HattedDegreesStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ K B J Λ S R W _ ok c C dual hρ hg I P b hb N A Y hY
  have hsum := hatted_sum Y hY
  have hx := degree_x P
  refine ⟨?_, ?_⟩
  · rw [pos_degree_zero, hsum, hx]
  · have hm := dimension_plus_add_minus P.x (P.p.component P.p.flipAll)
    obtain ⟨j, hj⟩ := mem_minus_component P.p (hb ▸ Multiset.mem_singleton_self b)
    rw [P.gl j] at hj
    have hlast := Fin.sum_univ_castSucc Y.d
    have hdim : B.C.dimension ((B.P P.x).minus (P.p.component P.p.flipAll)) =
        Y.d (Fin.last Y.m) := by
      rw [hb, ECR.Catalog.dimension, Multiset.map_singleton, Multiset.sum_singleton, ← hj,
        dim_gl, Y.glDim]
    rw [pos_degree]
    omega

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
