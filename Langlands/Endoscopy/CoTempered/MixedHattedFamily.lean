import Langlands.Endoscopy.CoTempered.MixedHattedMembers

/-! # The hatted auxiliary family of case (c) and its diagonal weight strings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne MixedReplacement
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k

namespace MixedHattedFamily
open MixedHattedMembers

/-- The image of an enumeration as a sum of singletons. -/
theorem map_univ_eq_sum {α : Type*} {N : ℕ} (f : Fin N → α) :
    Finset.univ.val.map f = ∑ j, ({f j} : Multiset α) := by
  rw [Finset.sum_eq_multiset_sum]
  conv_lhs => rw [← Multiset.sum_map_singleton (Finset.univ.val.map f)]
  rw [Multiset.map_map]
  rfl

/-- Every multiset is the image of an enumeration. -/
theorem exists_enum {α : Type*} (S : Multiset α) :
    ∃ (N : ℕ) (e : Fin N → α), Finset.univ.val.map e = S :=
  ⟨S.toList.length, S.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

/-- A multiset in the range of `g` is the image under `g` of an enumeration. -/
theorem exists_enum_of_range {ι α : Type*} (g : ι → α) (S : Multiset α)
    (h : ∀ z ∈ S, ∃ j, g j = z) :
    ∃ (N : ℕ) (f : Fin N → ι), Finset.univ.val.map (fun j => g (f j)) = S := by
  obtain ⟨N, e, he⟩ := exists_enum S
  have hm : ∀ j, e j ∈ S := fun j => by
    rw [← he]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  refine ⟨N, fun j => (h (e j) (hm j)).choose, ?_⟩
  rw [← he]
  exact Multiset.map_congr rfl fun j _ => (h (e j) (hm j)).choose_spec

/-- A matrix representation with a single constituent has positive dimension. -/
theorem pos_of_constituents {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    {ρ : G →* ComplexGL N} {b : IrreducibleBasis.{_,0} G} (h : matrixConstituents ρ = {b}) :
    0 < N := by
  have hc := continuous_of_constituents h
  have hw : weilConstituents ⟨matrixObject ρ, hc⟩ = {b} := (dite_eq_left hc).symm.trans h
  have hn := congrArg Multiset.card hw
  rw [weilConstituents_eq_sum (G := G) ⟨matrixObject ρ, hc⟩, Multiset.card_sum] at hn
  simp only [Multiset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hn
  have hl := repLength_eq_of_hasSimpleFactors _
    (ExactCoefficients.series_hasSimpleFactors ⟨matrixObject ρ, hc⟩)
  rw [hn] at hl
  have hV := repLength_pos_iff.mp (lt_of_lt_of_eq (by norm_num) hl.symm)
  by_contra hN
  obtain rfl : N = 0 := by omega
  exact (not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin 0 → ℂ))) hV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Swapping a tensor block whose first factor is trivial on the Deligne `SL₂` gives a
tempered A-parameter. -/
theorem temperedA_swap {m n : ℕ+} (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (ψ : ARep nonarchimedean (weilSubgroup F E) ((m : ℕ) * n))
    (h : GlobalGL.TensorFormula m n φ ψ.val) (hφ : ∀ y : SL₂, φ.val (1, y) = 1) :
    TemperedA (swapRep ψ) := by
  intro y
  apply Units.ext
  ext q q'
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨j, s'⟩, rfl⟩ := finProdFinEquiv.surjective q'
  change (ψ.val ((1, y), 1)).val (finProdFinEquiv (i, s)) (finProdFinEquiv (j, s')) = _
  rw [h, hφ, ← GlobalGL.arthurHom_apply, map_one, Units.val_one, Units.val_one, Units.val_one,
    Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A Weil model of the class `b`, trivial on the Deligne `SL₂`, whose Weil–Deligne
restriction has the parity of a block of Arthur length `l` for the sign `ε`. -/
def Good (lift : Option (QuadraticWeilLift F E)) (b : IrreducibleBasis.{u,0} (weilSubgroup F E))
    (ε : ℂ) (l : ℕ) : Prop :=
  ∃ (h : ℕ) (τ : LRep nonarchimedean (weilSubgroup F E) h), (∀ y : SL₂, τ.val (1, y) = 1) ∧
    matrixConstituents (wdWeil (artinNorm F E) τ) = {b} ∧
    HasParity (MainDiagram.weilAction lift) (wdWeil (artinNorm F E) τ) (ε * (-1) ^ (l - 1))

end MixedHattedFamily

open MixedHattedMembers MixedHattedFamily in
/-- The hatted family of conclusion 4 of `MixedHattedStatement`: the swapped GL block, the
swapped blocks of the realization over the tempered part of `σ₀'`, the mixed block `A`
and the swapped GL block again, with its decomposition into diagonal weight strings. -/
theorem MixedHattedFamily.exists_family {W : Type w} [DecidableEq W]
    (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) (hC : C.CaseC)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {T : StarKeyData X.D B p} (R : StarCaseRealization X T) (ε : ℂ)
    (hb : ∀ j, HasParity X.D.factors.action (R.block j).A.val ε)
    (hgl : HasParity X.D.factors.action X.D.factors.gl.val ε)
    {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) (m b))
    (hρ : ∀ b (y : SL₂), (ρ b).val (1, y) = 1)
    (hc : matrixConstituents (wdWeil (artinNorm X.D.factors.F X.D.factors.E) (ρ C.ρ)) =
      {R.basis C.ρ})
    {n : ℕ} (A : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2))
    (dual : W → W) (hρd : dual C.ρ = C.ρ) (hg : dual X.block = X.block) :
    ∃ (Y : MixedSplit.Family X.D.factors.lift A (swapRep X.D.factors.gl))
      (z : Fin (Y.m + 1) → W × ℕ+ × ℕ+),
      Nonempty (MixedRank.Diagonal X.D.factors.lift Y.X
        (MixedShift.replacement X C dual hρd hg).blocks) ∧
      Finset.univ.val.map z = (MixedShift.replacement X C dual hρd hg).ambient ∧
      (∀ j, 0 < Y.d j) ∧
      ∀ j, ∃ (h : ℕ) (τ : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) h),
        (∀ y : SL₂, τ.val (1, y) = 1) ∧
        matrixConstituents (wdWeil (artinNorm X.D.factors.F X.D.factors.E) τ) =
          {R.basis (z j).1} ∧
        SimConj (fun t => ((Y.X j).val t).val) (arthurBlock τ (z j).2.1 (z j).2.2) := by
  have hd := C.hd
  set Rp := MixedShift.replacement X C dual hρd hg with hRp
  let ad : (B.P p.residual).I → ℕ := fun j => B.C.arthurDim ((B.P p.residual).block j)
  let gI : (B.P p.residual).I → W × ℕ := fun j => (R.label j, ad j)
  have hφ : X.φ₀ = Finset.univ.val.map gI := R.blocks
  -- Weil models with parities
  have good_block : ∀ j, Good X.D.factors.lift (R.basis (R.label j)) ε (ad j) := fun j =>
    ⟨_, (R.block j).φ, R.trivialDeligne j, by rw [R.weil]; exact (R.block j).singleton,
      weil_parity _ (R.block j).tensor (R.trivialDeligne j) (hb j)⟩
  have good_mem : ∀ z ∈ X.φ₀, Good X.D.factors.lift (R.basis z.1) ε z.2 := by
    intro z hz
    rw [hφ] at hz
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hz
    exact good_block j
  have good_gl : Good X.D.factors.lift (R.basis X.block) ε X.D.factors.b :=
    ⟨_, X.D.factors.δ, delta_trivial _ X.gl, constituents_delta _ X.gl R.gl,
      weil_parity (m := X.D.factors.h * X.D.factors.a) _ X.D.factors.arthur
        (delta_trivial _ X.gl) hgl⟩
  have hmem_d : (C.ρ, C.d) ∈ X.φ₀ := C.mem C.d le_rfl C.dt rfl
  have hmem_l : 2 < C.d → (C.ρ, C.d - 2) ∈ X.φ₀ := fun h2 =>
    Or.resolve_left hC.1 (by omega)
  -- the mixed block
  have hd1 : (((C.d - 1).toPNat' : ℕ+) : ℕ) = C.d - 1 := by
    rw [Nat.toPNat'_coe]
    simp only [show 0 < C.d - 1 by omega, ↓reduceIte]
  have hp_mixed : HasParity (MainDiagram.weilAction X.D.factors.lift)
      (wdWeil (artinNorm X.D.factors.F X.D.factors.E) (ρ C.ρ)) (ε * (-1) ^ (C.d - 1)) := by
    obtain ⟨_, τ, -, hτc, hτp⟩ := good_mem _ hmem_d
    obtain ⟨e⟩ := equiv_of_constituents hc hτc
    exact HasParity.pull e hτp
  have hpar_mixed : HasParity (((MainDiagram.weilAction X.D.factors.lift).prodTrivial SL₂).prodTrivial
      SL₂) A.val ε := by
    have h := hasParity_arthurBlock (MainDiagram.weilAction X.D.factors.lift) (ρ C.ρ) (hρ C.ρ)
      hp_mixed (C.d - 1).toPNat' 2 A hA
    obtain ⟨d', hd'⟩ : ∃ d', C.d = d' + 2 := ⟨C.d - 2, by omega⟩
    have hs : ε * (-1) ^ (C.d - 1) * ((-1) ^ (((C.d - 1).toPNat' : ℕ) - 1) *
        (-1) ^ (((2 : ℕ+) : ℕ) - 1)) = ε := by
      rw [hd1, hd', show d' + 2 - 1 = d' + 1 by omega, show d' + 1 - 1 = d' by omega,
        PNat.val_ofNat, show 2 - 1 = 1 by rfl, mul_assoc, ← pow_add, ← pow_add,
        Even.neg_one_pow ⟨d' + 1, by ring⟩, mul_one]
    rw [hs] at h
    exact h
  have hn : 0 < n := by
    obtain ⟨e, -, -⟩ := hA
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    rw [← h1]
    exact Nat.mul_pos (Nat.mul_pos (pos_of_constituents hc) (PNat.pos _)) (PNat.pos _)
  -- the tempered part of `σ₀'`
  let L : Multiset (W × ℕ) := X.φ₀ - Rp.removed + Rp.lower
  have hL : ∀ z ∈ L, z ∈ X.φ₀ := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hz | hz
    · exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hz
    · change z ∈ (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ, C.d - 2) else 0) at hz
      split_ifs at hz with h2
      · rw [Multiset.eq_of_mem_replicate hz]
        exact hmem_l h2
      · simp at hz
  have hLpos : ∀ z ∈ L, 0 < z.2 := fun z hz => R.length_pos (hL z hz)
  obtain ⟨N, f, hf⟩ := exists_enum_of_range gI L (fun z hz => by
    have h := hL z hz
    rw [hφ] at h
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp h
    exact ⟨j, hj⟩)
  have hbase : natBlocks Rp.blocks.base = L := by
    change (L.map fun z => (z.1, z.2.toPNat')).map (fun z => (z.1, z.2.val)) = L
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id' L)
    refine Prod.ext rfl ?_
    change ((z.2.toPNat' : ℕ+) : ℕ) = z.2
    rw [Nat.toPNat'_coe]
    simp only [hLpos z hz, ↓reduceIte]
  -- the diagonal blocks
  have hS : natBlocks (Rp.blocks.extend Rp.blocks.diagonal) =
      {(X.block, (X.D.factors.b : ℕ))} + (L + {(C.ρ, C.d)} +
        (if 2 < C.d then {(C.ρ, C.d - 2)} else 0)) + {(X.block, (X.D.factors.b : ℕ))} := by
    have hb' : Rp.blocks.base.map (fun z => (z.1, z.2.val)) = L := hbase
    change natBlocks ({(X.block, X.D.factors.b)} + (Rp.blocks.base +
      {(C.ρ, (⟨C.d - 2 + 2, by omega⟩ : ℕ+))} + (if h : 0 < C.d - 2 then
        ({(C.ρ, ⟨C.d - 2, h⟩)} : TemperedBlockMultiset W) else 0)) +
      {(dual X.block, X.D.factors.b)}) = _
    unfold natBlocks
    simp only [Multiset.map_add]
    rw [hb', hg]
    by_cases h2 : 2 < C.d
    · simp only [show 0 < C.d - 2 by omega, h2, ↓reduceDIte, ↓reduceIte, Multiset.map_singleton,
        PNat.mk_coe, show C.d - 2 + 2 = C.d by omega]
      rfl
    · simp only [show ¬ 0 < C.d - 2 by omega, h2, ↓reduceDIte, ↓reduceIte, Multiset.map_singleton,
        Multiset.map_zero, show C.d - 2 + 2 = C.d by omega]
      rfl
  have hSmem : ∀ z ∈ natBlocks (Rp.blocks.extend Rp.blocks.diagonal),
      Good X.D.factors.lift (R.basis z.1) ε z.2 ∧ 0 < z.2 := by
    intro z hz
    rw [hS] at hz
    simp only [Multiset.mem_add] at hz
    have key : z = (X.block, (X.D.factors.b : ℕ)) ∨ z ∈ X.φ₀ := by
      rcases hz with ((h | (h | h) | h) | h)
      · exact Or.inl (Multiset.mem_singleton.mp h)
      · exact Or.inr (hL z h)
      · rw [Multiset.mem_singleton.mp h]
        exact Or.inr hmem_d
      · split_ifs at h with h2
        · rw [Multiset.mem_singleton.mp h]
          exact Or.inr (hmem_l h2)
        · simp at h
      · exact Or.inl (Multiset.mem_singleton.mp h)
    rcases key with rfl | h
    · exact ⟨good_gl, X.D.factors.b.pos⟩
    · exact ⟨good_mem z h, R.length_pos h⟩
  -- classes of the members
  let wc : W × ℕ → Multiset (IrreducibleBasis.{u,0} (weilSubgroup X.D.factors.F X.D.factors.E)) :=
    fun z => weightClasses (R.basis z.1) z.2
  have cls_gl : infinitesimalClasses (aClassOf (swapRep X.D.factors.gl)) =
      wc (X.block, X.D.factors.b) := by
    rw [show aClassOf (swapRep X.D.factors.gl) = swapClass (aClassOf X.D.factors.gl) from rfl,
      infinitesimalClasses_swap]
    change matrixConstituents (diagonalWeil X.D.factors.gl (artinNorm X.D.factors.F X.D.factors.E)) = _
    refine (diagonalWeil_tensor (m := X.D.factors.h * X.D.factors.a) (n := X.D.factors.b)
      (artinNorm _ _) X.D.factors.δ X.D.factors.gl X.D.factors.arthur).trans ?_
    have hδ : matrixConstituents (wdWeil (N := ((X.D.factors.h * X.D.factors.a : ℕ+) : ℕ))
        (artinNorm X.D.factors.F X.D.factors.E) X.D.factors.δ) = {R.basis X.block} :=
      constituents_delta _ X.gl R.gl
    rw [hδ]
    simp only [Multiset.map_singleton]
    rfl
  have cls_block : ∀ j, infinitesimalClasses (aClassOf (swapRep (R.block j).A)) = wc (gI j) := by
    intro j
    rw [show aClassOf (swapRep (R.block j).A) = swapClass (aClassOf (R.block j).A) from rfl,
      infinitesimalClasses_swap, (R.block j).weights, ← R.weil]
    rfl
  have cls_mixed : infinitesimalClasses (aClassOf A) = wc (C.ρ, C.d) + wc (C.ρ, C.d - 2) := by
    rw [mixed_classes (ρ C.ρ) (hρ C.ρ) hc _ A hA, hd1, show C.d - 1 + 1 = C.d by omega,
      show C.d - 1 - 1 = C.d - 2 by omega]
  -- the family
  let Sg := Σ l, ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) l
  let qg : Sg × (W × ℕ+ × ℕ+) := (⟨_, swapRep X.D.factors.gl⟩, (X.block, X.D.factors.b, 1))
  let qb : Fin N → Sg × (W × ℕ+ × ℕ+) := fun i =>
    (⟨_, swapRep (R.block (f i)).A⟩, (R.label (f i), ⟨ad (f i), B.C.arthurPos _⟩, 1))
  let qm : Sg × (W × ℕ+ × ℕ+) := (⟨n, A⟩, (C.ρ, (C.d - 1).toPNat', 2))
  let Q : Fin (N + 1 + 1 + 1) → Sg × (W × ℕ+ × ℕ+) :=
    Fin.cons qg (Fin.snoc (Fin.snoc qb qm : Fin (N + 1) → _) qg : Fin (N + 1 + 1) → _)
  have hQ0 : Q 0 = qg := rfl
  have hQlast : Q (Fin.last (N + 1 + 1)) = qg := by
    show (Fin.cons qg (Fin.snoc (Fin.snoc qb qm : Fin (N + 1) → _) qg : Fin (N + 1 + 1) → _) :
      Fin (N + 1 + 1 + 1) → Sg × (W × ℕ+ × ℕ+)) (Fin.last (N + 1)).succ = qg
    rw [Fin.cons_succ, Fin.snoc_last]
  have hQk : Q (Fin.last (N + 1)).castSucc = qm := by
    rw [show (Fin.last (N + 1)).castSucc = ((Fin.last N).castSucc).succ from Fin.ext rfl]
    simp only [Q, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  have hQb : ∀ i, Q ((i.castSucc).castSucc).succ = qb i := fun i => by
    simp only [Q, Fin.cons_succ, Fin.snoc_castSucc]
  have hQcases : ∀ j, j = (Fin.last (N + 1)).castSucc ∨ Q j = qg ∨ ∃ i, Q j = qb i := by
    intro j
    refine Fin.cases (Or.inr (Or.inl hQ0)) (fun j => ?_) j
    refine Fin.lastCases (Or.inr (Or.inl (by rw [Fin.succ_last]; exact hQlast))) (fun j => ?_) j
    exact Fin.lastCases (Or.inl (Fin.ext rfl)) (fun i => Or.inr (Or.inr ⟨i, hQb i⟩)) j
  have hpos : ∀ j, 0 < (Q j).1.1 := by
    intro j
    rcases hQcases j with rfl | h | ⟨i, h⟩
    · rw [hQk]
      exact hn
    · rw [h]
      exact Nat.mul_pos (Nat.mul_pos X.D.factors.h.pos X.D.factors.a.pos) X.D.factors.b.pos
    · rw [h]
      exact Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
  have hpar : ∀ j, HasParity (((MainDiagram.weilAction X.D.factors.lift).prodTrivial
      SL₂).prodTrivial SL₂) ((Q j).1.2).val ε := by
    intro j
    rcases hQcases j with rfl | h | ⟨i, h⟩
    · rw [hQk]
      exact hpar_mixed
    · rw [h]
      exact hasParity_swap _ hgl
    · rw [h]
      exact hasParity_swap _ (hb (f i))
  have htemp : ∀ j, j ≠ (Fin.last (N + 1)).castSucc → TemperedA (Q j).1.2 := by
    intro j hj
    rcases hQcases j with rfl | h | ⟨i, h⟩
    · exact absurd rfl hj
    · rw [h]
      exact temperedA_swap (m := X.D.factors.h * X.D.factors.a) _ _ X.D.factors.arthur
        (delta_trivial _ X.gl)
    · rw [h]
      exact temperedA_swap _ _ (R.block (f i)).tensor (R.trivialDeligne (f i))
  have hzp : ∀ j, ∃ (h : ℕ) (τ : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) h),
      (∀ y : SL₂, τ.val (1, y) = 1) ∧
      matrixConstituents (wdWeil (artinNorm X.D.factors.F X.D.factors.E) τ) =
        {R.basis (Q j).2.1} ∧
      SimConj (fun t => (((Q j).1.2).val t).val) (arthurBlock τ (Q j).2.2.1 (Q j).2.2.2) := by
    intro j
    rcases hQcases j with rfl | h | ⟨i, h⟩
    · rw [hQk]
      exact ⟨_, ρ C.ρ, hρ C.ρ, hc, hA⟩
    · rw [h]
      exact ⟨_, X.D.factors.δ, delta_trivial _ X.gl, constituents_delta _ X.gl R.gl,
        simConj_swap_gl _ X.gl⟩
    · rw [h]
      exact ⟨_, (R.block (f i)).φ, R.trivialDeligne (f i),
        by rw [R.weil]; exact (R.block (f i)).singleton,
        simConj_swap_tensor _ _ (R.block (f i)).tensor (R.trivialDeligne (f i))⟩
  let Y : MixedSplit.Family X.D.factors.lift A (swapRep X.D.factors.gl) :=
    { base := X.D.factors.base
      m := N + 1 + 1
      d := fun j => (Q j).1.1
      X := fun j => (Q j).1.2
      k := Fin.last (N + 1)
      mixedDim := by
        show (Q (Fin.last (N + 1)).castSucc).1.1 = n
        rw [hQk]
      mixed := by
        show HEq (Q (Fin.last (N + 1)).castSucc).1.2 A
        rw [hQk]
      glDim := by
        show (Q (Fin.last (N + 1 + 1))).1.1 = _
        rw [hQlast]
      gl := by
        show HEq (Q (Fin.last (N + 1 + 1))).1.2 (swapRep X.D.factors.gl)
        rw [hQlast]
      ε := ε
      parity := fun j => (hasParity_action_iff _ _ ε).mp (hpar j)
      temp := htemp }
  -- the weight strings
  obtain ⟨t', e, he⟩ := exists_enum (natBlocks (Rp.blocks.extend Rp.blocks.diagonal))
  have hem : ∀ j, e j ∈ natBlocks (Rp.blocks.extend Rp.blocks.diagonal) := fun j => by
    rw [← he]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  have fixed : ∀ j, MixedRank.dual X.D.factors.lift (R.basis (e j).1) = R.basis (e j).1 :=
    fun j => by
      obtain ⟨⟨_, τ, -, hτc, hτp⟩, -⟩ := hSmem _ (hem j)
      exact dual_fixed _ hτc hτp
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i = (X.block, (X.D.factors.b : ℕ)) := by
    have hmem : (X.block, (X.D.factors.b : ℕ)) ∈ natBlocks (Rp.blocks.extend Rp.blocks.diagonal) := by
      rw [hS]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    rw [← he] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    exact ⟨i, hi⟩
  have hsum_e : ∑ j, wc (e j) = ((natBlocks (Rp.blocks.extend Rp.blocks.diagonal)).map wc).sum := by
    rw [← he, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have hsum_f : ∑ i, wc (gI (f i)) = (L.map wc).sum := by
    rw [← hf, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have hw0 : wc (C.ρ, C.d - 2) = if 2 < C.d then wc (C.ρ, C.d - 2) else 0 := by
    split_ifs with h2
    · rfl
    · rw [show C.d - 2 = 0 by omega]
      simp [wc, weightClasses]
  have hpn : (C.d - 1).toPNat' = ⟨C.d - 2 + 1, by omega⟩ := PNat.eq (by
    rw [hd1, PNat.mk_coe]
    omega)
  have hbase_z : ∑ i, ({(qb i).2} : Multiset (W × ℕ+ × ℕ+)) =
      Rp.blocks.base.map (fun z => (z.1, z.2, 1)) := by
    rw [← map_univ_eq_sum]
    change _ = (L.map fun z => (z.1, z.2.toPNat')).map (fun z => (z.1, z.2, 1))
    rw [← hf, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    refine Prod.ext rfl (Prod.ext (PNat.eq ?_) rfl)
    change ad (f i) = ((ad (f i)).toPNat' : ℕ)
    rw [Nat.toPNat'_coe]
    simp only [show 0 < ad (f i) from B.C.arthurPos _, ↓reduceIte]
  have hkk : (Fin.last N).castSucc.succ = (Fin.last (N + 1)).castSucc := Fin.ext rfl
  have c0 : infinitesimalClasses (aClassOf (Q 0).1.2) = wc (X.block, X.D.factors.b) := by
    rw [hQ0]
    exact cls_gl
  have cb : ∀ i, infinitesimalClasses (aClassOf (Q i.castSucc.castSucc.succ).1.2) =
      wc (gI (f i)) := fun i => by
    rw [hQb i]
    exact cls_block (f i)
  have cm : infinitesimalClasses (aClassOf (Q (Fin.last N).castSucc.succ).1.2) =
      wc (C.ρ, C.d) + wc (C.ρ, C.d - 2) := by
    rw [hkk, hQk]
    exact cls_mixed
  have cl : infinitesimalClasses (aClassOf (Q (Fin.last (N + 1)).succ).1.2) =
      wc (X.block, X.D.factors.b) := by
    rw [Fin.succ_last, hQlast]
    exact cls_gl
  refine ⟨Y, fun j => (Q j).2, ⟨{
      basis := R.basis
      t := t'
      ρ := fun j => (e j).1
      a := fun j => (e j).2
      strings := fun j => weightString X.D.factors.lift (R.basis (e j).1) (fixed j) (e j).2
      fixed := fixed
      middle := fun j hj => weightString_middle _ _ (fixed j) _ hj
      parity := fun j j' hjj' => by
        obtain ⟨⟨_, τ, -, hτc, hτp⟩, hpj⟩ := hSmem _ (hem j)
        obtain ⟨⟨_, τ', -, hτc', hτp'⟩, hpj'⟩ := hSmem _ (hem j')
        have hjj : (e j).1 = (e j').1 := hjj'
        rw [hjj] at hτc
        exact even_iff_of_parity hτc hτc' hpj hpj' hτp hτp'
      blocks := by
        show Finset.univ.val.map (fun j => ((e j).1, (e j).2)) = _
        exact he
      total := by
        refine Eq.trans ?_ hsum_e.symm
        show ∑ j, infinitesimalClasses (aClassOf (Q j).1.2) = _
        rw [hS, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, c0, cm, cl]
        simp only [cb, hsum_f, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
          Multiset.sum_singleton]
        rw [hw0]
        split_ifs <;> simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
          Multiset.sum_singleton] <;> abel
      i := i₀
      gl := by
        show ((e i₀).1, (e i₀).2) = (X.block, (X.D.factors.b : ℕ))
        rw [hi₀]
      minus := by
        show infinitesimalClasses (aClassOf (Q (Fin.last (N + 1 + 1))).1.2) = _
        rw [hQlast]
        exact cls_gl.trans (by rw [weightString_classes, hi₀]) }⟩, ?_, hpos, hzp⟩
  -- the ambient parameter
  show Finset.univ.val.map (fun j => (Q j).2) = _
  rw [map_univ_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hQ0,
    hkk, hQk, Fin.succ_last, hQlast]
  simp only [hQb]
  rw [hbase_z]
  change _ = ({(X.block, X.D.factors.b, 1)} + (Rp.blocks.base.map (fun z => (z.1, z.2, 1)) +
    {(C.ρ, (⟨C.d - 2 + 1, by omega⟩ : ℕ+), 2)})) + {(dual X.block, X.D.factors.b, 1)}
  simp only [qg, qm, hpn, hg]
  abel

end Langlands.Endoscopy.CoTempered
