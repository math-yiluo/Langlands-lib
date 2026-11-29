import Langlands.BushnellKutzko.MaximalOrderLineIdempotents
import Langlands.BushnellKutzko.CentralizerIdempotentBlocks
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.Assembly
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.Generation
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.LineGeneration

/-! # Line data from a line decomposition

For a simple stratum `[𝔄, n, 0, β]` and a complete family `ε` of orthogonal idempotents of
`𝔅 = 𝔄 ∩ End_{F[β]}(V)`, the block lower unipotent, block Levi and block upper unipotent subgroups
of `ε` give an Iwahori-type factorization of `J¹(β, 𝔄)`, and a simple character `θ ∈ C(𝔄, 0, β)`
is trivial on their unipotent parts in `H¹(β, 𝔄)`. For a line decomposition (projections onto
the lines of an `F[β]`-basis, with matrix units and a uniformizer of `F[β]`), the longest Weyl
element lies in `U(𝔅) ⊆ J(β, 𝔄)`, and every element of `B^×` is `k₁ d k₂` with `k₁, k₂ ∈ U(𝔅)` and
a diagonal element `d` contracting the factorization of `J¹(β, 𝔄)`.
-/

open ValuativeRel

namespace Langlands.BushnellKutzko

open IdempotentBlocks MaximalOrderBetaExtension

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A unit `g` with `g, g⁻¹ ∈ 𝔅` lies in `U(𝔅) = B^× ∩ U(𝔄)`. -/
theorem mem_relativeUnitFiltration_zero_of_mem (L : LatticeChain 𝒪[F] F V) (β : A) {g : G}
    (hg : (g : A) ∈ centralizerLattice L β 0) (hgi : ((g⁻¹ : G) : A) ∈ centralizerLattice L β 0) :
    g ∈ relativeUnitFiltration L β 0 :=
  ⟨commute_of_mem_centralizerLattice hg,
    L.mem_unitFiltration_zero.2 ⟨L.mem_order_iff_mem_endFiltration.2 hg.1,
      L.mem_order_iff_mem_endFiltration.2 hgi.1⟩⟩

section Iwahori

variable (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
  {R : ℕ} {ε : Fin R → Module.End F V} (hε : CompleteOrthogonalIdempotents ε)
  (hεB : ∀ i, ε i ∈ centralizerLattice S.chain S.b 0)

include hr hs hεB in
/-- **Iwahori factorization of `J¹`** for a simple stratum `[𝔄, n, 0, β]` and a complete family
of orthogonal idempotents of `𝔅`: `J¹ = (J¹ ∩ U⁻)(J¹ ∩ M)(J¹ ∩ U)`, with the block Levi subgroup
`M` normalizing `U⁻` and `U`. -/
theorem isIwahoriFactorization_simpleJGroup_one :
    IsIwahoriFactorization (simpleJGroup S.chain S.n S.b q.tail 1) (lowerUnipotent hε)
      (blockLevi ε) (upperUnipotent hε) where
  decomp j hj := by
    obtain ⟨l, hl, m, hm, u, hu, rfl⟩ :=
      simpleJGroup_exists_lower_levi_upper hε S hr hs q hεB le_rfl hj
    exact ⟨l, hl, m, hm, u, hu, rfl⟩
  conj_upper m hm u hu := by
    have h := conj_mem_upperUnipotent hε (inv_mem hm) hu
    rwa [inv_inv] at h
  conj_lower m hm l hl := by
    have h := conj_mem_lowerUnipotent hε (inv_mem hm) hl
    rwa [inv_inv] at h

end Iwahori

section Diagonal

variable (S : Stratum 𝒪[F] F V) {R : ℕ} {ε : Fin R → Module.End F V}
  (hε : CompleteOrthogonalIdempotents ε) {t : (Module.End F V)ˣ}
  (ht : ∀ i, Commute (t : Module.End F V) (ε i))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal unit `∑ i, ε i t ^ a i` lies in `B^×` when `t` and the `ε i` commute with `β`. -/
theorem diagonalUnit_mem_centralizerUnitGroup (hεβ : ∀ i, Commute S.b (ε i))
    (htβ : Commute S.b (t : A)) (a : Fin R → ℤ) :
    diagonalUnit hε ht a ∈ centralizerUnitGroup S.b := by
  change Commute S.b (diagonalUnit hε ht a : A)
  rw [diagonalUnit_val]
  exact Commute.sum_right _ _ _ fun i _ => (hεβ i).mul_right (htβ.units_zpow_right (a i))

end Diagonal

namespace IsLineDecomposition

variable {S : Stratum 𝒪[F] F V} {R : ℕ} {ε : Fin R → Module.End F V}
  {hε : CompleteOrthogonalIdempotents ε} {t : (Module.End F V)ˣ}
  (hL : IsLineDecomposition S hε t)
include hL

theorem commute_b (i : Fin R) : Commute S.b (ε i) :=
  commute_of_mem_centralizerLattice (hL.mem_centralizerLattice i)

theorem commute_b_t : Commute S.b (t : A) :=
  commute_of_mem_centralizerLattice hL.val_mem_centralizerLattice

/-- **A longest Weyl element in `J`.** For a line decomposition `(ε, t)`, some `w₀ ∈ J`
conjugates `U` into `U⁻` and `U⁻` into `U`; the proof takes the longest Weyl element of the
matrix units of the decomposition. -/
theorem exists_longest (q : S.DefiningSequenceChoice) :
    ∃ w₀ ∈ simpleJ S.chain S.n S.b q.tail,
      (∀ u ∈ upperUnipotent hε, w₀ * u * w₀⁻¹ ∈ lowerUnipotent hε) ∧
        ∀ l ∈ lowerUnipotent hε, w₀⁻¹ * l * w₀ ∈ upperUnipotent hε := by
  obtain ⟨e, he, heB, -⟩ := hL.matrixUnits
  have hw : (longest e : A) ∈ centralizerLattice S.chain S.b 0 :=
    Submodule.sum_mem _ fun i _ => heB _ _
  refine ⟨he.longestUnit hε, relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail
    (mem_relativeUnitFiltration_zero_of_mem S.chain S.b hw hw),
    fun u hu => he.longestUnit_conj_mem_lowerUnipotent hε hu,
    fun l hl => he.longestUnit_inv_conj_mem_upperUnipotent hε hl⟩

/-- **Cartan decomposition with contracting diagonal part.** Every `y ∈ B^×` is `k₁ d k₂` with
`k₁, k₂ ∈ U(𝔅) ⊆ J` and `d = ∑ i, ε i t ^ a i ∈ B^×`, `a` antitone, such that conjugation by
`d` maps `J¹ ∩ U` and `J¹ ∩ M` into themselves and conjugation by `d⁻¹` maps `J¹ ∩ U⁻` into
itself. -/
theorem exists_cartan_contracting (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {y : G} (hy : y ∈ centralizerUnitGroup S.b) :
    ∃ a : Fin R → ℤ, Antitone a ∧ ∃ k₁ ∈ simpleJ S.chain S.n S.b q.tail,
      ∃ k₂ ∈ simpleJ S.chain S.n S.b q.tail, y = k₁ * diagonalUnit hε hL.commute a * k₂ ∧
        diagonalUnit hε hL.commute a ∈ centralizerUnitGroup S.b ∧
        IsContracting (simpleJGroup S.chain S.n S.b q.tail 1) (lowerUnipotent hε) (blockLevi ε)
          (upperUnipotent hε) (diagonalUnit hε hL.commute a) := by
  obtain ⟨a, ha, k₁, hk₁, k₂, hk₂, rfl⟩ := hL.cartan y hy
  refine ⟨a, ha, k₁, relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail hk₁, k₂,
    relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail hk₂, rfl,
    diagonalUnit_mem_centralizerUnitGroup S hε hL.commute hL.commute_b hL.commute_b_t a, ?_⟩
  exact
    { upper := fun u hu => simpleJGroup_diagonalUnit_conj_mem_upper S hr hs q hε
        hL.mem_centralizerLattice hL.commute hL.mem_relativeOrderNormalizer
        hL.val_mem_centralizerLattice ha 1 hu
      levi := fun m hm => simpleJGroup_diagonalUnit_conj_mem_levi S hr hs q hε
        hL.mem_centralizerLattice hL.commute hL.mem_relativeOrderNormalizer
        hL.val_mem_centralizerLattice a 1 hm
      lower := fun l hl => simpleJGroup_diagonalUnit_inv_conj_mem_lower S hr hs q hε
        hL.mem_centralizerLattice hL.commute hL.mem_relativeOrderNormalizer
        hL.val_mem_centralizerLattice ha 1 hl }

/-- Conjugation by `d = ∑ i, ε i t ^ a i` (`a` antitone) maps `U(𝔅) ∩ U` into `J ∩ U`. -/
theorem diagonalUnit_conj_mem_simpleJ_upper (hr : S.r = 0) (hs : S.IsSimple)
    (q : S.DefiningSequenceChoice) {a : Fin R → ℤ} (ha : Antitone a) {g : G}
    (hg : g ∈ relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε) :
    diagonalUnit hε hL.commute a * g * (diagonalUnit hε hL.commute a)⁻¹ ∈
      simpleJ S.chain S.n S.b q.tail ⊓ upperUnipotent hε :=
  simpleJGroup_diagonalUnit_conj_mem_upper S hr hs q hε hL.mem_centralizerLattice hL.commute
    hL.mem_relativeOrderNormalizer hL.val_mem_centralizerLattice ha 0
    ⟨relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail hg.1, hg.2⟩

/-- An element of `U(𝔅) ∩ M` commutes with `d = ∑ i, ε i t ^ a i`. -/
theorem diagonalUnit_mul_eq_of_mem_levi (a : Fin R → ℤ) {g : G}
    (hg : g ∈ relativeUnitFiltration S.chain S.b 0 ⊓ blockLevi ε) :
    diagonalUnit hε hL.commute a * g = g * diagonalUnit hε hL.commute a := by
  have hgb : Commute S.b (g : A) := hg.1.1
  have htg : Commute (t : A) (g : A) := hL.commute_centralizer _ hgb
  have hc : Commute (diagonalUnit hε hL.commute a : A) (g : A) := by
    rw [diagonalUnit_val]
    exact Commute.sum_left _ _ _ fun i _ =>
      ((hg.2 i).symm).mul_left (htg.units_zpow_left (a i))
  exact Units.ext hc.eq

/-- There is an exponent `e` prime to the residue characteristic with `g ^ e ∈ J¹` for every
`g ∈ U(𝔅) ∩ M`. (The proof shows `g ^ e - 1 ∈ t 𝔅`, so `g ^ e` lies in `U¹(𝔄)` and in
`𝔅 ≤ 𝔍`.) -/
theorem exists_pow_mem_simpleJGroup_one_of_mem_levi (q : S.DefiningSequenceChoice) :
    ∃ e : ℕ, e.Coprime (ringChar (IsLocalRing.ResidueField 𝒪[F])) ∧
      ∀ g ∈ relativeUnitFiltration S.chain S.b 0 ⊓ blockLevi ε,
        g ^ e ∈ simpleJGroup S.chain S.n S.b q.tail 1 := by
  classical
  obtain ⟨e, he0, hcop, hpow⟩ := hL.corner_pow
  refine ⟨e, hcop, fun g hg => ?_⟩
  obtain ⟨hgB, hgiB⟩ := (mem_relativeUnitFiltration_zero_iff S.chain S.b g).1 hg.1
  have hgε : ∀ k, (g : A) * ε k = ε k * (g : A) := fun k => (hg.2 k).eq
  have hcorner : ∀ k, ε k * (g : A) * ε k = ε k * (g : A) := fun k => by
    rw [mul_assoc, hgε k, ← mul_assoc, (hε.idem k).eq]
  have hz : ∀ k, ∃ z ∈ centralizerLattice S.chain S.b 0,
      ε k * (g : A) ^ e = ε k + (t : A) * z := by
    intro k
    have hinv : ε k * (g : A) * ε k * ((g⁻¹ : G) : A) = ε k := by
      rw [hcorner k, mul_assoc, Units.mul_inv, mul_one]
    obtain ⟨z, hzB, hz⟩ := hpow k _ hgB _ hgiB hinv
    refine ⟨z, hzB, ?_⟩
    rw [← hz, hcorner k, (hg.2 k).symm.mul_pow e]
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0.ne'
    rw [(hε.idem k).pow_succ_eq]
  choose z hzB hz using hz
  have hsum : ((g ^ e : G) : A) - 1 = (t : A) * ∑ k, z k := by
    have h1 : ∑ k, ε k * (g : A) ^ e = ∑ k, (ε k + (t : A) * z k) :=
      Finset.sum_congr rfl fun k _ => hz k
    rw [← Finset.sum_mul, hε.complete, one_mul, Finset.sum_add_distrib, hε.complete,
      ← Finset.mul_sum] at h1
    rw [Units.val_pow_eq_pow_val, h1, add_sub_cancel_left]
  have hzsum : ∑ k, z k ∈ centralizerLattice S.chain S.b 0 := Submodule.sum_mem _ fun k _ => hzB k
  have hmem : ((g ^ e : G) : A) - 1 ∈ S.chain.endFiltration 1 := by
    rw [hsum]
    simpa only [add_zero] using
      S.chain.mul_mem_endFiltration hL.val_mem_centralizerLattice_one.1 hzsum.1
  have hrel : g ^ e ∈ relativeUnitFiltration S.chain S.b 1 :=
    ⟨pow_mem hg.1.1 e, (S.chain.mem_unitFiltration_of_sub_one_iff le_rfl).2 hmem⟩
  apply Subgroup.subset_closure
  refine ⟨hrel.2, ?_⟩
  have hc : ((g ^ e : G) : A) ∈ centralizerLattice S.chain S.b 0 := by
    refine ⟨S.chain.mem_order_iff_mem_endFiltration.1
      (S.chain.unitFiltration_antitone (Nat.zero_le 1) hrel.2).1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h : S.b * ((g ^ e : G) : A) = ((g ^ e : G) : A) * S.b := hrel.1
    change S.b * ((g ^ e : G) : A) - ((g ^ e : G) : A) * S.b = 0
    rw [h, sub_self]
  cases q.tail <;> exact Submodule.mem_sup_left hc

/-- **Generators for `J ∩ d⁻¹ J d`.** For a line decomposition `(ε, t)` of a simple stratum
`[𝔄, n, 0, β]` and `d = ∑ i, ε i t ^ a i` with `a` antitone, the group `J ∩ d⁻¹ J d` lies in the
subgroup generated by `contractingGenerators J¹ J U⁻ M U d p`. -/
theorem intertwiningDomain_le_closure_contractingGenerators_diagonalUnit (hr : S.r = 0)
    (hs : S.IsSimple) (q : S.DefiningSequenceChoice) {a : Fin R → ℤ} (ha : Antitone a) :
    intertwiningDomain (simpleJ S.chain S.n S.b q.tail) (simpleJ S.chain S.n S.b q.tail)
        (diagonalUnit hε hL.commute a) ≤
      Subgroup.closure (contractingGenerators (simpleJGroup S.chain S.n S.b q.tail 1)
        (simpleJ S.chain S.n S.b q.tail) (lowerUnipotent hε) (blockLevi ε) (upperUnipotent hε)
        (diagonalUnit hε hL.commute a) (ringChar (IsLocalRing.ResidueField 𝒪[F]))) := by
  obtain ⟨e, hcop, hpow⟩ := hL.exists_pow_mem_simpleJGroup_one_of_mem_levi q
  exact intertwiningDomain_le_closure_contractingGenerators S hr hs q
    (diagonalUnit_mem_centralizerUnitGroup S hε hL.commute hL.commute_b hL.commute_b_t a)
    (fun g hg => hL.diagonalUnit_conj_mem_simpleJ_upper hr hs q ha hg)
    (fun g hg _ => conj_mem_lowerUnipotent hε (diagonalUnit_mem_blockLevi hε hL.commute a) hg.2)
    (fun g hg => ⟨hL.diagonalUnit_mul_eq_of_mem_levi a hg, e, hcop, hpow g hg⟩)
    (intertwiningDomain_le_closure_of_isLineDecomposition hL ha)

/-- **Line data from a line decomposition.** Let `[𝔄, n, 0, β]` be a simple stratum, `θ ∈
C(𝔄, 0, β)` for an additive character `ψ` as in BK93, and `(ε, t)` a line decomposition. If
`[J : (J ∩ U) J¹]` is prime to `p`, and either the doubling condition `IsUpperDoubling` holds or
`[(J ∩ U) J¹ : J¹] = 2` and `p = 2`, then the block lower unipotent, block Levi and block upper
unipotent subgroups of `ε` form line data for `θ`. -/
theorem lineData (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    {θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψ S.chain S.n S.b q.tail 0)
    (hcop : (((simpleJ S.chain S.n S.b q.tail ⊓ upperUnipotent hε) ⊔
        simpleJGroup S.chain S.n S.b q.tail 1).relIndex
      (simpleJ S.chain S.n S.b q.tail)).Coprime (ringChar (IsLocalRing.ResidueField 𝒪[F])))
    (hdbl : IsUpperDoubling (simpleJGroup S.chain S.n S.b q.tail 1)
        (simpleJ S.chain S.n S.b q.tail) (simpleHGroup S.chain S.n S.b q.tail 1)
        (upperUnipotent hε) θ ∨
      ((simpleJGroup S.chain S.n S.b q.tail 1).relIndex
        ((simpleJ S.chain S.n S.b q.tail ⊓ upperUnipotent hε) ⊔
          simpleJGroup S.chain S.n S.b q.tail 1) = 2 ∧
        ringChar (IsLocalRing.ResidueField 𝒪[F]) = 2)) :
    LineData S q θ (lowerUnipotent hε) (blockLevi ε) (upperUnipotent hε) where
  iwahori := isIwahoriFactorization_simpleJGroup_one S hr hs q hε hL.mem_centralizerLattice
  trivial_lower h hh := simpleCharacter_eq_one_of_mem_lowerUnipotent S hr hs q hψ hθ hε
    hL.mem_centralizerLattice h hh
  trivial_upper h hh := simpleCharacter_eq_one_of_mem_upperUnipotent S hr hs q hψ hθ hε
    hL.mem_centralizerLattice h hh
  cartan y hy := by
    obtain ⟨a, ha, k₁, hk₁, k₂, hk₂, rfl, hdB, hcon⟩ := hL.exists_cartan_contracting hr hs q hy
    exact ⟨k₁, hk₁, k₂, hk₂, _, hdB, rfl, hcon,
      hL.intertwiningDomain_le_closure_contractingGenerators_diagonalUnit hr hs q ha⟩
  coprime := hcop
  longest := hL.exists_longest q
  doubling := hdbl

end IsLineDecomposition

end Langlands.BushnellKutzko
