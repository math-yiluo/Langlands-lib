import Langlands.BushnellKutzko.IdempotentBlockFactorization
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SimpleCharacterBlockTriviality
import Langlands.BushnellKutzko.CentralizerDoubleCoset

/-! # Block subgroups of `J` and `H` for idempotents of `𝔅`

Let `[𝔄, n, 0, β]` be a simple stratum and let `ε` be a complete family of orthogonal
idempotents of `𝔅 = 𝔄 ∩ End_{F[β]}(V)`. This module proves:

* the Iwahori factorizations `J^k = (J^k ∩ U)(J^k ∩ M)(J^k ∩ U⁻)` and
  `J^k = (J^k ∩ U⁻)(J^k ∩ M)(J^k ∩ U)` for `k ≥ 1`, and the same for `H^k`, where `U`, `M`, `U⁻`
  are the block upper unipotent, block Levi and block lower unipotent subgroups of `ε`;
* a simple character `θ ∈ C(𝔄, 0, β)` is trivial on `H¹ ∩ U` and on `H¹ ∩ U⁻`;
* for a unit `t ∈ 𝔅` normalizing `𝔅` and commuting with every `ε i`, and an antitone exponent
  tuple `a`, conjugation by `d = ∑ i, ε i t ^ a i` maps `J^k ∩ U` and `J^k ∩ M` into themselves
  and conjugation by `d⁻¹` maps `J^k ∩ U⁻` into itself, for every `k ≥ 0`.
-/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

open IdempotentBlocks

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

section Factorization

variable {R : ℕ} {ε : Fin R → Module.End F V} (hε : CompleteOrthogonalIdempotents ε)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Iwahori factorization `P = (P ∩ U)(P ∩ M)(P ∩ U⁻)` of a group `P = 1 + I`, where `I` is a
lattice inside `End^k` (`k ≥ 1`) which is a two-sided ideal of a lattice `R` containing the
idempotents. -/
theorem exists_upper_levi_lower_of_ideal (L : LatticeChain 𝒪[F] F V) {P : Subgroup G}
    {I Q : Submodule 𝒪[F] A} {k : ℕ} (hk : 1 ≤ k) (hP : ∀ g : G, g ∈ P ↔ (g : A) - 1 ∈ I)
    (hIk : I ≤ L.endFiltration k) (hIQ : I ≤ Q) (hQI : ∀ x ∈ Q, ∀ y ∈ I, x * y ∈ I)
    (hIQ' : ∀ x ∈ Q, ∀ y ∈ I, y * x ∈ I) (hεQ : ∀ i, ε i ∈ Q) {g : G} (hg : g ∈ P) :
    ∃ u ∈ P ⊓ upperUnipotent hε, ∃ m ∈ P ⊓ blockLevi ε, ∃ l ∈ P ⊓ lowerUnipotent hε,
      g = u * m * l := by
  refine exists_upper_levi_lower hε (I := I.toAddSubgroup) hP ?_ ?_ ?_ hg
  · exact fun x hx y hy => hQI x (hIQ hx) y hy
  · intro x hx
    obtain ⟨u, -, hu⟩ := L.exists_mem_unitFiltration hk (hIk hx)
    exact ⟨u, hu⟩
  · exact fun i x hx => ⟨hQI _ (hεQ i) x hx, hIQ' _ (hεQ i) x hx⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Iwahori factorization `P = (P ∩ U⁻)(P ∩ M)(P ∩ U)` of a group `P = 1 + I` as in
`exists_upper_levi_lower_of_ideal`. -/
theorem exists_lower_levi_upper_of_ideal (L : LatticeChain 𝒪[F] F V) {P : Subgroup G}
    {I Q : Submodule 𝒪[F] A} {k : ℕ} (hk : 1 ≤ k) (hP : ∀ g : G, g ∈ P ↔ (g : A) - 1 ∈ I)
    (hIk : I ≤ L.endFiltration k) (hIQ : I ≤ Q) (hQI : ∀ x ∈ Q, ∀ y ∈ I, x * y ∈ I)
    (hIQ' : ∀ x ∈ Q, ∀ y ∈ I, y * x ∈ I) (hεQ : ∀ i, ε i ∈ Q) {g : G} (hg : g ∈ P) :
    ∃ l ∈ P ⊓ lowerUnipotent hε, ∃ m ∈ P ⊓ blockLevi ε, ∃ u ∈ P ⊓ upperUnipotent hε,
      g = l * m * u := by
  refine exists_lower_levi_upper hε (I := I.toAddSubgroup) hP ?_ ?_ ?_ hg
  · exact fun x hx y hy => hQI x (hIQ hx) y hy
  · intro x hx
    obtain ⟨u, -, hu⟩ := L.exists_mem_unitFiltration hk (hIk hx)
    exact ⟨u, hu⟩
  · exact fun i x hx => ⟨hQI _ (hεQ i) x hx, hIQ' _ (hεQ i) x hx⟩

variable (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
include hr hs

/-- For a simple stratum `[𝔄, n, 0, β]`, the layer `𝔍^k` is a two-sided ideal of the lattice
`𝔍`, and `𝔍` contains `𝔅`. -/
theorem simpleJLayer_ideal (k : ℕ) :
    simpleJLayer S.chain S.n S.b q.tail k ≤ simpleJLattice S.chain S.n S.b q.tail ∧
    (∀ x ∈ simpleJLattice S.chain S.n S.b q.tail, ∀ y ∈ simpleJLayer S.chain S.n S.b q.tail k,
      x * y ∈ simpleJLayer S.chain S.n S.b q.tail k) ∧
    (∀ x ∈ simpleJLattice S.chain S.n S.b q.tail, ∀ y ∈ simpleJLayer S.chain S.n S.b q.tail k,
      y * x ∈ simpleJLayer S.chain S.n S.b q.tail k) ∧
    centralizerLattice S.chain S.b 0 ≤ simpleJLattice S.chain S.n S.b q.tail := by
  obtain ⟨-, ⟨-, -, -, -, hQH, hHJ, -, hk⟩, -⟩ := simpleStratumLatticeProperties F V S hr hs q
  obtain ⟨-, ⟨hle, hl, hr'⟩, -⟩ := hk k
  exact ⟨hle, fun x hx y hy => hl (Submodule.mul_mem_mul hx hy),
    fun x hx y hy => hr' (Submodule.mul_mem_mul hy hx), hQH.trans hHJ⟩

/-- For a simple stratum `[𝔄, n, 0, β]`, the layer `ℌ^k` is a two-sided ideal of the lattice
`ℌ`, and `ℌ` contains `𝔅`. -/
theorem simpleHLayer_ideal (k : ℕ) :
    simpleHLayer S.chain S.n S.b q.tail k ≤ simpleHLattice S.chain S.n S.b q.tail ∧
    (∀ x ∈ simpleHLattice S.chain S.n S.b q.tail, ∀ y ∈ simpleHLayer S.chain S.n S.b q.tail k,
      x * y ∈ simpleHLayer S.chain S.n S.b q.tail k) ∧
    (∀ x ∈ simpleHLattice S.chain S.n S.b q.tail, ∀ y ∈ simpleHLayer S.chain S.n S.b q.tail k,
      y * x ∈ simpleHLayer S.chain S.n S.b q.tail k) ∧
    centralizerLattice S.chain S.b 0 ≤ simpleHLattice S.chain S.n S.b q.tail := by
  obtain ⟨-, ⟨-, -, -, -, hQH, -, -, hk⟩, -⟩ := simpleStratumLatticeProperties F V S hr hs q
  obtain ⟨⟨hle, hl, hr'⟩, -, -⟩ := hk k
  exact ⟨hle, fun x hx y hy => hl (Submodule.mul_mem_mul hx hy),
    fun x hx y hy => hr' (Submodule.mul_mem_mul hy hx), hQH⟩

/-- For a simple stratum `[𝔄, n, 0, β]`, membership in `J^k` (`k ≥ 0`) in terms of the layer
`𝔍^k`: `g ∈ J^k` if and only if
`g - 1` and `g⁻¹ - 1` lie in `𝔍^k`. -/
theorem simpleJGroup_mem_iff_layer (k : ℕ) (g : G) :
    g ∈ simpleJGroup S.chain S.n S.b q.tail k ↔
      (g : A) - 1 ∈ simpleJLayer S.chain S.n S.b q.tail k ∧
        ((g⁻¹ : G) : A) - 1 ∈ simpleJLayer S.chain S.n S.b q.tail k := by
  obtain ⟨-, ⟨-, -, -, hRJ, -, -, hJA, -⟩, -⟩ := simpleStratumLatticeProperties F V S hr hs q
  obtain ⟨Rj, hRj⟩ := hRJ
  have hone : (1 : A) ∈ simpleJLattice S.chain S.n S.b q.tail := hRj ▸ Rj.one_mem
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcarrier := ((simpleStratumGroupProperties F V S hr hs q).1 0).2
    have hone0 : (1 : A) ∈ simpleJLayer S.chain S.n S.b q.tail 0 := ⟨hone, hJA hone⟩
    change g ∈ (simpleJGroup S.chain S.n S.b q.tail 0 : Set G) ↔ _
    rw [hcarrier]
    constructor
    · rintro ⟨hg, hgJ⟩
      refine ⟨Submodule.sub_mem _ ⟨hgJ, hJA hgJ⟩ hone0, ?_⟩
      have hgi : g⁻¹ ∈ simpleJGroup S.chain S.n S.b q.tail 0 := by
        refine inv_mem (?_ : g ∈ simpleJGroup S.chain S.n S.b q.tail 0)
        change g ∈ (simpleJGroup S.chain S.n S.b q.tail 0 : Set G)
        rw [hcarrier]
        exact ⟨hg, hgJ⟩
      change g⁻¹ ∈ (simpleJGroup S.chain S.n S.b q.tail 0 : Set G) at hgi
      rw [hcarrier] at hgi
      exact Submodule.sub_mem _ ⟨hgi.2, hJA hgi.2⟩ hone0
    · rintro ⟨hg, hgi⟩
      have hg' := Submodule.add_mem _ hg hone0
      have hgi' := Submodule.add_mem _ hgi hone0
      rw [sub_add_cancel] at hg' hgi'
      exact ⟨(S.chain.mem_unitFiltration_zero).2 ⟨hg'.2, hgi'.2⟩, hg'.1⟩
  · rw [simpleJGroup_mem_iff_of_pos S hr hs q hk]
    refine ⟨fun hg => ⟨hg, ?_⟩, fun hg => hg.1⟩
    rw [← simpleJGroup_mem_iff_of_pos S hr hs q hk] at hg ⊢
    exact inv_mem hg

variable (hεB : ∀ i, ε i ∈ centralizerLattice S.chain S.b 0)
include hεB

/-- **Iwahori factorization of `J^k`**, `k ≥ 1`: for a simple stratum `[𝔄, n, 0, β]` and a
complete family `ε` of orthogonal idempotents of `𝔅`, `J^k = (J^k ∩ U)(J^k ∩ M)(J^k ∩ U⁻)`. -/
theorem simpleJGroup_exists_upper_levi_lower {k : ℕ} (hk : 1 ≤ k) {g : G}
    (hg : g ∈ simpleJGroup S.chain S.n S.b q.tail k) :
    ∃ u ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ upperUnipotent hε,
      ∃ m ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ blockLevi ε,
        ∃ l ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ lowerUnipotent hε, g = u * m * l := by
  obtain ⟨hle, hl, hr', hQ⟩ := simpleJLayer_ideal S hr hs q k
  exact exists_upper_levi_lower_of_ideal hε S.chain hk
    (fun g => simpleJGroup_mem_iff_of_pos S hr hs q hk) (fun _ hx => hx.2) hle hl hr'
    (fun i => hQ (hεB i)) hg

/-- **Iwahori factorization of `J^k`**, `k ≥ 1`: for a simple stratum `[𝔄, n, 0, β]` and a
complete family `ε` of orthogonal idempotents of `𝔅`, `J^k = (J^k ∩ U⁻)(J^k ∩ M)(J^k ∩ U)`. -/
theorem simpleJGroup_exists_lower_levi_upper {k : ℕ} (hk : 1 ≤ k) {g : G}
    (hg : g ∈ simpleJGroup S.chain S.n S.b q.tail k) :
    ∃ l ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ lowerUnipotent hε,
      ∃ m ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ blockLevi ε,
        ∃ u ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ upperUnipotent hε, g = l * m * u := by
  obtain ⟨hle, hl, hr', hQ⟩ := simpleJLayer_ideal S hr hs q k
  exact exists_lower_levi_upper_of_ideal hε S.chain hk
    (fun g => simpleJGroup_mem_iff_of_pos S hr hs q hk) (fun _ hx => hx.2) hle hl hr'
    (fun i => hQ (hεB i)) hg

/-- **Iwahori factorization of `H^k`**, `k ≥ 1`: for a simple stratum `[𝔄, n, 0, β]` and a
complete family `ε` of orthogonal idempotents of `𝔅`, `H^k = (H^k ∩ U)(H^k ∩ M)(H^k ∩ U⁻)`. -/
theorem simpleHGroup_exists_upper_levi_lower {k : ℕ} (hk : 1 ≤ k) {g : G}
    (hg : g ∈ simpleHGroup S.chain S.n S.b q.tail k) :
    ∃ u ∈ simpleHGroup S.chain S.n S.b q.tail k ⊓ upperUnipotent hε,
      ∃ m ∈ simpleHGroup S.chain S.n S.b q.tail k ⊓ blockLevi ε,
        ∃ l ∈ simpleHGroup S.chain S.n S.b q.tail k ⊓ lowerUnipotent hε, g = u * m * l := by
  obtain ⟨hle, hl, hr', hQ⟩ := simpleHLayer_ideal S hr hs q k
  exact exists_upper_levi_lower_of_ideal hε S.chain hk
    (fun g => simpleHGroup_mem_iff_of_pos S hr hs q hk) (fun _ hx => hx.2) hle hl hr'
    (fun i => hQ (hεB i)) hg

/-- **Iwahori factorization of `H^k`**, `k ≥ 1`: for a simple stratum `[𝔄, n, 0, β]` and a
complete family `ε` of orthogonal idempotents of `𝔅`, `H^k = (H^k ∩ U⁻)(H^k ∩ M)(H^k ∩ U)`. -/
theorem simpleHGroup_exists_lower_levi_upper {k : ℕ} (hk : 1 ≤ k) {g : G}
    (hg : g ∈ simpleHGroup S.chain S.n S.b q.tail k) :
    ∃ l ∈ simpleHGroup S.chain S.n S.b q.tail k ⊓ lowerUnipotent hε,
      ∃ m ∈ simpleHGroup S.chain S.n S.b q.tail k ⊓ blockLevi ε,
        ∃ u ∈ simpleHGroup S.chain S.n S.b q.tail k ⊓ upperUnipotent hε, g = l * m * u := by
  obtain ⟨hle, hl, hr', hQ⟩ := simpleHLayer_ideal S hr hs q k
  exact exists_lower_levi_upper_of_ideal hε S.chain hk
    (fun g => simpleHGroup_mem_iff_of_pos S hr hs q hk) (fun _ hx => hx.2) hle hl hr'
    (fun i => hQ (hεB i)) hg

end Factorization

section Character

variable (S : Stratum 𝒪[F] F V) (h0 : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
  {ψF : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψF)
  {θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ}
  (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0)
include h0 hs hψ hθ

/-- Let `[𝔄, n, 0, β]` be a simple stratum, `ψ_F` an additive character as in
`IsBKAdditiveCharacter`, and `θ ∈ C(𝔄, 0, β)`. A unit commuting with `β` preserves `θ` wherever
both sides are defined (the centralizer case of BK93 (3.3.2)). -/
theorem simpleCharacter_zero_conj_of_commute {z : G} (hz : (z : A) * S.b = S.b * (z : A))
    (h : simpleHGroup S.chain S.n S.b q.tail 1)
    (hzh : z * (h : G) * z⁻¹ ∈ simpleHGroup S.chain S.n S.b q.tail 1) :
    θ ⟨_, hzh⟩ = θ h := by
  have hn : ((0 : ℕ) : ℤ) < S.n := by have := S.r_lt_n; push_cast; omega
  have hcrit : (((0 : ℕ) : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b := by
    have h := hs.2
    rw [h0, neg_zero] at h
    cases hc : criticalExponent S.chain S.b using WithBot.recBotCoe with
    | bot => simp [simpleCriticalDepth, hc]
    | coe j =>
      rw [hc] at h
      have hj : j < 0 := WithBot.coe_lt_coe.mp h
      have he : simpleCriticalDepth S.chain S.b = ((-j : ℤ) : WithTop ℤ) := by
        rw [simpleCriticalDepth, hc]
      rw [he, Nat.cast_zero, WithTop.coe_lt_coe]
      omega
  have hzB : z ∈ centralizerUnitGroup S.b := hz.symm
  have hcov := simpleCharacterCovariance F V ψF hψ S h0 hs q 0 0 hn hn hcrit hcrit (by omega)
    θ hθ z ⟨1 * z, Set.mul_mem_mul (one_mem_simpleCharacterIntertwiningFactor S q _) hzB, 1,
      one_mem_simpleCharacterIntertwiningFactor S q _, mul_one _⟩
  apply Units.ext
  rw [hcov h hzh]
  have h1 : (↑z⁻¹ : A) * S.b * (z : A) - S.b = 0 := by
    rw [mul_assoc, ← hz, ← mul_assoc, Units.inv_mul, one_mul, sub_self]
  rw [h1, elementCharacter_apply, zero_mul, AddChar.map_zero_eq_one, mul_one]

/-- **A simple character is trivial on `H¹ ∩ U`.** Let `[𝔄, n, 0, β]` be a simple stratum,
`ψ_F` an additive character as in `IsBKAdditiveCharacter`, and `θ ∈ C(𝔄, 0, β)`. Then `θ` is
trivial on `H¹ ∩ U` for the block upper unipotent subgroup `U` of a complete family of
orthogonal idempotents of `𝔅` (BK93 (7.1.19)-type triviality).
Conjugating by `d = ∑ i, ε i ϖ_F ^ (N (R - i))`, which commutes with `β`, moves
`h ∈ H¹ ∩ U` into an arbitrarily deep unit group, where `θ` is trivial. -/
theorem simpleCharacter_eq_one_of_mem_upperUnipotent {R : ℕ} {ε : Fin R → A}
    (hε : CompleteOrthogonalIdempotents ε) (hεB : ∀ i, ε i ∈ centralizerLattice S.chain S.b 0)
    (h : simpleHGroup S.chain S.n S.b q.tail 1) (hh : (h : G) ∈ upperUnipotent hε) :
    θ h = 1 := by
  have := S.chain.finiteDimensional
  obtain ⟨N, hN1, hN⟩ := simpleCharacter_trivial_on_deep_units S.chain S.n hψ S.b q.tail 0 hθ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hϖ0 : (ϖ : F) ≠ 0 := fun h0' => hϖ.ne_zero (Subtype.ext h0')
  obtain ⟨c, hc⟩ : ∃ c : G, c = Units.map (algebraMap F A).toMonoidHom (Units.mk0 (ϖ : F) hϖ0) :=
    ⟨_, rfl⟩
  have hcval (k : ℤ) : ((c ^ k : G) : A) = algebraMap F A ((ϖ : F) ^ k) := by
    rw [hc, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rfl
  have hcε : ∀ i, Commute (c : A) (ε i) := fun i => by
    have h1 := hcval 1
    rw [zpow_one, zpow_one] at h1
    rw [h1]
    exact Algebra.commutes _ _
  obtain ⟨a, ha⟩ : ∃ a : Fin R → ℤ, a = fun i : Fin R => (N : ℤ) * ((R : ℤ) - ((i : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : G, d = diagonalUnit hε hcε a := ⟨_, rfl⟩
  have hεb (i : Fin R) : Commute S.b (ε i) := commute_of_mem_centralizerLattice (hεB i)
  have hdb : Commute (d : A) S.b := by
    rw [hd, diagonalUnit_val]
    refine Commute.sum_left _ _ _ fun i _ => ?_
    refine Commute.mul_left (hεb i).symm ?_
    rw [hcval]
    exact Algebra.commutes _ _
  have hh1 : ((h : G) : A) - 1 ∈ S.chain.endFiltration 1 :=
    (simpleHGroup_le_unitFiltration S.chain S.n S.b q.tail 1 h.2).2.2
  have hconj : ((d * (h : G) * d⁻¹ : G) : A) - 1 =
      (d : A) * (((h : G) : A) - 1) * ((d⁻¹ : G) : A) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  have hdeep : ((d * (h : G) * d⁻¹ : G) : A) - 1 ∈ S.chain.endFiltration N := by
    rw [hconj, ← IdempotentBlocks.sum_blocks hε ((d : A) * (((h : G) : A) - 1) * ((d⁻¹ : G) : A))]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [hd, block_diagonalUnit_conj]
    by_cases hij : j ≤ i
    · rw [(mem_upperUnipotent hε).1 hh i j hij, mul_zero, zero_mul]
      exact Submodule.zero_mem _
    · rw [not_le] at hij
      obtain ⟨M, hM, hMa⟩ : ∃ M : ℕ, N ≤ M ∧ a i + -a j = M := by
        refine ⟨N * ((j : ℕ) - (i : ℕ)), ?_, ?_⟩
        · have : 1 ≤ (j : ℕ) - (i : ℕ) := by rw [Fin.lt_def] at hij; omega
          nlinarith
        · rw [ha]
          have : (i : ℕ) < (j : ℕ) := hij
          push_cast [Nat.cast_sub this.le]
          ring
      have hy : ε i * (((h : G) : A) - 1) * ε j ∈ S.chain.endFiltration 1 := by
        have h1 := S.chain.mul_mem_endFiltration (S.chain.mul_mem_endFiltration (hεB i).1 hh1)
          (hεB j).1
        simpa using h1
      have e : ((c ^ a i : G) : A) * (ε i * (((h : G) : A) - 1) * ε j) * ((c ^ (-a j) : G) : A) =
          (ϖ : F) ^ M • (ε i * (((h : G) : A) - 1) * ε j) := by
        rw [hcval, hcval, mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul,
          ← Algebra.smul_def, ← zpow_add₀ hϖ0, hMa, zpow_natCast]
      rw [e]
      have h2 := (S.chain.uniformizer_pow_end_mem_iff hϖ M 1 _).mpr hy
      refine S.chain.endFiltration_antitone ?_ h2
      have := S.chain.period_pos
      have : (N : ℤ) ≤ M := by exact_mod_cast hM
      nlinarith
  have hU : d * (h : G) * d⁻¹ ∈ S.chain.unitFiltration N :=
    SplitBlocks.mem_unitFiltration_of_sub_one_mem S.chain hN1 hdeep
  obtain ⟨hmem, hθ1⟩ := hN _ hU
  rw [← simpleCharacter_zero_conj_of_commute S h0 hs q hψ hθ hdb.eq h hmem]
  exact hθ1

/-- **A simple character is trivial on `H¹ ∩ U⁻`.** Under the hypotheses of
`simpleCharacter_eq_one_of_mem_upperUnipotent`, `θ` is trivial on `H¹ ∩ U⁻` for the block lower
unipotent subgroup `U⁻` of a complete family of orthogonal idempotents of `𝔅`. -/
theorem simpleCharacter_eq_one_of_mem_lowerUnipotent {R : ℕ} {ε : Fin R → A}
    (hε : CompleteOrthogonalIdempotents ε) (hεB : ∀ i, ε i ∈ centralizerLattice S.chain S.b 0)
    (h : simpleHGroup S.chain S.n S.b q.tail 1) (hh : (h : G) ∈ lowerUnipotent hε) :
    θ h = 1 :=
  simpleCharacter_eq_one_of_mem_upperUnipotent S h0 hs q hψ hθ hε.finRev
    (fun i => hεB (Fin.rev i)) h hh

end Character

section Contraction

variable (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
  {R : ℕ} {ε : Fin R → Module.End F V} (hε : CompleteOrthogonalIdempotents ε)
  (hεB : ∀ i, ε i ∈ centralizerLattice S.chain S.b 0) {t : (Module.End F V)ˣ}
  (ht : ∀ i, Commute (t : Module.End F V) (ε i))
  (htN : t ∈ relativeOrderNormalizer S.chain S.b)
  (htB : (t : Module.End F V) ∈ centralizerLattice S.chain S.b 0)
include hr hs hεB htN htB

/-- Let `[𝔄, n, 0, β]` be a simple stratum, `ε i` elements of `𝔅`, and `t ∈ 𝔅` a unit in
`relativeOrderNormalizer S.chain S.b` (a unit commuting with `β` that stabilizes the lattice
chain). Then `P = J^k` and `I = 𝔍^k` satisfy the hypotheses of the contraction lemmas. -/
theorem simpleJGroup_contraction_hyps (k : ℕ) :
    (∀ g ∈ simpleJGroup S.chain S.n S.b q.tail k,
      (g : A) - 1 ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup) ∧
    (∀ g : G, (g : A) - 1 ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup →
      ((g⁻¹ : G) : A) - 1 ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup →
      g ∈ simpleJGroup S.chain S.n S.b q.tail k) ∧
    (∀ x ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup, ∀ i j,
      ε i * x * ε j ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup) ∧
    (∀ x ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup,
      (t : A) * x ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup) ∧
    (∀ m : ℤ, ∀ x ∈ (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup,
      ((t ^ m : G) : A) * x * ((t ^ (-m) : G) : A) ∈
        (simpleJLayer S.chain S.n S.b q.tail k).toAddSubgroup) := by
  obtain ⟨hle, hl, hr', hQ⟩ := simpleJLayer_ideal S hr hs q k
  obtain ⟨-, -, -, hconj, -⟩ := simpleStratumLatticeProperties F V S hr hs q
  have hP := simpleJGroup_mem_iff_layer S hr hs q k
  refine ⟨fun g hg => ((hP g).1 hg).1, fun g hg hgi => (hP g).2 ⟨hg, hgi⟩,
    fun x hx i j => hr' _ (hQ (hεB j)) _ (hl _ (hQ (hεB i)) x hx),
    fun x hx => hl _ (hQ htB) x hx, fun m x hx => ?_⟩
  have htm : t ^ m ∈ relativeOrderNormalizer S.chain S.b := zpow_mem htN m
  have h := ((hconj k).2 (t ^ m) htm x).2.2 hx
  rwa [zpow_neg]

include ht

/-- Let `[𝔄, n, 0, β]` be a simple stratum, `ε` a complete family of orthogonal idempotents of
`𝔅`, and `t ∈ 𝔅` a unit in `relativeOrderNormalizer S.chain S.b` (a unit commuting with `β` that
stabilizes the lattice chain) commuting with every `ε i`. For antitone exponents, conjugation by
`d = ∑ i, ε i t ^ a i` maps `J^k ∩ U` into itself (`k ≥ 0`). -/
theorem simpleJGroup_diagonalUnit_conj_mem_upper {a : Fin R → ℤ} (ha : Antitone a) (k : ℕ)
    {g : G} (hg : g ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ upperUnipotent hε) :
    diagonalUnit hε ht a * g * (diagonalUnit hε ht a)⁻¹ ∈
      simpleJGroup S.chain S.n S.b q.tail k ⊓ upperUnipotent hε := by
  obtain ⟨hPI, hIP, hIε, hIt, hIconj⟩ := simpleJGroup_contraction_hyps S hr hs q hεB htN htB k
  exact diagonalUnit_conj_mem_upper hε ht hPI hIP hIε hIt hIconj ha hg

/-- Under the hypotheses of `simpleJGroup_diagonalUnit_conj_mem_upper`, conjugation by
`d = ∑ i, ε i t ^ a i` maps `J^k ∩ M` into itself (`k ≥ 0`), for any exponents. -/
theorem simpleJGroup_diagonalUnit_conj_mem_levi (a : Fin R → ℤ) (k : ℕ)
    {g : G} (hg : g ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ blockLevi ε) :
    diagonalUnit hε ht a * g * (diagonalUnit hε ht a)⁻¹ ∈
      simpleJGroup S.chain S.n S.b q.tail k ⊓ blockLevi ε := by
  obtain ⟨hPI, hIP, hIε, hIt, hIconj⟩ := simpleJGroup_contraction_hyps S hr hs q hεB htN htB k
  exact diagonalUnit_conj_mem_levi hε ht hPI hIP hIε hIt hIconj a hg

/-- Under the hypotheses of `simpleJGroup_diagonalUnit_conj_mem_upper`, for antitone exponents,
conjugation by `d⁻¹` for `d = ∑ i, ε i t ^ a i` maps `J^k ∩ U⁻` into itself (`k ≥ 0`). -/
theorem simpleJGroup_diagonalUnit_inv_conj_mem_lower {a : Fin R → ℤ} (ha : Antitone a) (k : ℕ)
    {g : G} (hg : g ∈ simpleJGroup S.chain S.n S.b q.tail k ⊓ lowerUnipotent hε) :
    (diagonalUnit hε ht a)⁻¹ * g * diagonalUnit hε ht a ∈
      simpleJGroup S.chain S.n S.b q.tail k ⊓ lowerUnipotent hε := by
  obtain ⟨hPI, hIP, hIε, hIt, hIconj⟩ := simpleJGroup_contraction_hyps S hr hs q hεB htN htB k
  exact diagonalUnit_inv_conj_mem_lower hε ht hPI hIP hIε hIt hIconj ha hg

end Contraction

end Langlands.BushnellKutzko

