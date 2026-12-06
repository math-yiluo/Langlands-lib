import Langlands.BaseChange.SubfieldChainConjugacy
import Langlands.BushnellKutzko.SplitTypeJacquet.BlockChainLayers
import Langlands.BushnellKutzko.MinimalElementInvariants
import Langlands.BushnellKutzko.MinimalSimpleStratumPolynomialProof
import Langlands.BushnellKutzko.SubfieldIntegerArithmetic
import Langlands.BushnellKutzko.SubfieldLayerObstructions
import Langlands.BushnellKutzko.FundamentalStratumLevelCore
import Langlands.BushnellKutzko.CorestrictionChains
import Langlands.BushnellKutzko.SubfieldCompleteRefinement
import Langlands.BushnellKutzko.StratumApproximationReduction
import Langlands.BushnellKutzko.RefinementChainTransport
import Langlands.BushnellKutzko.PrincipalChainResidueDegree

/-! # Composition chains normalized by a field

Let `E/F` be a finite extension of non-archimedean local fields with ramification index `e` and
residue degree `f`, acting on `F^n`, and let `q` be the order of the residue field of `F`.

* Every layer of an `𝔬_F`-lattice chain normalized by `E^×` is a vector space over the residue
  field of `E`, so it has `q^{f c}` elements for some `c`.
* The layer `L^B_i / L^B_{i+1}` of the composition chain of a block shape `B` has `q^{B_j}`
  elements, `j` being the block of jump `i`. Hence if `E^×` normalizes the image of `L^B`
  under some `P ∈ GL_n(F)`, then `f` divides every block size of `B` (the equality `α = f α'`
  in the lemma of Waldspurger VI 3).
* Conversely, if `B` has `e · dim_E F^n` blocks all of size `f`, some image of `L^B` under
  `GL_n(F)` is normalized by `E^×` (the existence of isomorphisms compatible with the lattice
  chains in Waldspurger VI 1). -/

noncomputable section

open ValuativeRel IsLocalRing Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko

namespace Langlands.BaseChange

universe uF uE uV uO uK

namespace SubfieldStandardChain

section Transport

variable {O : Type uO} {K : Type uK} {V : Type uV} [CommRing O] [Field K]
  [Algebra O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- An additive bijection carrying the lattices of one chain to those of another, with an index
shift `d`, matches the cardinalities of their layers. -/
theorem natCard_layer_eq_of_addEquiv (L L' : LatticeChain O K V) (h : V ≃+ V) (d : ℤ)
    (hh : ∀ s v, v ∈ L.lattice s ↔ h v ∈ L'.lattice (s + d)) (t : ℤ) :
    Nat.card (L.Layer t) = Nat.card (L'.Layer (t + d)) := by
  let e : L.lattice t ≃ L'.lattice (t + d) :=
    { toFun := fun x => ⟨h x, (hh t x).1 x.2⟩
      invFun := fun y => ⟨h.symm y, (hh t _).2 (by rw [AddEquiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (h.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (h.apply_symm_apply y) }
  refine Nat.card_congr (Quotient.congr e fun x y => ?_)
  rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
  change ((x : V) - y ∈ L.lattice (t + 1)) ↔ (h x - h y ∈ L'.lattice (t + d + 1))
  rw [← map_sub, show t + d + 1 = t + 1 + d by ring]
  exact hh (t + 1) _

/-- The cardinality of `L_0 / L_k` is the product of the cardinalities of the layers
`L_t / L_{t+1}`, `0 ≤ t < k`. -/
theorem natCard_interval_eq_prod (L : LatticeChain O K V) (k : ℕ) :
    Nat.card (L.Interval 0 k) = ∏ t ∈ Finset.range k, Nat.card (L.Layer t) := by
  induction k with
  | zero =>
    rw [LatticeChain.natCard_interval_eq_relIndex, Finset.prod_range_zero, Nat.cast_zero]
    exact AddSubgroup.relIndex_self _
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, LatticeChain.natCard_interval_eq_relIndex,
      LatticeChain.natCard_interval_eq_relIndex, LatticeChain.natCard_interval_eq_relIndex,
      ← L.relIndex_mul_relIndex_lattice (i := 0) (j := k) (k := ((k + 1 : ℕ) : ℤ))
        (by omega) (by omega), mul_comm]
    push_cast
    rfl

private theorem finite_layer_residue [IsLocalRing O] (L : LatticeChain O K V) (i : ℤ) :
    Module.Finite (ResidueField O) (L.Layer i) := by
  have : Module.Finite O (L.lattice i) := Module.Finite.iff_fg.mpr (L.fg_lattice i)
  exact Module.Finite.of_restrictScalars_finite O _ _

end Transport

section Local

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The image of a chain under an automorphism has layers of the same cardinalities. -/
theorem natCard_layer_mapUnit (L : LatticeChain 𝒪[F] F V) (P : (Module.End F V)ˣ) (t : ℤ) :
    Nat.card ((L.mapUnit P).Layer t) = Nat.card (L.Layer t) := by
  have h := natCard_layer_eq_of_addEquiv L (L.mapUnit P)
    (LinearMap.GeneralLinearGroup.toLinearEquiv P).toAddEquiv 0 (fun s v => ?_) t
  · rw [add_zero] at h
    exact h.symm
  rw [add_zero, L.mem_mapUnit_lattice P]
  change v ∈ L.lattice s ↔
    ((P⁻¹ : (Module.End F V)ˣ) : Module.End F V) ((P : Module.End F V) v) ∈ L.lattice s
  rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

/-- The layers of a chain are periodic in cardinality. -/
theorem natCard_layer_add_mul_period (L : LatticeChain 𝒪[F] F V) (t k : ℤ) :
    Nat.card (L.Layer (t + k * L.period)) = Nat.card (L.Layer t) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hϖ0 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  let c : F := (ϖ : F) ^ k
  have hc : c ≠ 0 := zpow_ne_zero k hϖ0
  let h : V ≃+ V :=
    { toFun := fun v => c • v
      invFun := fun v => c⁻¹ • v
      left_inv := fun v => inv_smul_smul₀ hc v
      right_inv := fun v => smul_inv_smul₀ hc v
      map_add' := smul_add c }
  refine (natCard_layer_eq_of_addEquiv L L h (k * L.period) (fun s v => ?_) t).symm
  change v ∈ L.lattice s ↔ c • v ∈ L.lattice (s + k * L.period)
  rw [L.smul_mem_iff hϖ hc, ordOf_zpow hϖ,
    show s + k * (L.period : ℤ) - (L.period : ℤ) * k = s by ring]

/-- If the layers of index `0 ≤ t <` period all have `N` elements, then all layers do. -/
theorem natCard_layer_eq_of_forall_lt (L : LatticeChain 𝒪[F] F V) {N : ℕ}
    (h : ∀ t : ℕ, t < L.period → Nat.card (L.Layer t) = N) (t : ℤ) :
    Nat.card (L.Layer t) = N := by
  have hP : (0 : ℤ) < L.period := by exact_mod_cast L.period_pos
  have h0 := Int.emod_nonneg t hP.ne'
  have h1 := Int.emod_lt_of_pos t hP
  have ht : t = (t % L.period) + (t / L.period) * L.period := by
    have := Int.emod_def t L.period
    linarith [mul_comm ((L.period : ℤ)) (t / L.period)]
  rw [ht, natCard_layer_add_mul_period, ← Int.toNat_of_nonneg h0]
  exact h _ (by omega)

/-- A nonzero scalar of `F` normalizes every chain. -/
theorem scalarUnits_mem_stabilizer (L : LatticeChain 𝒪[F] F V) (a : Fˣ) :
    subfieldUnits F F V a ∈ L.stabilizer := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have ha : (a : F) ≠ 0 := a.ne_zero
  refine L.mem_stabilizer.mpr fun i => ⟨i + L.period * ordOf hϖ (a : F), ?_⟩
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (a : F) • w ∈ L.lattice (i + L.period * ordOf hϖ (a : F))
    rw [L.smul_mem_iff hϖ ha, add_sub_cancel_right]
    exact hw
  · intro hv
    refine ⟨((a⁻¹ : Fˣ) : F) • v, ?_, ?_⟩
    · have hv' : (a : F) • (((a⁻¹ : Fˣ) : F) • v) ∈
          L.lattice (i + L.period * ordOf hϖ (a : F)) := by
        rwa [smul_smul, Units.mul_inv, one_smul]
      rwa [L.smul_mem_iff hϖ ha, add_sub_cancel_right] at hv'
    · change (a : F) • (((a⁻¹ : Fˣ) : F) • v) = v
      rw [smul_smul, Units.mul_inv, one_smul]

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]

private theorem natCard_subfieldResidueField_eq :
    Nat.card (ResidueField (subfieldIntegers F E)) =
      Nat.card 𝓀[F] ^ subfieldResidueDegree F E := by
  let := subfieldIntegers_isLocalHom F E
  rw [subfieldResidueDegree_eq_finrank (F := F) E]
  exact Module.natCard_eq_pow_finrank

private theorem subfieldResidueDegree_pos : 0 < subfieldResidueDegree F E := by
  let := subfieldIntegers_isLocalHom F E
  rw [subfieldResidueDegree_eq_finrank (F := F) E]
  exact Module.finrank_pos

variable [Module E V] [IsScalarTower F E V]

/-- The layers of the chain over `𝔬_E` attached to a chain normalized by `E^×` have the same
cardinalities as the original layers. -/
theorem natCard_subfieldChain_layer (L : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) (t : ℤ) :
    Nat.card ((L.subfieldChain E hL).Layer t) = Nat.card (L.Layer t) := by
  rw [LatticeChain.natCard_interval_eq_relIndex, LatticeChain.natCard_interval_eq_relIndex]
  rfl

/-- A layer of a chain normalized by `E^×` has `q^{f c}` elements, where `c` is its dimension
over the residue field of `E`. -/
theorem natCard_layer_eq_pow_finrank (L : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) (t : ℤ) :
    Nat.card (L.Layer t) = Nat.card 𝓀[F] ^ (subfieldResidueDegree F E *
      Module.finrank (ResidueField (subfieldIntegers F E)) ((L.subfieldChain E hL).Layer t)) := by
  let C := L.subfieldChain E hL
  let k := ResidueField (subfieldIntegers F E)
  have : Finite k := L.finite_subfieldResidueField E
  have : Module.Finite k (C.Layer t) := finite_layer_residue C t
  rw [← natCard_subfieldChain_layer L hL t, Module.natCard_eq_pow_finrank (K := k),
    natCard_subfieldResidueField_eq, pow_mul]

/-- Every layer of a chain normalized by `E^×` has `q^{f c}` elements for some `c`. -/
theorem exists_natCard_layer_eq_pow (L : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) (t : ℤ) :
    ∃ c : ℕ, Nat.card (L.Layer t) = Nat.card 𝓀[F] ^ (subfieldResidueDegree F E * c) :=
  ⟨_, natCard_layer_eq_pow_finrank L hL t⟩

/-- A chain normalized by `E^×` with period `e · dim_E V` has `q^f` elements in each layer. -/
theorem natCard_layer_eq_pow_residueDegree_of_period [FiniteDimensional F V]
    (M : LatticeChain 𝒪[F] F V) (hM : ∀ a : Eˣ, subfieldUnits F E V a ∈ M.stabilizer)
    (hper : M.period = subfieldRamificationIndex F E * Module.finrank E V) :
    ∀ t, Nat.card (M.Layer t) = Nat.card 𝓀[F] ^ subfieldResidueDegree F E := by
  classical
  let k := ResidueField (subfieldIntegers F E)
  let C := M.subfieldChain E hM
  let c : ℕ → ℕ := fun t => Module.finrank k (C.Layer t)
  have hc1 (t : ℕ) : 1 ≤ c t := by
    have : Module.Finite k (C.Layer t) := finite_layer_residue C t
    have : Nontrivial (C.Layer t) := C.layer_nontrivial t
    exact Module.finrank_pos
  have hcard (t : ℕ) : Nat.card (M.Layer t) = Nat.card 𝓀[F] ^ (subfieldResidueDegree F E * c t) :=
    natCard_layer_eq_pow_finrank M hM t
  have hq : 2 ≤ Nat.card 𝓀[F] := Finite.one_lt_card
  have hf := subfieldResidueDegree_pos (F := F) (E := E)
  have hsum : ∑ t ∈ Finset.range M.period, subfieldResidueDegree F E * c t =
      ∑ t ∈ Finset.range M.period, subfieldResidueDegree F E * 1 := by
    apply Nat.pow_right_injective hq
    change Nat.card 𝓀[F] ^ _ = Nat.card 𝓀[F] ^ _
    rw [← Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Finset.prod_congr rfl fun t _ => (hcard t).symm, ← natCard_interval_eq_prod,
      M.natCard_interval_period, ← Module.finrank_mul_finrank F E V,
      ← subfieldRamificationIndex_mul_residueDegree (F := F) (E := E), hper]
    ring_nf
  have hall := (Finset.sum_eq_sum_iff_of_le fun t _ =>
    Nat.mul_le_mul_left (subfieldResidueDegree F E) (hc1 t)).mp hsum.symm
  apply natCard_layer_eq_of_forall_lt M
  intro t ht
  rw [hcard t, Nat.eq_of_mul_eq_mul_left hf (hall t (Finset.mem_range.mpr ht)).symm, mul_one]

/-- There is a chain normalized by `E^×` with period `e · dim_E V` all of whose layers have
`q^f` elements: the chain of a complete refinement over `𝔬_E`. -/
theorem exists_complete_chain [FiniteDimensional F V] [Nontrivial V] :
    ∃ M : LatticeChain 𝒪[F] F V, (∀ a : Eˣ, subfieldUnits F E V a ∈ M.stabilizer) ∧
      M.period = subfieldRamificationIndex F E * Module.finrank E V ∧
      ∀ t, Nat.card (M.Layer t) = Nat.card 𝓀[F] ^ subfieldResidueDegree F E := by
  have : FiniteDimensional E V := Module.Finite.of_restrictScalars_finite F E V
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  let b := Module.finBasis E V
  have : Nonempty (Fin (Module.finrank E V)) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨M, hM, -, -, hper, -⟩ := subfieldCompleteRefinement F E V
    (subfieldBasisChain (F := F) b hϖ) (subfieldBasisChain_normalized b hϖ)
  exact ⟨M, hM, hper, natCard_layer_eq_pow_residueDegree_of_period M hM hper⟩

end Local

section Composition

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}
  (B : BlockShape (m + 1))

/-- The coordinates of `F^{m+1}` grouped by their jump in the composition chain: the `i`-th
group is the block `B.length - 1 - i`. -/
def jumpEquiv : (Σ i : Fin B.length, Fin (B.size i.rev)) ≃ Fin (m + 1) :=
  (Equiv.sigmaCongrLeft (β := fun i : Fin B.length => Fin (B.size i)) Fin.revPerm).trans
    B.indexEquiv

theorem compositionJump_jumpEquiv (p : Σ i : Fin B.length, Fin (B.size i.rev)) :
    compositionJump B (jumpEquiv B p) = p.1 := by
  obtain ⟨i, a⟩ := p
  change ((B.indexEquiv.symm (B.indexEquiv ⟨i.rev, a⟩)).1).rev = i
  rw [Equiv.symm_apply_apply, Fin.rev_rev]

/-- The layer `L^B_i / L^B_{i+1}` of the composition chain, for `0 ≤ i < t` with `t` the number
of blocks, has `q^{B_{t-1-i}}` elements. -/
theorem natCard_layer_compositionChain (i : Fin B.length) :
    Nat.card ((compositionChain hϖ B).Layer ((i : ℕ) : ℤ)) = Nat.card 𝓀[F] ^ B.size i.rev := by
  have hC : ∀ s : ℕ, s ≤ B.length → ∀ v, v ∈ (compositionChain hϖ B).lattice (s : ℤ) ↔
      ∀ p, ValuativeRel.valuation F (LinearEquiv.funCongrLeft F F (jumpEquiv B) v p) ≤ 1 ∧
        ((p.1 : ℕ) < s →
          ValuativeRel.valuation F (LinearEquiv.funCongrLeft F F (jumpEquiv B) v p) < 1) := by
    intro s hs v
    refine (LatticeChain.mem_blockChain_firstPeriod hϖ (compositionJump B) _
      (compositionJump_surjective B) hs v).trans ?_
    rw [← (jumpEquiv B).forall_congr_right]
    refine forall_congr' fun p => ?_
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, compositionJump_jumpEquiv]
  rw [Nat.card_congr (LatticeChain.blockLayerEquiv _ _ hC i).toEquiv, Nat.card_fun, Nat.card_fin]

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]

/-- If `E^×` normalizes the image of the composition chain of `B` under some `P ∈ GL_{m+1}(F)`,
the residue degree of `E/F` divides every block size of `B`. -/
theorem subfieldResidueDegree_dvd_size (P : (Module.End F (Fin (m + 1) → F))ˣ)
    (hP : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      ((compositionChain hϖ B).mapUnit P).stabilizer)
    (j : Fin B.length) : subfieldResidueDegree F E ∣ B.size j := by
  obtain ⟨c, hc⟩ := exists_natCard_layer_eq_pow ((compositionChain hϖ B).mapUnit P) hP
    ((j.rev : ℕ) : ℤ)
  rw [natCard_layer_mapUnit, natCard_layer_compositionChain, Fin.rev_rev] at hc
  have hq : 2 ≤ Nat.card 𝓀[F] := Finite.one_lt_card
  exact ⟨c, Nat.pow_right_injective hq hc⟩

/-- An `E^×`-normalized chain with period `e · dim_E F^{m+1}` can be carried to the
composition chain of blocks of size `f` by an `F`-linear automorphism, preserving the indices. -/
theorem exists_linearEquiv_compositionChain_of_period
    (M : LatticeChain 𝒪[F] F (Fin (m + 1) → F))
    (hM : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈ M.stabilizer)
    (hMper : M.period = subfieldRamificationIndex F E * Module.finrank E (Fin (m + 1) → F))
    (hlen : B.length = subfieldRamificationIndex F E * Module.finrank E (Fin (m + 1) → F))
    (hsize : ∀ j, B.size j = subfieldResidueDegree F E) :
    ∃ g : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F),
      ∀ i v, v ∈ M.lattice i ↔ g v ∈ (compositionChain hϖ B).lattice i := by
  have hMcard := natCard_layer_eq_pow_residueDegree_of_period M hM hMper
  let L := compositionChain hϖ B
  have hLper : L.period = M.period := by
    rw [hMper, ← hlen]
    exact period_compositionChain hϖ B
  have hLcard : ∀ t, Nat.card (L.Layer t) = Nat.card 𝓀[F] ^ subfieldResidueDegree F E := by
    apply natCard_layer_eq_of_forall_lt L
    intro t ht
    rw [period_compositionChain] at ht
    rw [← hsize (⟨t, ht⟩ : Fin B.length).rev]
    exact natCard_layer_compositionChain hϖ B ⟨t, ht⟩
  have hMF := scalarUnits_mem_stabilizer M
  have hLF := scalarUnits_mem_stabilizer L
  have hper : (M.subfieldChain F hMF).period = (L.subfieldChain F hLF).period := by
    have h1 := SubfieldChainConjugacy.subfieldChain_period_mul_ramification M hMF
    have h2 := SubfieldChainConjugacy.subfieldChain_period_mul_ramification L hLF
    rw [hLper, ← h1] at h2
    have hr : (subfieldRamificationIndex F F : ℤ) ≠ 0 := by
      exact_mod_cast (M.subfieldRamificationIndex_pos F hMF).ne'
    exact_mod_cast (Int.eq_of_mul_eq_mul_right hr h2).symm
  exact SubfieldChainConjugacy.exists_linearEquiv_of_natCard_layer M L hMF hLF hper
    fun t => by rw [natCard_subfieldChain_layer, natCard_subfieldChain_layer, hMcard, hLcard]

/-- If `B` has `e · dim_E F^{m+1}` blocks, all of size `f`, then `E^×` normalizes the image of
the composition chain of `B` under some `P ∈ GL_{m+1}(F)`. -/
theorem exists_mapUnit_compositionChain_normalized
    (hlen : B.length = subfieldRamificationIndex F E * Module.finrank E (Fin (m + 1) → F))
    (hsize : ∀ j, B.size j = subfieldResidueDegree F E) :
    ∃ P : (Module.End F (Fin (m + 1) → F))ˣ, ∀ a : Eˣ,
      subfieldUnits F E (Fin (m + 1) → F) a ∈ ((compositionChain hϖ B).mapUnit P).stabilizer := by
  obtain ⟨M, hM, hMper, -⟩ := exists_complete_chain (F := F) (E := E)
    (V := Fin (m + 1) → F)
  obtain ⟨g, hg⟩ := exists_linearEquiv_compositionChain_of_period hϖ B M hM hMper hlen hsize
  let L := compositionChain hϖ B
  refine ⟨(LinearMap.GeneralLinearGroup.ofLinearEquiv g)⁻¹, fun a => ?_⟩
  refine (LatticeChain.mem_stabilizer_congr (fun i => ?_)).mp (hM a)
  ext v
  rw [SetLike.mem_coe, SetLike.mem_coe, L.mem_mapUnit_lattice, inv_inv]
  exact hg i v

end Composition

end SubfieldStandardChain

open SubfieldStandardChain

/-- An `E^×`-normalized chain in `F^{m+1}` of period `e · dim_E F^{m+1}` admits standard
composition-chain coordinates with blocks of size `f` and with the zeroth lattice fixed by
the indexing. Here `e` and `f` are the ramification index and residue degree of `E/F`. -/
def SubfieldCompleteChainCoordinatesStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
    (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
    [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
    (M : LatticeChain 𝒪[F] F (Fin (m + 1) → F)) (B : BlockShape (m + 1)),
    (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈ M.stabilizer) →
    M.period = subfieldRamificationIndex F E * Module.finrank E (Fin (m + 1) → F) →
    B.length = M.period →
    (∀ j, B.size j = subfieldResidueDegree F E) →
    ∃ g : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F),
      ∀ i v, v ∈ M.lattice i ↔ g v ∈ (compositionChain hϖ B).lattice i

theorem subfieldCompleteChainCoordinates : SubfieldCompleteChainCoordinatesStatement.{uF, uE} := by
  intro F _ _ _ _ E _ _ _ ϖ hϖ m _ _ M B hM hp hB hsize
  exact exists_linearEquiv_compositionChain_of_period hϖ B M hM hp (hB.trans hp) hsize

/-- Layers of lattice chains normalized by a field, and composition chains normalized by it.
Let `E/F` be a finite extension of non-archimedean local fields with ramification index `e` and
residue degree `f`, and let `q` be the order of the residue field of `F`.

1. every layer of an `𝔬_F`-lattice chain normalized by `E^×` has `q^{f c}` elements for some `c`;
2. on an `E`-vector space `V ≠ 0` there is an `𝔬_F`-lattice chain normalized by `E^×`, of period
   `e · dim_E V`, all of whose layers have `q^f` elements;
3. for a block shape `B` of `m + 1` with `t` blocks and `0 ≤ i < t`, the layer of index `i` of
   the composition chain of `B` has `q^{B_{t-1-i}}` elements;
4. if `F^{m+1}` is an `E`-vector space and `E^×` normalizes the image of the composition chain of
   `B` under some `P ∈ GL_{m+1}(F)`, then `f` divides every block size of `B`;
5. if moreover `B` has `e · dim_E F^{m+1}` blocks, all of size `f`, then `E^×` normalizes the
   image of the composition chain of `B` under some `P ∈ GL_{m+1}(F)`. -/
def SubfieldStandardChainStatement : Prop :=
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (V : Type uV) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
      (L : LatticeChain 𝒪[F] F V), (∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) →
      ∀ t : ℤ, ∃ c : ℕ, Nat.card (L.Layer t) = Nat.card 𝓀[F] ^ (subfieldResidueDegree F E * c)) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (V : Type uV) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
      [FiniteDimensional F V] [Nontrivial V],
      ∃ M : LatticeChain 𝒪[F] F V, (∀ a : Eˣ, subfieldUnits F E V a ∈ M.stabilizer) ∧
        M.period = subfieldRamificationIndex F E * Module.finrank E V ∧
        ∀ t, Nat.card (M.Layer t) = Nat.card 𝓀[F] ^ subfieldResidueDegree F E) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      (B : BlockShape (m + 1)) (i : Fin B.length),
      Nat.card ((compositionChain hϖ B).Layer ((i : ℕ) : ℤ)) = Nat.card 𝓀[F] ^ B.size i.rev) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
      (B : BlockShape (m + 1)) (P : (Module.End F (Fin (m + 1) → F))ˣ),
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        ((compositionChain hϖ B).mapUnit P).stabilizer) →
      ∀ j : Fin B.length, subfieldResidueDegree F E ∣ B.size j) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
      (B : BlockShape (m + 1)),
      B.length = subfieldRamificationIndex F E * Module.finrank E (Fin (m + 1) → F) →
      (∀ j, B.size j = subfieldResidueDegree F E) →
      ∃ P : (Module.End F (Fin (m + 1) → F))ˣ, ∀ a : Eˣ,
        subfieldUnits F E (Fin (m + 1) → F) a ∈ ((compositionChain hϖ B).mapUnit P).stabilizer)

theorem subfieldStandardChain : SubfieldStandardChainStatement.{uF, uE, uV} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ _ E _ _ _ V _ _ _ _ L hL t
    exact exists_natCard_layer_eq_pow L hL t
  · intro F _ _ _ _ E _ _ _ V _ _ _ _ _ _
    exact exists_complete_chain
  · intro F _ _ _ _ ϖ hϖ m B i
    exact natCard_layer_compositionChain hϖ B i
  · intro F _ _ _ _ E _ _ _ ϖ hϖ m _ _ B P hP j
    exact subfieldResidueDegree_dvd_size hϖ B P hP j
  · intro F _ _ _ _ E _ _ _ ϖ hϖ m _ _ B hlen hsize
    exact exists_mapUnit_compositionChain_normalized hϖ B hlen hsize

end Langlands.BaseChange
