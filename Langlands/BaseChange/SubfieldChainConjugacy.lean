import Langlands.BushnellKutzko.RelativeSplittingAdapted
import Langlands.BushnellKutzko.FundamentalStratumLevelCore
import Langlands.BushnellKutzko.SubfieldLayerObstructions
import Langlands.BaseChange.CompositionParahoric
import Langlands.BushnellKutzko.SimpleTypesOverCharacterResidue

/-! # Conjugacy of lattice chains normalized by a field

Let `E/F` be a finite extension of non-archimedean local fields acting on `V`. Two
`𝔬_F`-lattice chains in `V` normalized by `E^×` with the same period over `𝔬_E` and layers of the
same sizes are conjugate under `Aut_E(V)`. In particular, if a chain normalized by `E^×` and its
image under some `P ∈ Aut_F(V)` are both normalized by `E^×`, then `P = g u` with `g` an
`E`-linear automorphism and `u` in the unit group of the chain. For the composition chain of a
block shape this is the conclusion of the lemma of Waldspurger VI 3. -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BaseChange

universe uF uE uV

namespace SubfieldChainConjugacy

open Langlands.BushnellKutzko Langlands.BushnellKutzko.RelativeSplitting

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- The period over the integers of `E` times the ramification index of `E/F` is the period. -/
theorem subfieldChain_period_mul_ramification (L : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    ((L.subfieldChain E hL).period : ℤ) * (subfieldRamificationIndex F E : ℤ) = L.period := by
  exact_mod_cast L.subfieldChain_period_mul_ramification hL

/-- Two chains normalized by `E^×` with the same period over `𝔬_E` give every nonzero scalar
of `E` the same shift. -/
theorem shift_eq_of_period_eq (L L' : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ L'.stabilizer)
    (hper : (L.subfieldChain E hL).period = (L'.subfieldChain E hL').period) {a : E}
    (ha : a ≠ 0) :
    StratumEquivalence.shift L hL a = StratumEquivalence.shift L' hL' a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  obtain ⟨n, u, hu, hs'⟩ := exists_factorization L' hL' hϖ ha
  have hu0 : ((u : subfieldIntegers F E) : E) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  have hϖ0 : (ϖ : E) ^ n ≠ 0 := zpow_ne_zero _ (fun h => hϖ.ne_zero (Subtype.ext h))
  have hunit : StratumEquivalence.shift L hL ((u : subfieldIntegers F E) : E) = 0 := by
    have h0 := L.fieldShift_integerUnit E hL u
    have h1 := shift_units L hL (subfieldIntegerUnits E u)
    change StratumEquivalence.shift L hL (((u : subfieldIntegers F E) : E)) = _ at h1
    change (L.fieldShift E hL (subfieldIntegerUnits E u)).toAdd = 0 at h0
    rw [h1, h0]
  rw [hs', hu, shift_mul L hL hu0 hϖ0, hunit, shift_zpow L hL hϖ, zero_add, hper]

/-- For a splitting `E`-basis with indices in `[0, e)`, the layer of index `t ∈ [0, e)` has
`|k_E|^c` elements, where `c` is the number of basis vectors of index `t`. -/
theorem natCard_layer (L : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) {π : 𝒪[F]} (hπ : Irreducible π)
    {ι : Type*} [Fintype ι] {w : Module.Basis ι E V} (hw : Splits E L w)
    (hrange : ∀ j, 0 ≤ L.index hπ (w j) ∧
      L.index hπ (w j) < ((L.subfieldChain E hL).period : ℤ))
    {t : ℤ} (ht0 : 0 ≤ t) (ht : t < ((L.subfieldChain E hL).period : ℤ)) :
    Nat.card ((L.subfieldChain E hL).Layer t) =
      Nat.card (ResidueField (subfieldIntegers F E)) ^
        Nat.card {j : ι // L.index hπ (w j) = t} := by
  classical
  have hsep : ∀ j, (((L.subfieldChain E hL).period : ℤ) ∣ L.index hπ (w j) - t) →
      L.index hπ (w j) = t := by
    intro j hdvd
    have h1 := hrange j
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  rw [Nat.card_congr (layerBasis L hL hπ hw t hsep).equivFun.toEquiv, Nat.card_fun]

/-- Two chains normalized by `E^×` with the same period over `𝔬_E` and layers of the same
cardinalities are conjugate under an `E`-linear automorphism. -/
theorem exists_linearEquiv_of_natCard_layer (L L' : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ L'.stabilizer)
    (hper : (L.subfieldChain E hL).period = (L'.subfieldChain E hL').period)
    (hcard : ∀ t, Nat.card ((L.subfieldChain E hL).Layer t) =
      Nat.card ((L'.subfieldChain E hL').Layer t)) :
    ∃ g : V ≃ₗ[E] V, ∀ t v, v ∈ L.lattice t ↔ g v ∈ L'.lattice t := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨n, w, hw, -, hr⟩ := exists_normalized_basis L hL hπ L hL
  obtain ⟨n', w', hw', -, hr'⟩ := exists_normalized_basis L' hL' hπ L' hL'
  have : Finite (ResidueField (subfieldIntegers F E)) := L.finite_subfieldResidueField E
  have hq : 2 ≤ Nat.card (ResidueField (subfieldIntegers F E)) := Finite.one_lt_card
  have he' : ((L'.subfieldChain E hL').period : ℤ) = ((L.subfieldChain E hL).period : ℤ) := by
    rw [hper]
  have hcount : ∀ t : ℤ, Nat.card {j : Fin n // L.index hπ (w j) = t} =
      Nat.card {j : Fin n' // L'.index hπ (w' j) = t} := by
    intro t
    by_cases ht : 0 ≤ t ∧ t < ((L.subfieldChain E hL).period : ℤ)
    · apply Nat.pow_right_injective hq
      change Nat.card (ResidueField (subfieldIntegers F E)) ^ _ =
        Nat.card (ResidueField (subfieldIntegers F E)) ^ _
      rw [← natCard_layer L hL hπ hw hr ht.1 ht.2,
        ← natCard_layer L' hL' hπ hw' hr' ht.1 (he' ▸ ht.2), hcard t]
    · have h1 : IsEmpty {j : Fin n // L.index hπ (w j) = t} :=
        ⟨fun j => ht ⟨j.2 ▸ (hr j.1).1, j.2 ▸ (hr j.1).2⟩⟩
      have h2 : IsEmpty {j : Fin n' // L'.index hπ (w' j) = t} :=
        ⟨fun j => ht ⟨j.2 ▸ (hr' j.1).1, he' ▸ j.2 ▸ (hr' j.1).2⟩⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  let σ : Fin n ≃ Fin n' :=
    Equiv.ofFiberEquiv (f := fun j => L.index hπ (w j)) (g := fun j => L'.index hπ (w' j))
      fun t => Classical.choice (Finite.card_eq.mp (hcount t))
  have hσ (j : Fin n) : L'.index hπ (w' (σ j)) = L.index hπ (w j) :=
    Equiv.ofFiberEquiv_map (f := fun j => L.index hπ (w j))
      (g := fun j => L'.index hπ (w' j)) _ j
  let w'' : Module.Basis (Fin n) E V := w'.reindex σ.symm
  have hw''_apply (j : Fin n) : w'' j = w' (σ j) := by
    simp only [w'', Module.Basis.reindex_apply, Equiv.symm_symm]
  have hw'' : Splits E L' w'' := by
    have h := Splits.reindex L' hw' σ
    have hfun : (⇑w'' : Fin n → V) = ⇑w' ∘ ⇑σ := funext hw''_apply
    rw [hfun]
    exact h
  let g : V ≃ₗ[E] V := w.repr.trans w''.repr.symm
  have hrepr (v : V) : w''.repr (g v) = w.repr v := by
    simp only [g, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine ⟨g, fun t v => ?_⟩
  rw [mem_lattice_iff L hw, mem_lattice_iff L' hw'', hrepr]
  refine forall_congr' fun j => ?_
  by_cases hc : w.repr v j = 0
  · simp only [hc, zero_smul, Submodule.zero_mem]
  · rw [smul_mem_iff L hL hπ hc (w.ne_zero j) t, smul_mem_iff L' hL' hπ hc (w''.ne_zero j) t,
      hw''_apply, hσ, shift_eq_of_period_eq L L' hL hL' hper hc]

/-- An additive bijection matching the lattices of two chains normalized by `E^×` matches the
cardinalities of their layers over `𝔬_E`. -/
theorem natCard_layer_eq_of_addEquiv (L L' : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ L'.stabilizer) (h : V ≃+ V)
    (hh : ∀ t v, v ∈ L.lattice t ↔ h v ∈ L'.lattice t) (t : ℤ) :
    Nat.card ((L.subfieldChain E hL).Layer t) = Nat.card ((L'.subfieldChain E hL').Layer t) := by
  let e : (L.subfieldChain E hL).lattice t ≃ (L'.subfieldChain E hL').lattice t :=
    { toFun := fun x => ⟨h x, (hh t x).1 x.2⟩
      invFun := fun y => ⟨h.symm y, (hh t _).2 (by rw [AddEquiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (h.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (h.apply_symm_apply y) }
  refine Nat.card_congr (Quotient.congr e fun x y => ?_)
  rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
  change ((x : V) - y ∈ L.lattice (t + 1)) ↔ (h x - h y ∈ L'.lattice (t + 1))
  rw [← map_sub]
  exact hh (t + 1) _

/-- If a chain and its image under `P ∈ Aut_F(V)` are both normalized by `E^×`, they are
conjugate under an `E`-linear automorphism. -/
theorem exists_linearEquiv_mapUnit (L : LatticeChain 𝒪[F] F V) (P : (Module.End F V)ˣ)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (hP : ∀ a : Eˣ, subfieldUnits F E V a ∈ (L.mapUnit P).stabilizer) :
    ∃ g : V ≃ₗ[E] V, ∀ t v, v ∈ L.lattice t ↔ g v ∈ (L.mapUnit P).lattice t := by
  refine exists_linearEquiv_of_natCard_layer L (L.mapUnit P) hL hP ?_ ?_
  · have h1 := subfieldChain_period_mul_ramification L hL
    have h2 := subfieldChain_period_mul_ramification (L.mapUnit P) hP
    rw [L.period_mapUnit P, ← h1] at h2
    have hr : (subfieldRamificationIndex F E : ℤ) ≠ 0 := by
      exact_mod_cast (L.subfieldRamificationIndex_pos E hL).ne'
    exact_mod_cast (Int.eq_of_mul_eq_mul_right hr h2).symm
  · refine natCard_layer_eq_of_addEquiv L (L.mapUnit P) hL hP
      (LinearMap.GeneralLinearGroup.toLinearEquiv P).toAddEquiv fun t v => ?_
    rw [L.mem_mapUnit_lattice P]
    change v ∈ L.lattice t ↔ ((P⁻¹ : (Module.End F V)ˣ) : Module.End F V) ((P : Module.End F V) v) ∈
      L.lattice t
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

/-- If a chain and its image under `P ∈ Aut_F(V)` are both normalized by `E^×`, then
`P = g u` with `g` an `E`-linear automorphism and `u` in the unit group `U(𝔄)` of the chain. -/
theorem exists_linearEquiv_mul_mem_unitFiltration_zero (L : LatticeChain 𝒪[F] F V)
    (P : (Module.End F V)ˣ) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
    (hP : ∀ a : Eˣ, subfieldUnits F E V a ∈ (L.mapUnit P).stabilizer) :
    ∃ (g : V ≃ₗ[E] V) (u : (Module.End F V)ˣ), u ∈ L.unitFiltration 0 ∧
      P = LinearMap.GeneralLinearGroup.ofLinearEquiv (g.restrictScalars F) * u := by
  obtain ⟨g, hg⟩ := exists_linearEquiv_mapUnit L P hL hP
  let G : (Module.End F V)ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv (g.restrictScalars F)
  have hG (v : V) : (G : Module.End F V) v = g v := rfl
  have hx : ∀ t v, v ∈ L.lattice t ↔ ((P⁻¹ * G : (Module.End F V)ˣ) : Module.End F V) v ∈
      L.lattice t := by
    intro t v
    rw [hg t v, L.mem_mapUnit_lattice P, Units.val_mul, Module.End.mul_apply, hG]
  have hmem : P⁻¹ * G ∈ L.unitFiltration 0 := by
    rw [L.mem_unitFiltration_zero, L.mem_order_iff_mem_endFiltration,
      L.mem_order_iff_mem_endFiltration]
    refine ⟨fun i v hv => ?_, fun i v hv => ?_⟩
    · rw [add_zero]
      exact (hx i v).1 hv
    · rw [add_zero]
      refine (hx i _).2 ?_
      rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
      exact hv
  refine ⟨g, (P⁻¹ * G)⁻¹, inv_mem hmem, ?_⟩
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

end SubfieldChainConjugacy

open SubfieldChainConjugacy Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
open Langlands.GeneralLinear

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Waldspurger VI 3, conclusion: let `E` act `F`-linearly on `F^n` so that `E^×` normalizes the
composition chain of a block shape `B`, and let `g ∈ GL_n(F)` be such that `E^×` also
normalizes its image under `g`. Then `g = g' u` with `g'` an `E`-linear automorphism and
`u ∈ J0 F (blkOf B)`. -/
theorem exists_linearEquiv_mul_mem_J0 {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}
    [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
    (B : Langlands.GeneralLinear.BlockShape (m + 1)) (g : GL (Fin (m + 1)) F)
    (hB : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      (compositionChain hϖ B).stabilizer)
    (hg : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      ((compositionChain hϖ B).mapUnit (Matrix.GeneralLinearGroup.toLin g)).stabilizer) :
    ∃ (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F)) (u : GL (Fin (m + 1)) F),
      u ∈ J0 F (blkOf B) ∧
      Matrix.GeneralLinearGroup.toLin g =
        LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F) *
          Matrix.GeneralLinearGroup.toLin u := by
  obtain ⟨g', u, hu, hP⟩ :=
    exists_linearEquiv_mul_mem_unitFiltration_zero (compositionChain hϖ B)
      (Matrix.GeneralLinearGroup.toLin g) hB hg
  refine ⟨g', Matrix.GeneralLinearGroup.toLin.symm u, ?_, ?_⟩
  · rw [← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ B, MulEquiv.apply_symm_apply]
    exact hu
  · rw [MulEquiv.apply_symm_apply]
    exact hP

/-- Conjugacy of lattice chains normalized by a field (the conclusion of the lemma of
Waldspurger VI 3, with chain compatibility of the `E`-structure replaced by the hypothesis that
`E^×` normalizes the chain):

1. two `𝔬_F`-lattice chains in `V` normalized by `E^×`, with the same period over `𝔬_E` and
   layers over `𝔬_E` of the same cardinalities, are conjugate under an `E`-linear automorphism;
2. if a chain and its image under `P ∈ Aut_F(V)` are both normalized by `E^×`, then `P = g u`
   with `g` an `E`-linear automorphism and `u` in the unit group of the chain;
3. if `E^×` normalizes the composition chain of a block shape `B` of `m + 1` and its image under
   `g ∈ GL_{m+1}(F)`, then `g = g' u` with `g'` an `E`-linear automorphism of `F^{m+1}` and
   `u ∈ J0 F (blkOf B)`. -/
def SubfieldChainConjugacyStatement : Prop :=
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (V : Type uV) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
      (L L' : LatticeChain 𝒪[F] F V)
      (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
      (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ L'.stabilizer),
      (L.subfieldChain E hL).period = (L'.subfieldChain E hL').period →
      (∀ t, Nat.card ((L.subfieldChain E hL).Layer t) =
        Nat.card ((L'.subfieldChain E hL').Layer t)) →
      ∃ g : V ≃ₗ[E] V, ∀ t v, v ∈ L.lattice t ↔ g v ∈ L'.lattice t) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (V : Type uV) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
      (L : LatticeChain 𝒪[F] F V) (P : (Module.End F V)ˣ),
      (∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) →
      (∀ a : Eˣ, subfieldUnits F E V a ∈ (L.mapUnit P).stabilizer) →
      ∃ (g : V ≃ₗ[E] V) (u : (Module.End F V)ˣ), u ∈ L.unitFiltration 0 ∧
        P = LinearMap.GeneralLinearGroup.ofLinearEquiv (g.restrictScalars F) * u) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
      (B : Langlands.GeneralLinear.BlockShape (m + 1)) (g : GL (Fin (m + 1)) F),
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        (compositionChain hϖ B).stabilizer) →
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        ((compositionChain hϖ B).mapUnit (Matrix.GeneralLinearGroup.toLin g)).stabilizer) →
      ∃ (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F)) (u : GL (Fin (m + 1)) F),
        u ∈ J0 F (blkOf B) ∧
        Matrix.GeneralLinearGroup.toLin g =
          LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F) *
            Matrix.GeneralLinearGroup.toLin u)

theorem subfieldChainConjugacy : SubfieldChainConjugacyStatement.{uF, uE, uV} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ _ _ E _ _ _ V _ _ _ _ L L' hL hL' hper hcard
    exact exists_linearEquiv_of_natCard_layer L L' hL hL' hper hcard
  · intro F _ _ _ _ E _ _ _ V _ _ _ _ L P hL hP
    exact exists_linearEquiv_mul_mem_unitFiltration_zero L P hL hP
  · intro F _ _ _ _ E _ _ _ ϖ hϖ m _ _ B g hB hg
    exact exists_linearEquiv_mul_mem_J0 hϖ B g hB hg

end Langlands.BaseChange
