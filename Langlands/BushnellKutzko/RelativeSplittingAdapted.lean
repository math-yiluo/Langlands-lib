import Langlands.BushnellKutzko.RelativeSplittingLayers
import Langlands.BushnellKutzko.SimpleTypes

/-! # Adapted splitting bases of two chains normalized by one field

Two lattice chains `𝓛`, `𝓛'` normalized by `E` have a common relative splitting basis indexed
by `Fin f × Fin e`, where `e` is the period of `𝓛` over the integers of `E` and `f` the
dimension of its layers: the vector `w (a, i)` has index `i` in `𝓛`, and in each block `i`
the indices in `𝓛'` are antitone in `a`. For such a basis the layer reduction of an
`E`-linear unit of the order of `𝓛` is computed from the residues of its diagonal blocks.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators

namespace Langlands.BushnellKutzko.RelativeSplitting

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

/-- Two chains normalized by `E` have a common relative splitting basis whose indices in the
first chain lie in `[0, e)`. -/
theorem exists_normalized_basis (𝓛' : LatticeChain 𝒪[F] F V)
    (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛'.stabilizer) :
    ∃ (n : ℕ) (w : Module.Basis (Fin n) E V), Splits E 𝓛 w ∧ Splits E 𝓛' w ∧
      ∀ j, 0 ≤ 𝓛.index hπ (w j) ∧
        𝓛.index hπ (w j) < ((𝓛.subfieldChain E hL).period : ℤ) := by
  classical
  obtain ⟨n, w₀, h, h'⟩ := PureApproximation.exists_relSplits_basis_both 𝓛 𝓛' hL hL'
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝔬E
  have hpos : (0 : ℤ) < ((𝓛.subfieldChain E hL).period : ℤ) := by
    exact_mod_cast (𝓛.subfieldChain E hL).period_pos
  let m : Fin n → ℤ := fun j =>
    -(𝓛.index hπ (w₀ j) / ((𝓛.subfieldChain E hL).period : ℤ))
  let u : Fin n → Eˣ := fun j => subfieldIntegerUnit E hϖ.ne_zero ^ m j
  let w := w₀.unitsSMul u
  have hfun : (⇑w : Fin n → V) = fun j => ((u j : Eˣ) : E) • w₀ j := by
    funext j
    rw [Module.Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨n, w, ?_, ?_, ?_⟩
  · rw [hfun]
    exact Splits.smul 𝓛 (splits_of_relSplits 𝓛 h) _
  · rw [hfun]
    exact Splits.smul 𝓛' (splits_of_relSplits 𝓛' h') _
  · intro j
    have hval : ((u j : Eˣ) : E) = (ϖ : E) ^ m j := by
      simp only [u, Units.val_zpow_eq_zpow_val, subfieldIntegerUnit_val]
    have hidx : 𝓛.index hπ (w j) = 𝓛.index hπ (w₀ j) +
        m j * ((𝓛.subfieldChain E hL).period : ℤ) := by
      rw [congrFun hfun j, index_smul 𝓛 hL hπ (u j).ne_zero (w₀.ne_zero j), hval,
        shift_zpow 𝓛 hL hϖ]
    have h4 : 𝓛.index hπ (w₀ j) + m j * ((𝓛.subfieldChain E hL).period : ℤ) =
        𝓛.index hπ (w₀ j) % ((𝓛.subfieldChain E hL).period : ℤ) := by
      rw [Int.emod_def]
      simp only [m]
      ring
    rw [hidx, h4]
    exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩

section Adapted

variable {e f : ℕ}

/-- **Adapted common splitting basis.** Let `𝓛`, `𝓛'` be normalized by `E`, let `e` be the
period of `𝓛` over the integers of `E` and suppose its layers `L_i / L_{i+1}`, `0 ≤ i < e`,
have dimension `f`. Then there is an `E`-basis `w` indexed by `Fin f × Fin e` splitting both
chains with `ν_𝓛(w (a, i)) = i`, and with `a ↦ ν_𝓛'(w (a, i))` antitone for every `i`. -/
theorem exists_adaptedBasis (𝓛' : LatticeChain 𝒪[F] F V)
    (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛'.stabilizer)
    (he : e = (𝓛.subfieldChain E hL).period)
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))) :
    ∃ w : Module.Basis (Fin f × Fin e) E V, Splits E 𝓛 w ∧ Splits E 𝓛' w ∧
      (∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ)) ∧
      ∀ i, Antitone fun a => 𝓛'.index hπ (w (a, i)) := by
  classical
  obtain ⟨n, w₁, hs, hs', hrange⟩ := exists_normalized_basis 𝓛 hL hπ 𝓛' hL'
  have hlt (j : Fin n) : (𝓛.index hπ (w₁ j)).toNat < e := by
    have h1 := hrange j
    rw [he]
    omega
  let g : Fin n → Fin e := fun j => ⟨(𝓛.index hπ (w₁ j)).toNat, hlt j⟩
  have hg (j : Fin n) : 𝓛.index hπ (w₁ j) = ((g j : ℕ) : ℤ) := by
    have h1 := (hrange j).1
    simp only [g]
    omega
  have hsep (i : Fin e) (j : Fin n) :
      (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w₁ j) - ((i : ℕ) : ℤ)) →
        𝓛.index hπ (w₁ j) = ((i : ℕ) : ℤ) := by
    intro hdvd
    have h1 := hrange j
    have hi : ((i : ℕ) : ℤ) < ((𝓛.subfieldChain E hL).period : ℤ) := by
      rw [← he]
      exact_mod_cast i.2
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  have hcard (i : Fin e) : Fintype.card {j : Fin n // g j = i} = f := by
    have e1 : {j : Fin n // g j = i} ≃ {j : Fin n // 𝓛.index hπ (w₁ j) = ((i : ℕ) : ℤ)} :=
      Equiv.subtypeEquivRight fun j => by
        rw [hg j]
        constructor
        · intro h
          rw [h]
        · intro h
          exact Fin.ext (by exact_mod_cast h)
    rw [Fintype.card_congr e1,
      ← Module.finrank_eq_card_basis (layerBasis 𝓛 hL hπ hs _ (hsep i)),
      Module.finrank_eq_card_basis (b i), Fintype.card_fin]
  let β₀ (i : Fin e) : Fin f ≃ {j : Fin n // g j = i} :=
    (Fintype.equivFinOfCardEq (hcard i)).symm
  let β (i : Fin e) : Fin f ≃ {j : Fin n // g j = i} :=
    (Tuple.sort fun a => -(𝓛'.index hπ (w₁ (β₀ i a)))).trans (β₀ i)
  have hβ (i : Fin e) : Antitone fun a => 𝓛'.index hπ (w₁ (β i a)) := by
    intro a c hac
    have h1 := Tuple.monotone_sort (fun a => -(𝓛'.index hπ (w₁ (β₀ i a)))) hac
    simp only [Function.comp_apply, neg_le_neg_iff] at h1
    exact h1
  let Φ : Fin f × Fin e ≃ Fin n :=
    (Equiv.prodComm (Fin f) (Fin e)).trans
      ((Equiv.sigmaEquivProd (Fin e) (Fin f)).symm.trans
        ((Equiv.sigmaCongrRight β).trans (Equiv.sigmaFiberEquiv g)))
  have hΦ (a : Fin f) (i : Fin e) : Φ (a, i) = (β i a : Fin n) := rfl
  let w := w₁.reindex Φ.symm
  have hfun : (⇑w : Fin f × Fin e → V) = w₁ ∘ Φ := by
    funext p
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    rfl
  have hwa (a : Fin f) (i : Fin e) : w (a, i) = w₁ (β i a) := by
    rw [congrFun hfun (a, i), Function.comp_apply, hΦ]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact Splits.reindex 𝓛 hs Φ
  · rw [hfun]
    exact Splits.reindex 𝓛' hs' Φ
  · intro a i
    rw [hwa, hg, (β i a).2]
  · intro i a c hac
    change 𝓛'.index hπ (w (c, i)) ≤ 𝓛'.index hπ (w (a, i))
    rw [hwa, hwa]
    exact hβ i hac

variable {w : Module.Basis (Fin f × Fin e) E V} (hw : Splits E 𝓛 w)
  (he : e = (𝓛.subfieldChain E hL).period)
  (hν : ∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ))

include he hν in
theorem adapted_sep (i : Fin e) (j : Fin f × Fin e) :
    (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w j) - ((i : ℕ) : ℤ)) →
      𝓛.index hπ (w j) = ((i : ℕ) : ℤ) := by
  intro hdvd
  obtain ⟨a, i'⟩ := j
  rw [hν a i'] at hdvd ⊢
  have hi : ((i : ℕ) : ℤ) < ((𝓛.subfieldChain E hL).period : ℤ) := by
    rw [← he]
    exact_mod_cast i.2
  have hi' : ((i' : ℕ) : ℤ) < ((𝓛.subfieldChain E hL).period : ℤ) := by
    rw [← he]
    exact_mod_cast i'.2
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- The basis of the layer `L_i / L_{i+1}` given by the classes of the vectors `w (a, i)` of
an adapted splitting basis. -/
def adaptedLayerBasis (i : Fin e) :
    Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)) :=
  (layerBasis 𝓛 hL hπ hw ((i : ℕ) : ℤ) (adapted_sep 𝓛 hL hπ he hν i)).reindex
    { toFun := fun j => j.1.1
      invFun := fun a => ⟨(a, i), hν a i⟩
      left_inv := fun j => by
        obtain ⟨⟨a, i'⟩, hj⟩ := j
        have h1 : ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) := (hν a i').symm.trans hj
        have h2 : i' = i := Fin.ext (by exact_mod_cast h1)
        subst h2
        rfl
      right_inv := fun _ => rfl }

theorem adaptedLayerBasis_apply (i : Fin e) (a : Fin f) :
    adaptedLayerBasis 𝓛 hL hπ hw he hν i a =
      (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1) (w (a, i))
        ((𝓛.mem_iff_le_index hπ (w.ne_zero (a, i)) _).2 (hν a i).ge) := by
  rw [adaptedLayerBasis, Module.Basis.reindex_apply, layerBasis_apply]
  rfl

section Reduction

/-- The matrix of the classes of the vectors `w (a, i)` in the basis `b i` of the layer
`L_i / L_{i+1}`. -/
def transitionMatrix
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (i : Fin e) : Matrix (Fin f) (Fin f) kE :=
  (b i).toMatrix (adaptedLayerBasis 𝓛 hL hπ hw he hν i)

/-- The inverse of `transitionMatrix`. -/
def transitionInv
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (i : Fin e) : Matrix (Fin f) (Fin f) kE :=
  (adaptedLayerBasis 𝓛 hL hπ hw he hν i).toMatrix (b i)

theorem transitionMatrix_mul_inv
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (i : Fin e) :
    transitionMatrix 𝓛 hL hπ hw he hν b i * transitionInv 𝓛 hL hπ hw he hν b i = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip (b i) (adaptedLayerBasis 𝓛 hL hπ hw he hν i)

theorem transitionInv_mul
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (i : Fin e) :
    transitionInv 𝓛 hL hπ hw he hν b i * transitionMatrix 𝓛 hL hπ hw he hν b i = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip (adaptedLayerBasis 𝓛 hL hπ hw he hν i) (b i)

/-- The change of basis between the given basis `b i` of the layer `L_i / L_{i+1}` and the
classes of the vectors `w (a, i)`. -/
def transition
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (i : Fin e) : GeneralLinear f kE where
  val := transitionMatrix 𝓛 hL hπ hw he hν b i
  inv := transitionInv 𝓛 hL hπ hw he hν b i
  val_inv := transitionMatrix_mul_inv 𝓛 hL hπ hw he hν b i
  inv_val := transitionInv_mul 𝓛 hL hπ hw he hν b i

/-- **Layer reduction in an adapted basis.** Let `u` be an `E`-linear unit of the order of
`𝓛` with matrix `X` in the adapted basis `w`, and suppose the diagonal block `i` of `X` is the
integral matrix `Y`. Then the `i`-th component of the layer reduction of `u` is the conjugate
of the residue of `Y` by the change of basis `transition i`. -/
theorem layerReduction_mul_transition
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    (u : (𝓛.subfieldChain E hL).unitFiltration 0)
    (X : Matrix (Fin f × Fin e) (Fin f × Fin e) E)
    (hX : ((u : (Module.End E V)ˣ) : Module.End E V) = Matrix.toLin w w X) (i : Fin e)
    (Y : Matrix (Fin f) (Fin f) 𝔬E) (hY : ∀ a c, X (a, i) (c, i) = ((Y a c : 𝔬E) : E)) :
    ((φ u i : GeneralLinear f kE) : Matrix (Fin f) (Fin f) kE) *
        (transition 𝓛 hL hπ hw he hν b i : Matrix (Fin f) (Fin f) kE) =
      (transition 𝓛 hL hπ hw he hν b i : Matrix (Fin f) (Fin f) kE) * Y.map (residue 𝔬E) := by
  classical
  ext a₀ c
  have hmem (a : Fin f) : w (a, i) ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ) :=
    (𝓛.mem_iff_le_index hπ (w.ne_zero (a, i)) _).2 (hν a i).ge
  have humem : ((u : (Module.End E V)ˣ) : Module.End E V) (w (c, i)) ∈
      (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ) :=
    (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration u.2 _ (hmem c)
  have hspec := hφ u i (w (c, i)) (hmem c)
  -- the class of `u (w (c, i))`
  have hclass : (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
      (((u : (Module.End E V)ˣ) : Module.End E V) (w (c, i))) humem =
      ∑ a, residue 𝔬E (Y a c) • adaptedLayerBasis 𝓛 hL hπ hw he hν i a := by
    have hexp : ((u : (Module.End E V)ˣ) : Module.End E V) (w (c, i)) =
        ∑ j, X j (c, i) • w j := by
      rw [hX, Matrix.toLin_self]
    have hterm (j : Fin f × Fin e) : X j (c, i) • w j ∈ 𝓛.lattice ((i : ℕ) : ℤ) :=
      hw _ (fun j => X j (c, i)) (hexp ▸ humem) j
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin f × Fin e => ¬ j.2 = i),
        X j (c, i) • w j ∈ 𝓛.lattice (((i : ℕ) : ℤ) + 1) := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Finset.mem_filter] at hj
      refine smul_mem_succ 𝓛 hL hπ (adapted_sep 𝓛 hL hπ he hν i j) ?_ (hterm j)
      obtain ⟨a, i'⟩ := j
      rw [hν a i']
      intro h
      exact hj.2 (Fin.ext (by exact_mod_cast h))
    have hmain : ∑ j ∈ Finset.univ.filter (fun j : Fin f × Fin e => j.2 = i),
        X j (c, i) • w j = ∑ a, ((Y a c : 𝔬E) : E) • w (a, i) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ i (fun i' => X (a, i') (c, i) • w (a, i'))]
      simp only [Finset.mem_univ, ↓reduceIte, hY]
    have h1 : ∑ a, residue 𝔬E (Y a c) • adaptedLayerBasis 𝓛 hL hπ hw he hν i a =
        (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
          (∑ a, ((Y a c : 𝔬E) : E) • w (a, i))
          (Submodule.sum_mem _ fun a _ =>
            𝓛.subfieldInteger_smul_mem E hL _ (Y a c) (hmem a)) := by
      rw [← sum_intervalMk 𝓛 hL Finset.univ _ (fun a => ((Y a c : 𝔬E) : E) • w (a, i))
        (fun a => 𝓛.subfieldInteger_smul_mem E hL _ (Y a c) (hmem a))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [adaptedLayerBasis_apply]
      exact residue_smul_intervalMk 𝓛 hL (Y a c) (hmem a)
    rw [h1]
    refine ((𝓛.subfieldChain E hL).intervalMk_eq_iff _ _).mpr ?_
    change _ ∈ 𝓛.lattice (((i : ℕ) : ℤ) + 1)
    have h2 : ((u : (Module.End E V)ˣ) : Module.End E V) (w (c, i)) -
        ∑ a, ((Y a c : 𝔬E) : E) • w (a, i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin f × Fin e => ¬ j.2 = i), X j (c, i) • w j := by
      rw [hexp, ← hmain, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin f × Fin e => j.2 = i) (fun j => X j (c, i) • w j)]
      abel
    rw [h2]
    exact hrest
  have hlhs : (((φ u i : GeneralLinear f kE) : Matrix (Fin f) (Fin f) kE) *
      (transition 𝓛 hL hπ hw he hν b i : Matrix (Fin f) (Fin f) kE)) a₀ c =
      (b i).equivFun ((𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
        (((u : (Module.End E V)ˣ) : Module.End E V) (w (c, i))) humem) a₀ := by
    rw [hspec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    change (b i).repr (adaptedLayerBasis 𝓛 hL hπ hw he hν i c) k = _
    rw [adaptedLayerBasis_apply]
    rfl
  have hsum : (b i).equivFun
      (∑ a, residue 𝔬E (Y a c) • adaptedLayerBasis 𝓛 hL hπ hw he hν i a) =
      ∑ a, residue 𝔬E (Y a c) • (b i).equivFun (adaptedLayerBasis 𝓛 hL hπ hw he hν i a) := by
    change (b i).equivFun.toLinearMap _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.map_smul]
    rfl
  rw [hlhs, hclass, hsum, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

end Reduction

end Adapted

end Langlands.BushnellKutzko.RelativeSplitting
