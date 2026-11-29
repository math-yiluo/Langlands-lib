import Langlands.BushnellKutzko.SplitTypeJacquet.BlockChain
import Langlands.BushnellKutzko.LatticeChainLayers
import Langlands.BushnellKutzko.StratumExistence

/-! # Successive quotients in block coordinates -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko.LatticeChain

universe uF uV uI

section Membership

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π)
  {I : Type uI} [Fintype I] {e : ℕ} (a : I → Fin e)

/-- In the first period the coordinates are integral, with the coordinates that have
already jumped in the maximal ideal. -/
theorem mem_blockChain_firstPeriod (he : 0 < e) (ha : Function.Surjective a)
    {s : ℕ} (hs : s ≤ e) (v : I → F) :
    v ∈ (blockChain hπ a he ha).lattice (s : ℤ) ↔
      ∀ k, ValuativeRel.valuation F (v k) ≤ 1 ∧
        ((a k : ℕ) < s → ValuativeRel.valuation F (v k) < 1) := by
  rw [mem_blockChain]
  apply forall_congr'
  intro k
  by_cases hk : v k = 0
  · simp [hk, zero_lt_one]
  have hnonneg := mem_integer_iff_ordOf_nonneg hπ hk
  have hpos : ValuativeRel.valuation F (v k) < 1 ↔ 1 ≤ ordOf hπ (v k) := by
    constructor
    · intro h
      exact one_le_ordOf_of_mem_maximalIdeal hπ (s := ⟨v k, h.le⟩)
        ((ValuativeRel.valuation F).mem_maximalIdeal_iff.mpr h) hk
    · intro h
      let y : 𝒪[F] := ⟨v k, hnonneg.mpr (by omega)⟩
      have hy : y ∈ 𝓂[F] := by
        rw [IsLocalRing.mem_maximalIdeal]
        rintro ⟨u, hu⟩
        have hu' : ((u : 𝒪[F]) : F) = v k := congrArg Subtype.val hu
        have hz := ordOf_zpow_mul_unit hπ 0 u
        rw [zpow_zero, one_mul, hu'] at hz
        omega
      exact (ValuativeRel.valuation F).mem_maximalIdeal_iff.mp hy
  change (v k ≠ 0 → (s : ℤ) ≤ (a k : ℕ) + (e : ℤ) * ordOf hπ (v k)) ↔
    v k ∈ 𝒪[F] ∧ ((a k : ℕ) < s → ValuativeRel.valuation F (v k) < 1)
  simp only [hk, ne_eq, not_false_eq_true, true_implies, hnonneg, hpos]
  have ha' : ((a k : ℕ) : ℤ) < e := by exact_mod_cast (a k).isLt
  have he' : (0 : ℤ) ≤ e := by positivity
  constructor
  · intro h
    have ho : 0 ≤ ordOf hπ (v k) := by
      by_contra! hneg
      have hb := mul_le_mul_of_nonneg_left (show ordOf hπ (v k) ≤ -1 by omega) he'
      simp only [mul_neg, mul_one] at hb
      omega
    refine ⟨ho, fun hlt => ?_⟩
    by_contra! hn
    rw [show ordOf hπ (v k) = 0 by omega, mul_zero, add_zero] at h
    omega
  · rintro ⟨ho, hp⟩
    by_cases hlt : (a k : ℕ) < s
    · have hb := mul_le_mul_of_nonneg_left (hp hlt) he'
      rw [mul_one] at hb
      omega
    · have hb := mul_nonneg he' ho
      omega

end Membership

section Layers

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  (C : LatticeChain 𝒪[F] F V) {e : ℕ} {d : Fin e → ℕ}
  (f : V ≃ₗ[F] ((Σ i : Fin e, Fin (d i)) → F))
  (hC : ∀ s : ℕ, s ≤ e → ∀ v, v ∈ C.lattice (s : ℤ) ↔
    ∀ p, ValuativeRel.valuation F (f v p) ≤ 1 ∧
      ((p.1 : ℕ) < s → ValuativeRel.valuation F (f v p) < 1))
  (i : Fin e)

private def residueBlock : C.lattice ((i : ℕ) : ℤ) →ₗ[𝒪[F]] (Fin (d i) → 𝓀[F]) where
  toFun x k := residue 𝒪[F] ⟨f x ⟨i, k⟩, ((hC i i.isLt.le x).mp x.2 ⟨i, k⟩).1⟩
  map_add' x y := by
    ext k
    rw [Pi.add_apply, ← map_add]
    apply congrArg (residue 𝒪[F])
    exact Subtype.ext (congrFun (f.map_add (x : V) (y : V)) ⟨i, k⟩)
  map_smul' a x := by
    ext k
    rw [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, ResidueField.algebraMap_eq, ← map_mul]
    apply congrArg (residue 𝒪[F])
    apply Subtype.ext
    change f ((a : F) • (x : V)) ⟨i, k⟩ = (a : F) * f x ⟨i, k⟩
    rw [map_smul]
    rfl

private theorem residueBlock_eq_zero_iff (x : C.lattice ((i : ℕ) : ℤ)) :
    residueBlock C f hC i x = 0 ↔ (x : V) ∈ C.lattice (((i : ℕ) : ℤ) + 1) := by
  rw [← Nat.cast_succ, hC _ i.isLt]
  have hx := (hC i i.isLt.le x).mp x.2
  constructor
  · intro h p
    refine ⟨(hx p).1, fun hp => ?_⟩
    obtain ⟨j, k⟩ := p
    by_cases hj : (j : ℕ) < (i : ℕ)
    · exact (hx ⟨j, k⟩).2 hj
    · change (j : ℕ) < (i : ℕ) + 1 at hp
      have hji : j = i := Fin.ext (by omega)
      subst j
      have hk : residue 𝒪[F] ⟨f x ⟨i, k⟩, (hx ⟨i, k⟩).1⟩ = 0 :=
        congrFun h k
      exact (ValuativeRel.valuation F).mem_maximalIdeal_iff.mp ((residue_eq_zero_iff _).mp hk)
  · intro h
    funext k
    change residue 𝒪[F] ⟨f x ⟨i, k⟩, (hx ⟨i, k⟩).1⟩ = 0
    exact (residue_eq_zero_iff _).mpr
      ((ValuativeRel.valuation F).mem_maximalIdeal_iff.mpr ((h ⟨i, k⟩).2 (Nat.lt_succ_self _)))

private theorem residueBlock_surjective : Function.Surjective (residueBlock C f hC i) := by
  intro r
  classical
  choose a ha using fun k => residue_surjective (r k)
  let w : (Σ j : Fin e, Fin (d j)) → F := fun p =>
    if h : p.1 = i then (a (Fin.cast (congrArg d h) p.2) : F) else 0
  have hw : f.symm w ∈ C.lattice ((i : ℕ) : ℤ) := by
    apply (hC i i.isLt.le _).mpr
    intro p
    rw [LinearEquiv.apply_symm_apply]
    obtain ⟨j, k⟩ := p
    by_cases hj : j = i
    · subst j
      have hwk : w ⟨i, k⟩ = (a k : F) := by simp [w]
      rw [hwk]
      exact ⟨(a k).2, fun h => (lt_irrefl _ h).elim⟩
    · simp [w, hj, zero_lt_one]
  refine ⟨⟨f.symm w, hw⟩, ?_⟩
  funext k
  change residue 𝒪[F] (⟨f (f.symm w) ⟨i, k⟩, _⟩ : 𝒪[F]) = r k
  rw [← ha k]
  apply congrArg (residue 𝒪[F])
  exact Subtype.ext (by simp [w])

/-- The quotient at a block jump is the vector space of residues in that block. -/
def blockLayerEquiv : C.Layer ((i : ℕ) : ℤ) ≃ₗ[𝓀[F]] (Fin (d i) → 𝓀[F]) := by
  let q := C.intervalSubmodule ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
  let r := residueBlock C f hC i
  let rQ := q.liftQ r fun x hx => (residueBlock_eq_zero_iff C f hC i x).mpr hx
  apply (LinearEquiv.ofBijective rQ ⟨?_, ?_⟩).extendScalarsOfSurjective
    (by simpa only [ResidueField.algebraMap_eq] using residue_surjective (R := 𝒪[F]))
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x
    obtain ⟨v, hv, rfl⟩ := C.intervalMk_surjective _ _ x
    exact fun hr => (C.intervalMk_eq_zero_iff hv).mpr
      ((residueBlock_eq_zero_iff C f hC i ⟨v, hv⟩).mp hr)
  · intro y
    obtain ⟨x, hx⟩ := residueBlock_surjective C f hC i y
    exact ⟨Submodule.Quotient.mk x, hx⟩

/-- Evaluation in the block quotient is coordinatewise residue. -/
theorem blockLayerEquiv_intervalMk (v : V) (hv : v ∈ C.lattice ((i : ℕ) : ℤ))
    (k : Fin (d i)) :
    blockLayerEquiv C f hC i (C.intervalMk _ _ v hv) k =
      residue 𝒪[F] ⟨f v ⟨i, k⟩, ((hC i i.isLt.le v).mp hv ⟨i, k⟩).1⟩ :=
  rfl

/-- The inverse image of the coordinate basis under the block quotient equivalence. -/
def blockLayerBasis : Module.Basis (Fin (d i)) 𝓀[F] (C.Layer ((i : ℕ) : ℤ)) :=
  (Pi.basisFun 𝓀[F] (Fin (d i))).map (blockLayerEquiv C f hC i).symm

end Layers

end Langlands.BushnellKutzko.LatticeChain
