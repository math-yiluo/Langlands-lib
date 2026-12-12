import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.KPInducingScalarBound
import Langlands.Group.GL.PrincipalBlockFactorizationProof

/-! # Separation of powers of a first-block scalar modulo the center -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducingScalar

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ValuativeRel (valuation)
open Filter _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (m + 1))


theorem diagonal_nhds :
    letI := D.topology
    {k : σ.Extension | ∀ i, valuation F (projection σ k i i) = 1} ∈ 𝓝 (1 : σ.Extension) := by
  let := D.topology
  have hs : IsOpen {x : F | valuation F x = 1} := by
    simpa only [Valuation.restrict_eq_one_iff] using
      (Valuation.isOpen_sphere (v := valuation F) one_ne_zero)
  apply IsOpen.mem_nhds
  · simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact hs.preimage (((continuous_apply i).comp (continuous_apply i)).comp
      (Units.continuous_val.comp D.continuous_projection))
  · intro i
    simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem disjoint_powers [TopologicalSpace σ.Extension]
    (K : OpenSubgroup σ.Extension)
    (hK : ∀ k ∈ K, ∀ i, valuation F (projection σ k i i) = 1)
    (g : σ.Extension) (a : Fin B.length → Fˣ) (hg : projection σ g = B.blockScalar F a)
    (b c : Fin B.length) (hb : valuation F (a b : F) < 1) (hc : a c = 1) :
    Pairwise (Function.onFun Disjoint fun i : ℕ => Jacquet.centralCell K (g ^ i)) := by
  intro i j hij
  change Disjoint (Jacquet.centralCell K (g ^ i)) (Jacquet.centralCell K (g ^ j))
  by_contra hnd
  have hmem : QuotientGroup.mk (g ^ i) ∈ Jacquet.centralCell K (g ^ j) := by
    rw [← Jacquet.centralCell_eq_of_not_disjoint hnd]
    exact ⟨_, DoubleCoset.mem_doubleCoset.mpr ⟨1, K.one_mem, 1, K.one_mem, by simp⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := hmem
  obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  rw [QuotientGroup.eq] at he
  let z := (l * g ^ j * r)⁻¹ * g ^ i
  have hz : z ∈ Subgroup.center σ.Extension := he
  have hp := σ.right_mem_center hz
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hp
  obtain ⟨w, hw⟩ := hp
  have hw' : projection σ z = B.blockScalar F (fun _ => w) := by
    change scalar w = projection σ z at hw
    rw [← hw]
    apply Units.ext
    rw [B.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have heq : l⁻¹ * g ^ i = g ^ j * r * z := by dsimp [z]; group
  have heq' := congrArg (projection σ) heq
  simp only [map_mul, map_pow, hg, hw'] at heq'
  rw [← map_pow, ← map_pow] at heq'
  have heval (d : Fin B.length) : valuation F (a d : F) ^ i =
      valuation F (a d : F) ^ j * valuation F (w : F) := by
    let k := B.index d ⟨0, B.positive d⟩
    have he' := congrArg (fun x : GeneralLinear (m + 1) F => x k k) heq'
    dsimp only [k] at he'
    rw [B.mul_blockScalar_apply, B.mul_blockScalar_apply, B.blockScalar_mul_apply] at he'
    simpa only [map_mul, hK _ (K.inv_mem hl), hK _ hr, one_mul, mul_one,
      Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] using congrArg (valuation F) he'
  have hw1 := heval c
  simp only [hc, Units.val_one, map_one, one_pow, one_mul] at hw1
  have he1 := heval b
  rw [← hw1, mul_one] at he1
  exact hij ((pow_right_strictAnti₀ (show 0 < valuation F (a b : F) by
    exact pos_iff_ne_zero.mpr ((valuation F).ne_zero_iff.mpr (a b).ne_zero)) hb).injective he1)

/-- Uniqueness on the open cell holds even outside a compact subgroup. -/
theorem factor_unique :
    letI := D.topology
    ∀ l ∈ (kpOppositeParabolicTriple σ D hn B).U, ∀ x ∈ leviPreimage B σ,
    ∀ u ∈ (kpParabolicTriple σ D hn B).U, ∀ l' ∈ (kpOppositeParabolicTriple σ D hn B).U,
    ∀ x' ∈ leviPreimage B σ, ∀ u' ∈ (kpParabolicTriple σ D hn B).U,
      l * x * u = l' * x' * u' → l = l' ∧ x = x' ∧ u = u' := by
  let := D.topology
  have hsurj := projection_surjective σ
  have hker := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn (projection σ) hsurj σ.ker_projection_le_center hker).default
  let t := (oppositeBlockUnipotentSplitting B n hn hsurj σ.ker_projection_le_center hker).default
  change ∀ l ∈ t.val.range, ∀ x ∈ leviPreimage B σ, ∀ u ∈ s.val.range,
    ∀ l' ∈ t.val.range, ∀ x' ∈ leviPreimage B σ, ∀ u' ∈ s.val.range, _
  rintro _ ⟨l, rfl⟩ x hx _ ⟨u, rfl⟩ _ ⟨l', rfl⟩ x' hx' _ ⟨u', rfl⟩ he
  have hp := congrArg (projection σ) he
  simp only [map_mul, s.property, t.property] at hp
  have hinj := B.iwahoriProduct_injective F ⊤
  have heq := @hinj ⟨⟨l.val, trivial, l.property⟩, ⟨projection σ x, trivial, hx⟩,
      ⟨u.val, trivial, u.property⟩⟩
    ⟨⟨l'.val, trivial, l'.property⟩, ⟨projection σ x', trivial, hx'⟩,
      ⟨u'.val, trivial, u'.property⟩⟩ (Subtype.ext hp)
  simp only [Prod.mk.injEq] at heq
  have el : l = l' := by have hh := congrArg Subtype.val heq.1; exact Subtype.ext hh
  have eu : u = u' := by have hh := congrArg Subtype.val heq.2.2; exact Subtype.ext hh
  subst l' u'
  exact ⟨rfl, mul_left_cancel (mul_right_cancel he), rfl⟩

end Langlands.KazhdanPatterson.InducingScalar
