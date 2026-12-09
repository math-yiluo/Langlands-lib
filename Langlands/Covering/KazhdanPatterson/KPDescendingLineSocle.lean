import Langlands.Covering.KazhdanPatterson.KPDescendingLineBlock
import Langlands.Covering.KazhdanPatterson.KPPairDecomposition

/-! # The socle of the induction of a given tensor product of a centered descending line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

set_option maxHeartbeats 40000000 in
include hH hψ in
/-- **The socle of the induction of a centered descending line.** Let `ρ` be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r > 0` with a central
character of norm `|det| ^ (-c₀)`, let `t > 0` be such that some metaplectic tensor product of
`(ρ, ρ ν ^ t)` has reducible normalized induction, and let the exponents `b₀ - t i` (`i < m`) have
mean `c₀`. For every metaplectic tensor product `τ` of the descending line
`ρ ν ^ b₀, …, ρ ν ^ (b₀ - (m - 1) t)` (any comparison data, any compatible character `ωτ` of the
centre of the ambient cover), the
induction of `τ` has an irreducible socle `π` which is admissible and unitarizable and whose uniform
normalized Jacquet module is again a metaplectic tensor product of the line; every irreducible
genuine representation embedding in that induction is isomorphic to `π`. -/
theorem descendingLine_socle_of_tensor {r : ℕ} (h : 0 < r) {m : ℕ} (hm : 0 < m)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ₀ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀) (c₀ : ℝ)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ (-c₀))
    {t : ℝ} (ht : 0 < t)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D t ρ)))
    (b₀ : ℝ) (hsum : ∑ i : Fin m, (b₀ - t * ((i : ℕ) : ℝ) - c₀) = 0)
    (mτ : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m r h)
      (fun i => (KK) ((BlockShape.uniform m r h).size i)) H c) ((GG) (m * r))
      (MonoidHom.id _) ((BlockShape.uniform m r h).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) (m * r)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} ((GG) (m * r)) (D (m * r)).topology ε
      (BlockShape.uniform m r h))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform m r h) n ((GG) (m * r)) hn
      (D (m * r)) ε (fun i => (KK) ((BlockShape.uniform m r h).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform m r h).size i)) hm
      (fun i => kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((i : ℕ) : ℝ)) ρ) ωτ τ) :
    ∃ π : KPFamilyRep (KK) H c ε D (m * r),
      (letI := (D (m * r)).topology; π.obj.IsIrreducible) ∧
      (letI := (D (m * r)).topology; π.obj.IsAdmissible) ∧
      (letI := (D (m * r)).topology; IsUnitarizable π.obj.representation) ∧
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform m r h) n ((GG) (m * r)) hn
        (D (m * r)) ε (fun i => (KK) ((BlockShape.uniform m r h).size i)) H c mτ hA
        (fun i => D ((BlockShape.uniform m r h).size i)) hm
        (fun i => kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((i : ℕ) : ℝ)) ρ) ωτ
        ((kpNormalizedJacquet ((GG) (m * r)) (D (m * r)) hn ε
          (BlockShape.uniform m r h)).obj π) ∧
      (letI := (D (m * r)).topology
       letI := (D (m * r)).isTopologicalGroup
       ∀ L : KPFamilyRep (KK) H c ε D (m * r), L.obj.IsIrreducible →
        ∀ j : SmoothRep.pullback (kpWholeLeviEquiv ((GG) (m * r)) (D (m * r))) L.obj ⟶
          (kpLeviInduction ((GG) (m * r)) (D (m * r)) hn
            (Finset.subset_univ (BlockShape.leviRootSubsetEquiv (m * r)
              (BlockShape.uniform m r h)))).obj
            (SmoothRep.pullback (kpShapeLeviEquiv ((GG) (m * r)) (D (m * r))
              (BlockShape.leviRootSubsetEquiv (m * r) (BlockShape.uniform m r h))
              (kpRootShape_leviRootSubsetEquiv (m * r) (BlockShape.uniform m r h))) τ.obj),
          Function.Injective (SmoothRep.hom j) → Nonempty (L ≅ π)) := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let B := BlockShape.uniform m r h
  let N := m * r
  let : TopologicalSpace ((GG) N).Extension := (D N).topology
  let : IsTopologicalGroup ((GG) N).Extension := (D N).isTopologicalGroup
  let lam : Fin m → KPFamilyRep (KK) H c ε D r := fun i =>
    kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((i : ℕ) : ℝ)) ρ
  have hlam : ∀ i, (lam i).obj.IsIrreducible := fun i =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε _ ρ).mpr hirr
  have hlamq : ∀ i, IsKPQuasicuspidal ((GG) r) (D r) hn (lam i).obj.representation := fun i =>
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn _ ρ.obj.representation).mpr hq
  have hlamω : ∀ i, ∃ ω : Subgroup.center ((GG) r).Extension →* ℂˣ,
      ∀ (z : Subgroup.center ((GG) r).Extension) (v : (lam i).obj),
        (lam i).obj.representation (z : ((GG) r).Extension) v = (ω z : ℂ) • v := fun i =>
    exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) (lam i).obj (hlam i)
  -- its ambient central character is unitary
  let χl : Fin m → (Subgroup.center ((GG) r).Extension →* ℂˣ) := fun i =>
    kpLineTwistCentralCharacter H hn hA c hc ψ (b₀ - t * ((i : ℕ) : ℝ)) χ₀
  let sx : Fin m → ℝ := fun i => b₀ - t * ((i : ℕ) : ℝ) - c₀
  have hχl : ∀ i, (lam i).obj.HasCentralCharacter (χl i) := fun i =>
    kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D _ ρ χ₀ hχ₀
  have hNorm : HasBlockCentralNormExponents B (fun i => (KK) (B.size i)) H c χl sx := by
    intro i w
    refine (norm_kpLineTwistCentralCharacter H hn hA c hc ψ (b₀ - t * ((i : ℕ) : ℝ)) _ χ₀
      hnorm₀ w).trans ?_
    congr 1
    simp only [sx]
    ring
  have hs : ∑ i, (B.size i : ℝ) * sx i = 0 := by
    change ∑ i : Fin m, (r : ℝ) * (b₀ - t * ((i : ℕ) : ℝ) - c₀) = 0
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hωn : ∀ z, ‖(ωτ z : ℂ)‖ = 1 := fun z =>
    hτ.norm_character_eq_one_of_weighted_sum_eq_zero B n ((GG) N) hn (D N) ε
      (fun i => (KK) (B.size i)) H c mτ hA (fun i => D (B.size i)) hm χl hχl sx hNorm hs z
  -- the block scalars of the uniformizer
  let Bϖ := LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r))
  let zf : Fin m → ℂ := fun i =>
    (kpLineTwistCentralCharacter H hn hA c hc ψ (b₀ - t * ((i : ℕ) : ℝ)) χ₀
      ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ)
  have hzf := fun i : Fin m => kpLineTwist_coverScalarPower_centeredNorm H hn hA c hc ψ ε D ρ χ₀
    hχ₀ c₀ hnorm₀ (b₀ - t * ((i : ℕ) : ℝ))
  have hzn : ∀ i, ‖zf i‖ = Bϖ ^ (b₀ - t * ((i : ℕ) : ℝ) - c₀) := fun i => (hzf i).2
  have hzτ : ∀ (i : Fin m) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B ((GG) N)
        (fun i => (KK) (B.size i)) H c mτ n i (ϖ)) v = zf i • v := fun i =>
    hτ.blockScalarPower_action B n ((GG) N) hn (D N) ε (fun i => (KK) (B.size i)) H c mτ hA
      (fun i => D (B.size i)) hm i (ϖ) (zf i) (hzf i).1
  have hϖ := residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  have hnr : n * r ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
  have hB0 : 0 < Bϖ := AbsoluteValue.pos _ (pow_ne_zero _ (Units.ne_zero _))
  have hB1 : Bϖ < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) < 1
    rw [AbsoluteValue.map_pow]
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hϖ hnr
  have hzinj : Function.Injective zf := by
    intro i j hij
    have h1 : ‖zf i‖ = ‖zf j‖ := congrArg norm hij
    rw [hzn, hzn] at h1
    have hlog : Real.log Bϖ ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with h0 | h0 | h0 <;> linarith
    have h3 := congrArg Real.log h1
    rw [Real.log_rpow hB0, Real.log_rpow hB0] at h3
    have h4 := mul_right_cancel₀ hlog h3
    have h5 : t * ((i : ℕ) : ℝ) = t * ((j : ℕ) : ℝ) := by linarith
    have h6 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_left_cancel₀ ht.ne' h5
    exact Fin.ext (by exact_mod_cast h6)
  -- the transported tensor: cuspidal, with a regular central character
  have hAc := isKPStandardCuspidal_pullback_of_tensor' hn H c ε hA ((GG) N) (D N)
    (BlockShape.leviRootSubsetEquiv N B) B (kpRootShape_leviRootSubsetEquiv N B) hm
    (fun i => (KK) (B.size i)) mτ (fun i => D (B.size i)) lam hlamq ωτ τ hτ
  let A := SmoothRep.pullback (kpShapeLeviEquiv ((GG) N) (D N)
    (BlockShape.leviRootSubsetEquiv N B) (kpRootShape_leviRootSubsetEquiv N B)) τ.obj
  have hAirr : A.IsIrreducible := (smoothPullback_isIrreducible_iff _ τ.obj).mpr hτ.1
  obtain ⟨χ, -, hχ⟩ := exists_kpLeviCentralCharacter ((GG) N) (D N) hn
    (BlockShape.leviRootSubsetEquiv N B) A hAirr
  have hreg : IsKPUniformRegularCharacter h ((GG) N) χ :=
    isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible h ((GG) N)
      (fun i => (KK) (B.size i)) H c mτ (D N) τ.obj hτ.1 (ϖ) zf hzinj hzτ χ hχ
  obtain ⟨hfin, V, hV, -⟩ := kpUniformInduction_isIrreducibleSocle_of_regular h ((GG) N) (D N) hn
    A hAirr hAc χ hχ hreg
  -- every adjacent merge is reducible
  have hadj : ∀ (p : ℕ) (hp : p + 1 < m), ¬ ((kpLeviInduction ((GG) N) (D N) hn
      (kpUniform_roots_subset_adjacentMerge h hp)).obj A).IsIrreducible := by
    intro p hp
    have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq
      t (b₀ - t * ((p + 1 : ℕ) : ℝ)) hred
    have h₀ : (fun j : Fin (BlockShape.uniform 2 r h).length =>
        lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)
          ⟨0, Nat.zero_lt_two⟩ =
        kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((p + 1 : ℕ) : ℝ) + t) ρ := by
      change kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((p + 0 : ℕ) : ℝ)) ρ = _
      congr 1
      push_cast
      ring
    have h₁ : (fun j : Fin (BlockShape.uniform 2 r h).length =>
        lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)
          ⟨1, Nat.one_lt_two⟩ =
        kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((p + 1 : ℕ) : ℝ)) ρ := rfl
    obtain ⟨mB, ω₂, τ₂, hτ₂, hred₂⟩ := HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK)
      hn H c ε D hA h _ _
      (fun j : Fin (BlockShape.uniform 2 r h).length =>
        lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) h₀ h₁ hdesc
    have hz : zf ⟨p, by omega⟩ ≠ zf ⟨p + 1, hp⟩ := fun hz => by
      have := congrArg Fin.val (hzinj hz)
      simp at this
    exact not_isIrreducible_kpLeviInduction_adjacentMerge hζ H hH hn hA c hc ψ hψ ε D h hp lam
      hlam hlamω hlamq (ϖ) zf (fun i => (hzf i).1) hz mB ω₂ τ₂ hτ₂ hred₂ mτ ωτ τ hτ
  -- the only Jacquet profile of the socle is the identity
  have hprof : ∀ e : Equiv.Perm (Fin m), HasKPUniformProfile h ((GG) N) (D N) hn A V e →
      e = 1 := by
    intro e he
    apply perm_eq_one_of_adjacent_lt
    intro p hp
    exact HasKPUniformProfile.adjacent_lt_of_not_isIrreducible h ((GG) N) (D N) hn hp A hAirr
      hAc χ hχ hreg hfin V hV (hadj p hp) e he
  have hnorm : ∀ j : ℕ, 0 < j → j < m → ∀ e : Equiv.Perm (Fin m),
      HasKPUniformProfile h ((GG) N) (D N) hn A V e →
      ∏ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), ‖zf (e p)‖ < 1 := by
    intro j hj₀ hjm e he
    rw [hprof e he]
    simp only [Equiv.Perm.one_apply, hzn]
    rw [← Real.rpow_sum_of_pos hB0]
    apply Real.rpow_lt_one hB0.le hB1
    rw [sum_filter_val_lt_eq_sum_range hjm.le (fun i : ℕ => b₀ - t * (i : ℝ) - c₀)]
    exact sum_range_descendingLine_pos ht hsum hj₀ hjm
  -- unitarizability by the Casselman criterion
  have hV' := hV
  obtain ⟨hVirr, j, hj, -⟩ := hV'
  let ι : V ⟶ _ := SmoothRep.ofHom j
  obtain ⟨π, hπirr, hπadm, hπunit, ⟨hπV⟩⟩ :=
    exists_isUnitarizable_of_profileNorms_of_standardCuspidal h ((GG) N)
      (fun i => (KK) (B.size i)) H c mτ (D N) hn ε hm τ hAc hτ.1 zf hzτ χ hχ hreg ωτ hωn
      hτ.2.1 V hVirr ι hj hnorm
  -- the Jacquet module of the socle from geometric block scalars
  have hZ : IsIrreducibleSocle ((kpLeviInduction ((GG) N) (D N) hn
      (Finset.subset_univ (BlockShape.leviRootSubsetEquiv N B))).obj A).representation
      (SmoothRep.pullback (kpWholeLeviEquiv ((GG) N) (D N)) π.obj).representation :=
    IsIrreducibleSocle.of_targetEquiv hV (SmoothRep.equivOfIso hπV.symm)
  obtain ⟨z₁, hz₁0, hz₁⟩ := exists_coverScalarPower_scalar H hn hA c hc ψ ε D ρ hirr (ϖ⁻¹)
  let B' := LocalField.residueNormalizedAbsoluteValue F (((ϖ⁻¹ : Fˣ) : F) ^ (n * r))
  have hB'0 : 0 < B' := AbsoluteValue.pos _ (pow_ne_zero _ (Units.ne_zero _))
  have hB'1 : 1 < B' := by
    have hmul : B' * Bϖ = 1 := by
      change LocalField.residueNormalizedAbsoluteValue F (((ϖ⁻¹ : Fˣ) : F) ^ (n * r)) *
        LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) = 1
      rw [← AbsoluteValue.map_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_pow, AbsoluteValue.map_one]
    by_contra hle
    push Not at hle
    have : B' * Bϖ < 1 := by
      calc B' * Bϖ ≤ 1 * Bϖ := mul_le_mul_of_nonneg_right hle hB0.le
        _ < 1 := by rw [one_mul]; exact hB1
    linarith
  let α : ℂ := ((B' ^ b₀ : ℝ) : ℂ) * z₁
  let β : ℝ := B' ^ (-t)
  have hα : α ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hB'0 b₀).ne') hz₁0
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hB'0 _
  have hβ1 : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB'1 (neg_lt_zero.mpr ht)
  have hmember : ∀ j : Fin m, ∀ v : (lam j).obj,
      (lam j).obj.representation (coverScalarPower ((GG) r) n (ϖ⁻¹)) v =
        (α * (β : ℂ) ^ j.val) • v := by
    intro j v
    rw [kpLineTwist_coverScalarPower H hn hA c hc ψ ε D ρ (ϖ⁻¹) z₁ hz₁ _ v]
    have hreal : B' ^ (b₀ - t * ((j : ℕ) : ℝ)) = B' ^ b₀ * β ^ (j : ℕ) := by
      rw [show b₀ - t * ((j : ℕ) : ℝ) = b₀ + (-t) * ((j : ℕ) : ℝ) by ring, Real.rpow_add hB'0,
        Real.rpow_mul hB'0.le, Real.rpow_natCast]
    show (((B' ^ (b₀ - t * ((j : ℕ) : ℝ)) : ℝ) : ℂ) * z₁) • v = _
    rw [hreal]
    congr 1
    push_cast
    ring
  obtain ⟨φ⟩ := uniformSocle_normalizedJacquet_equiv_of_geometric_levi hn hA (KK) H c D ε h hm lam
    hlamq (ϖ⁻¹) α β hα hβ0 hβ1 hmember mτ ωτ τ hτ hadj π hZ
  refine ⟨π, hπirr, hπadm, hπunit, ?_, ?_⟩
  · exact IsGenuineMetaplecticTensorProduct.of_iso B n ((GG) N) hn (D N) ε
      (fun i => (KK) (B.size i)) H c mτ hA (fun i => D (B.size i)) hm
      (ObjectProperty.isoMk _ (SmoothRep.mkIso φ.symm)) hτ
  · intro L hL jL hjL
    have hL' : (SmoothRep.pullback (kpWholeLeviEquiv ((GG) N) (D N)) L.obj).IsIrreducible :=
      (smoothPullback_isIrreducible_iff _ L.obj).mpr hL
    obtain ⟨e⟩ := hZ.nonempty_equiv_of_subrepresentation hL' (SmoothRep.hom jL) hjL
    obtain ⟨i⟩ := nonempty_iso_of_pullback (kpWholeLeviEquiv ((GG) N) (D N)) (SmoothRep.mkIso e)
    exact ⟨ObjectProperty.isoMk _ i⟩

end Langlands.KazhdanPatterson
