import Langlands.Representation.Aubert.General.OppositeCellClasses
import Langlands.Representation.Induction.CompactLocalSectionSpanningProof

/-! # Survival of the opposite cell in quotients of parabolic induction -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.Aubert.General

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M N U : Subgroup G}
  (h : IsSemidirectDecomposition P M N) (hN : IsClosed (N : Set G))
  (A : SmoothRep.{0, u, u} ℂ M)

local notation "X" => Functor.obj (normalizedInductionFunctor h hN) A
local notation "π" => inducingRepresentation h hN A
local notation "Fixed" K => fixedVectors π (OpenSubgroup.toSubgroup (Induction.conjOpenSubgroup P K 1))

set_option maxHeartbeats 1300000 in
/-- Averaging a refined cell over the larger compact open level gives a nonzero
scalar multiple of the larger cell with the same value at the identity. -/
theorem average_cellFunction_of_le {L K : OpenSubgroup G} (hLK : L ≤ K)
    (hL : IsCompact (L : Set G)) (hK : IsCompact (K : Set G))
    (t : A) (ht : t ∈ Fixed K) :
    ∃ c : ℂ, c ≠ 0 ∧
      Compact.averageMap (X).representation (X).isSmooth K hK
        (cellFunction h hN A L hL t (cell_fixed_of_level_le h hN A hLK ht)) =
          c • cellFunction h hN A K hK t ht := by
  classical
  let htL := cell_fixed_of_level_le h hN A hLK ht
  let v := cellFunction h hN A L hL t htL
  let w := Compact.averageMap (X).representation (X).isSmooth K hK v
  let τ := (X).representation.comp K.toSubgroup.subtype
  let O := Compact.orbit τ v
  let : Finite O := Compact.finite_orbit_of_smooth (X).representation (X).isSmooth K hK v
  let : Fintype O := Fintype.ofFinite O
  let X' := (normalizedInductionFunctor.{u, u} h hN).obj A
  let e (x : G) : X' →ₗ[ℂ] A := by
    change Induction.SmoothFunctions P π →ₗ[ℂ] A
    exact Induction.FiniteProductTensorBijective.evalLinear P π x
  have hw : w = (Fintype.card O : ℂ)⁻¹ • ∑ i : O, i.val := by
    change Compact.orbitMean τ v = _
    rw [Compact.orbitMean_eq_finiteMean] <;> rfl
  have hval (k : K) : e 1 (τ k v) = t ∨ e 1 (τ k v) = 0 := by
    change Induction.eval P π v (1 * k.val) = t ∨ Induction.eval P π v (1 * k.val) = 0
    rw [one_mul]
    by_cases hk : ∃ p : P, ∃ l : L, k.val = p.val * l.val
    · obtain ⟨p, l, he⟩ := hk
      have hpK : p.val ∈ K := by
        have he' : p.val = k.val * l.val⁻¹ := by rw [he]; group
        rw [he']
        exact K.mul_mem k.property (K.inv_mem (hLK l.property))
      left
      rw [he, cellFunction_apply]
      exact ht ⟨p, Induction.mem_conjOpenSubgroup.mpr (by simpa using hpK)⟩
    · exact Or.inr (cellFunction_eq_zero A L hL t htL k.val hk)
  let s : Finset O := Finset.univ.filter fun i => e 1 i.val = t
  have hs : s.Nonempty := by
    let i : O := ⟨v, ⟨1, by simp⟩⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cellFunction_apply_one A L hL t htL⟩⟩
  have hsum : ∑ i : O, e 1 i.val = (s.card : ℂ) • t := by
    calc
      ∑ i : O, e 1 i.val = ∑ i : O, if e 1 i.val = t then t else 0 := by
        apply Finset.sum_congr rfl
        rintro ⟨_, k, rfl⟩ _
        rcases hval k with hk | hk
        · rw [ite_eq_left hk, hk]
        · split_ifs with he
          · exact he
          · exact hk
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  let c : ℂ := (Fintype.card O : ℂ)⁻¹ * s.card
  have hc : c ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne')
  have hw1 : e 1 w = c • t := by rw [hw, map_smul, map_sum, hsum, smul_smul]
  refine ⟨c, hc, ?_⟩
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro x
  change e x w = e x (c • cellFunction h hN A K hK t ht)
  rw [map_smul]
  by_cases hx : ∃ p : P, ∃ k : K, x = p.val * k.val
  · obtain ⟨p, k, rfl⟩ := hx
    have hwfix : w ∈ fixedVectors (X).representation K.toSubgroup :=
      Compact.averageMap_mem_fixedVectors _ _ K hK v
    have hright := Induction.eval_mul_of_mem_fixedVectors P π K.toSubgroup hwfix k p.val
    have hleft := Induction.eval_covariant P π w p 1
    rw [mul_one] at hleft
    change e (p.val * k.val) w = e p.val w at hright
    change e p.val w = π p (e 1 w) at hleft
    rw [hright, hleft, hw1, map_smul]
    exact congrArg (c • ·) (cellFunction_apply A K hK t ht p k).symm
  · have houtside : ∀ i : O, e x i.val = 0 := by
      rintro ⟨_, k, rfl⟩
      change Induction.eval P π v (x * k.val) = 0
      apply cellFunction_eq_zero A L hL t htL
      rintro ⟨p, l, he⟩
      refine hx ⟨p, ⟨l.val * k.val⁻¹, K.mul_mem (hLK l.property) (K.inv_mem k.property)⟩, ?_⟩
      calc
        x = x * k.val * k.val⁻¹ := by group
        _ = _ := by rw [he]; simp [mul_assoc]
    rw [hw, map_smul, map_sum, Finset.sum_eq_zero (fun i _ => houtside i), smul_zero]
    rw [show e x (cellFunction h hN A K hK t ht) = 0 from cellFunction_eq_zero A K hK t ht x hx,
      smul_zero]

variable [T2Space G] [CompactSpace (Induction.LeftQuotient P)]

private theorem exists_nonzero_cell_of_nonzero_hom (hP : IsClosed (P : Set G))
    (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)
    {Y : SmoothRep.{0, u, u} ℂ G} (q : X ⟶ Y) (hq : q ≠ 0) :
    ∃ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (t : A) (ht : t ∈ Fixed K),
      IsOppositeCellLevel P U K ∧ SmoothRep.hom q (cellFunction h hN A K hK t ht) ≠ 0 := by
  classical
  by_contra hb
  have hvan (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (t : A) (ht : t ∈ Fixed K) :
      SmoothRep.hom q (cellFunction h hN A K hK t ht) = 0 := by
    obtain ⟨L, hL, hfac, hLK⟩ := hcof K
    have hz : SmoothRep.hom q (cellFunction h hN A L hL t
        (cell_fixed_of_level_le h hN A hLK ht)) = 0 := by
      by_contra hz
      exact hb ⟨L, hL, t, _, hfac, hz⟩
    obtain ⟨c, hc, havg⟩ := average_cellFunction_of_le h hN A hLK hL hK t ht
    have he := LinearMap.congr_fun
      (Compact.averageMap_commute (X).representation Y.representation (X).isSmooth Y.isSmooth
        K hK (SmoothRep.hom q)) (cellFunction h hN A L hL t (cell_fixed_of_level_le h hN A hLK ht))
    change SmoothRep.hom q (Compact.averageMap (X).representation (X).isSmooth K hK _) =
      Compact.averageMap Y.representation Y.isSmooth K hK (SmoothRep.hom q _) at he
    rw [havg, map_smul, hz, map_zero] at he
    exact (smul_eq_zero.mp he).resolve_left hc
  have hbasis (O : Set G) (hO : IsOpen O) (hO1 : (1 : G) ∈ O) :
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ O :=
    compactOpenSubgroupBasis G O (hO.mem_nhds hO1)
  have hspan := Induction.compactLocalSectionSpanning.{u, u} G hbasis P hP A π
  let f := (SmoothRep.hom q).toLinearMap.comp (Induction.compactInclusion P π).toLinearMap
  have hf : LinearMap.ker f = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, K, hK, t, ht, rfl⟩
    change SmoothRep.hom q ((X).representation g (cellFunction h hN A K hK t ht)) = 0
    rw [(SmoothRep.hom q).isIntertwining, hvan K hK t ht, map_zero]
  apply hq
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (Induction.compactInclusion_bijective_of_compactSpace P π).2 x
  have hy : y ∈ LinearMap.ker f := by rw [hf]; exact Submodule.mem_top
  exact LinearMap.mem_ker.mp hy

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G))
  (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular]

set_option maxHeartbeats 1400000 in
/-- The volume-normalized cell map has nonzero composite with the opposite
Jacquet restriction of any nonzero morphism from the induction. -/
theorem oppositeCellClassHom_comp_map_ne_zero
    (hP : IsClosed (P : Set G)) (hproj : Continuous h.projection)
    (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)
    (hmod : ∀ m : M,
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m :
        ℂˣ) : ℂ) = 1)
    (hcontract : ∀ (C : Set G), IsCompact C → C ⊆ U → ∀ (K : OpenSubgroup G) (t : A),
      ∃ (a : P) (z : ℂ), a.val ∈ Subgroup.normalizer (U : Set G) ∧
        (∀ x ∈ C, a.val * x * a.val⁻¹ ∈ K) ∧ z ≠ 0 ∧ π a t = z • t)
    {Y : SmoothRep.{0, u, u} ℂ G} (q : X ⟶ Y) (hq : q ≠ 0) :
    oppositeCellClassHom h hN hU hMU A μ hproj hPU hcof hmod ≫
      (normalizedJacquetFunctor U M hU hMU).map q ≠ 0 := by
  let J := normalizedJacquetFunctor.{u, u} U M hU hMU
  let φ := oppositeCellClassHom h hN hU hMU A μ hproj hPU hcof hmod
  obtain ⟨K, hK, t, ht, hfac, hqv⟩ := exists_nonzero_cell_of_nonzero_hom h hN A hP hcof q hq
  let v := cellFunction h hN A K hK t ht
  have hn : Jacquet.Localization.mk Y.representation U 1 (SmoothRep.hom q v) ≠ 0 := by
    refine jacquet_mk_intertwiner_ne_zero_of_contraction (X).isSmooth Y.isSmooth U K hK
      (SmoothRep.hom q) v hqv ?_
    intro F hF
    let C : Set G := ((K : Set G) ∩ U) ∪ (F : Set G)
    have hC : IsCompact C := (hK.inter_right hU).union F.finite_toSet.isCompact
    have hCU : C ⊆ U := Set.union_subset Set.inter_subset_right hF
    obtain ⟨a, z, haU, ha, hz, hzt⟩ := hcontract C hC hCU K t
    obtain ⟨c, hc, he⟩ := average_translate_cellFunction_eq_smul h hN A hU hPU
      K hK hfac t ht a haU (fun u hu hK => ha u (Or.inl ⟨hK, hu⟩)) z hz hzt
    exact ⟨a.val, c, hc, fun x hx => ha x (Or.inr hx), he⟩
  have hvalue : SmoothRep.hom (φ ≫ J.map q) t ≠ 0 := by
    let k : J.obj X := Jacquet.Localization.mk (X).representation U 1 v
    let w : J.obj Y := Jacquet.Localization.mk Y.representation U 1 (SmoothRep.hom q v)
    have hφ : SmoothRep.hom φ t = (oppositeCellVolume μ K)⁻¹ • k :=
      oppositeCellClassHom_apply h hN hU hMU A μ hproj hPU hcof hmod K hK hfac t ht
    have hw : SmoothRep.hom (J.map q) k = w := rfl
    change SmoothRep.hom (J.map q) (SmoothRep.hom φ t) ≠ 0
    rw [hφ, map_smul, hw]
    exact smul_ne_zero (inv_ne_zero (oppositeCellVolume_ne_zero hU μ K hK)) hn
  intro hzero
  exact hvalue (congrArg (fun f => SmoothRep.hom f t) hzero)

end Langlands.Aubert.General
