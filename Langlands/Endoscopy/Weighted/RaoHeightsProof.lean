import Langlands.Endoscopy.Weighted.RaoHeights
import Langlands.Endoscopy.Weighted.RaoChambersProof
import Langlands.Endoscopy.Weighted.ChamberWeightProof
import Langlands.Endoscopy.Weighted.RootWeightProof

/-! # From Iwasawa heights and single walls to height galleries: proofs -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RaoHeights

/-- Heights differing by one translation on the chambers have the same modified weight. -/
theorem iwasawaWeight : IwasawaWeightStatement.{e,u,v,w,z} := by
  intro G _ _ _ _ _ X _ M _ _ _ _ _ Y _ B C D E _ _ _ Φ a hR ha P h hh Ω _ α hα t v
  obtain ⟨⟨Λ, hΛ⟩, hray⟩ := rayFormula E Φ a hR ha
  have hfam (g : G) : IsFamily Φ a (heightFamily a (modified a (h g) α t)) :=
    (rootHull E Φ a hR ha (h g) (hh.positive g) Ω α hα t).1
  have key (g g' : G) (z : a) (hz : ∀ U ∈ parabolics Φ a, h g' U = z + h g U) :
      v g' = v g := by
    have h1 := (hray _ (hfam g')).2 Λ hΛ z (modified a (h g) α t) (fun U hU => by
      simp only [modified, hz U hU]
      abel)
    have h2 := (hray _ (hfam g)).2 Λ hΛ 0 (modified a (h g) α t)
      (fun U _ => (zero_add _).symm)
    exact h1.trans h2.symm
  refine ⟨fun m g => ?_, fun g k => ?_⟩
  · obtain ⟨z, hz⟩ := hh.left m
    exact key g _ z (hz g)
  · exact key g _ 0 (fun U hU => by rw [hh.right g k U hU, zero_add])

section Gallery

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E} {P T : Finset E} {h : G → Finset E → a}

/-- The exponentials `exp (-μ (h_U g) / s)` of the heights of the chambers along a path. -/
def pathGallery (D : ParabolicMeasures B C A H) (hh : IwasawaHeights D.P Φ a P h)
    (π : ChamberPath Φ a P T) (μ : a →ₗ[ℝ] ℝ) (s : ℝ) : HeightGallery H where
  length := π.length
  v i g := Real.exp (-μ (h g (π.chamber i)) / s)
  pos _ _ := Real.exp_pos _
  cont i := by
    have hμ : Continuous μ := LinearMap.continuous_of_finiteDimensional μ
    exact Real.continuous_exp.comp (((hμ.comp (hh.continuous _ (π.valid i))).neg).div_const s)
  equiv x := by
    obtain ⟨z, hz⟩ := hh.left (D.e.symm x).val
    refine ⟨Real.exp (-μ z / s), Real.exp_pos _, fun i g => ?_⟩
    have hx : x.val = D.P.i (D.e.symm x).val := by
      have := D.he (D.e.symm x)
      rwa [ContinuousMulEquiv.apply_symm_apply] at this
    rw [hx, hz g _ (π.valid i), map_add, neg_add, add_div, Real.exp_add]

omit [SecondCountableTopology G] [SecondCountableTopology M] in
theorem pathGallery_v (D : ParabolicMeasures B C A H) (hh : IwasawaHeights D.P Φ a P h)
    (π : ChamberPath Φ a P T) (μ : a →ₗ[ℝ] ℝ) (s : ℝ) (i : Fin (π.length + 1)) (g : G) :
    (pathGallery D hh π μ s).v i g = Real.exp (-μ (h g (π.chamber i)) / s) := rfl

omit [SecondCountableTopology G] [SecondCountableTopology M] in
/-- A chart with the reference Levi embedding and compact subgroup, on whose
radical the `i`th height vanishes, is adapted at `i`. -/
theorem pathGallery_adapted {T' : Type t} {l : Filter T'} {δ : T' → ℝ≥0}
    (D : ParabolicMeasures B C A H) (hh : IwasawaHeights D.P Φ a P h)
    (π : ChamberPath Φ a P T) (μ : a →ₗ[ℝ] ℝ) (s : ℝ) (N : ParabolicMotion B C A H l δ)
    (hi : N.D.P.i = D.P.i) (hK : N.D.P.K = D.P.K) (i : Fin (π.length + 1))
    (hz : ∀ n : N.D.P.U, h n.val (π.chamber i) = 0) :
    (pathGallery D hh π μ s).adapted N i := by
  refine ⟨fun n => ?_, fun m => ?_⟩
  · rw [pathGallery_v, hz n, map_zero, neg_zero, zero_div, Real.exp_zero]
  · obtain ⟨z, hz⟩ := hh.left m
    refine ⟨Real.exp (-μ z / s), Real.exp_pos _, fun j n k => ?_⟩
    let k' : D.P.K := ⟨k.val, hK ▸ k.property⟩
    have hk : h (n.val * k.val) (π.chamber j) = h n.val (π.chamber j) :=
      hh.right n.val k' _ (π.valid j)
    dsimp only [pathGallery]
    rw [hi, hz _ _ (π.valid j), hk, map_add, neg_add, add_div,
      Real.exp_add]

end Gallery

/-- Telescoping along `Fin (n + 1)`. -/
theorem fin_telescope {n : ℕ} (f : Fin (n + 1) → ℝ) :
    f (Fin.last n) - f 0 = ∑ i : Fin n, (f i.succ - f i.castSucc) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun k => f k.castSucc)
    simp only [Fin.castSucc_zero] at this
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [← this]
    ring

section Character

variable {F : Type t} [NontriviallyNormedField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}

/-- An integral character tends to one at the unit, avoiding one on the generic positions. -/
theorem eval_tendsto_one (ψ : I → ℤ) (hψ : ∀ b ∈ positions F S, eval ψ b ≠ 1) :
    Tendsto (fun b => (eval ψ b : F)) (𝓝[positions F S] 1) (𝓝 1) ∧
      ∀ᶠ b in 𝓝[positions F S] 1, (eval ψ b : F) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · have hc : Continuous fun b : Torus F I => (eval ψ b : F) :=
      Units.continuous_val.comp
        (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (ψ i))
    exact (hc.tendsto' 1 1 (by simp [eval])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact fun h1 => hψ b hb (Units.val_eq_one.mp h1)

end Character

/-- With a chamber path to the target, the adjacent rank-one hypotheses give a height gallery. -/
theorem iwasawaGallery_of_chamberPath (hpath : ChamberPathStatement.{e}) :
    IwasawaGalleryStatement.{t,e,u,v,w,z} := by
  intro G _ _ _ _ _ _ X _ M _ _ _ _ _ _ Y _ B C A H F _ _ I _ S δ Q E _ _ _ Φ a hR ha P T h hh
    hT Ω J _ α c q ψ μ s o hs hαP hψ ho hadj
  obtain ⟨π⟩ := hpath E Φ a hR ha P hh.valid T hT
  have hW (i : Fin π.length) := hadj _ (π.valid _) _ (π.valid _) _ (π.adjacent i)
    (π.leaving i) (π.entering i)
  choose r d N hq hd hi hK hz hν hj hfin hwall using hW
  let Γ := pathGallery Q.D hh π μ s
  refine ⟨Γ, N, r, d, ?_, hν, hj, fun i => ?_, fun j => ?_, fun g => ?_⟩
  · exact pathGallery_adapted Q.D hh π μ s Q rfl rfl 0 (fun n => by
      rw [π.start]
      exact hh.zero n)
  · obtain ⟨hlim, hne⟩ := eval_tendsto_one (ψ (r i)) (fun b hb => hψ b hb (r i))
    exact ⟨pathGallery_adapted Q.D hh π μ s (N i) (hi i) (hK i) i.castSucc (hz i), hfin i,
      hlim, hne, hwall i⟩
  · -- the pairing of the listed roots of label `j` positive on each chamber
    let x : Ω → a := fun k => c k • restrictedRoot a (α k)
    let f : Fin (π.length + 1) → ℝ := fun m => μ (∑ k with q k = j ∧ α k ∈ π.chamber m, x k)
    have h0 : f 0 = 0 := by
      have he : (Finset.univ.filter fun k => q k = j ∧ α k ∈ π.chamber 0) = ∅ := by
        refine Finset.filter_false_of_mem fun k _ hk => hαP k ?_
        rw [← π.start]
        exact hk.2
      simp only [f, he, Finset.sum_empty, map_zero]
    have hlast : f (Fin.last π.length) = o j := by
      simp only [f, π.finish, ho j, x]
    have hstep (i : Fin π.length) :
        f i.succ - f i.castSucc = if r i = j then (d i : ℝ) else 0 := by
      have hsum : (∑ k with q k = j ∧ α k ∈ π.chamber i.succ, x k) =
          (∑ k with q k = j ∧ α k ∈ π.chamber i.castSucc, x k) +
            if r i = j then ∑ k with α k ∈ π.chamber i.succ \ π.chamber i.castSucc, x k
            else 0 := by
        rw [Finset.sum_filter, Finset.sum_filter]
        split_ifs with hr
        · rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hU : α k ∈ π.chamber i.castSucc
          · have hV : α k ∈ π.chamber i.succ := by
              by_contra hV
              exact hαP k (Finset.mem_sdiff.mp
                (π.leaving i (Finset.mem_sdiff.mpr ⟨hU, hV⟩))).1
            simp [hU, hV]
          · by_cases hV : α k ∈ π.chamber i.succ
            · have hqk := hq i k (Finset.mem_sdiff.mpr ⟨hV, hU⟩)
              simp [hU, hV, hqk, hr]
            · simp [hU, hV]
        · rw [add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hU : α k ∈ π.chamber i.castSucc
          · have hV : α k ∈ π.chamber i.succ := by
              by_contra hV
              exact hαP k (Finset.mem_sdiff.mp
                (π.leaving i (Finset.mem_sdiff.mpr ⟨hU, hV⟩))).1
            simp [hU, hV]
          · by_cases hV : α k ∈ π.chamber i.succ
            · have hqk := hq i k (Finset.mem_sdiff.mpr ⟨hV, hU⟩)
              have hne : q k ≠ j := hqk ▸ hr
              simp [hU, hV, hne]
            · simp [hU, hV]
      simp only [f, hsum, map_add, add_sub_cancel_left]
      split_ifs
      · exact (hd i).symm
      · exact map_zero μ
    have htel := fin_telescope f
    rw [hlast, h0, sub_zero] at htel
    simp only [hstep] at htel
    rw [← Finset.sum_filter] at htel
    exact_mod_cast htel.symm
  · show Real.exp (-μ (h g (π.chamber (Fin.last π.length))) / s) ^ s = _
    rw [π.finish, ← Real.exp_mul, div_mul_cancel₀ _ hs.ne']

/-- The gallery part, with the chamber paths of `RaoChambers.chamberPath`. -/
theorem iwasawaGallery : IwasawaGalleryStatement.{t,e,u,v,w,z} :=
  iwasawaGallery_of_chamberPath RaoChambers.chamberPath

end RaoHeights

/-- Levi and compact invariance of the modified weight, and the height gallery
along a chamber path to the target. -/
theorem raoHeights : RaoHeightsStatement.{t,e,u,v,w,z} :=
  ⟨RaoHeights.iwasawaWeight, RaoHeights.iwasawaGallery⟩

end Langlands.Endoscopy.Weighted.Unramified
