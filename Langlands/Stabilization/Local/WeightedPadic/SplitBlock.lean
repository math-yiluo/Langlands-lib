import Langlands.Stabilization.Local.WeightedPadic.SplitIntegral
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.BlockComparisonProof

/-! # The weight on a split imaginary twist -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal WeightedReal.RegularWeight TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

namespace RationalChambers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  {C : RationalChambers L e R a} {τ σ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block σ} {D' : C.Block τ}
  {S S' : Set (RealTorus Λ)} {t : RealTorus Λ}
  {R₀ : ∀ s, C.Space σ ≃ₗ[ℂ] sections C.baseChart e σ s}
  {f : (σ.atParameter e t).IntertwiningMap τ.π.representation}
  {p : τ.π.representation.IntertwiningMap (σ.atParameter e t)}

omit [CharZero F] in
private theorem shift_mem (C : RationalChambers L e R a) (h : IsOpen S)
    {s : RealTorus Λ} (hs : s ∈ S) : ∀ᶠ l in 𝓝 (0 : StrongDual ℝ a), s + C.shift l ∈ S := by
  have hc : Continuous C.shift := by
    apply QuotientAddGroup.continuous_mk.comp
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact continuous_id.clm_apply (continuous_const (y := C.realize x))
  have hz : C.shift 0 = 0 := rfl
  exact (continuous_const.add hc : Continuous (fun l => s + C.shift l)).continuousAt.eventually
    (h.eventually_mem (by
      change s + C.shift 0 ∈ S
      rwa [hz, add_zero]))

set_option maxHeartbeats 1000000 in
private theorem split_germ (hl : FullLattice Λ) (ha : AdmissibleCharacter X)
    (h : C.IsWeightBlock σ N D S) (h' : C.IsWeightBlock τ N D' S')
    (hR : SameRestriction C.baseChart e σ R₀) (hp : Function.LeftInverse p f)
    {i : D.H →L[ℂ] D'.H} (hi : ∀ x, D'.incl (i x) = sectionUp (R₀ t) f (D.incl x))
    {s : RealTorus Λ} (hs : s + t ∈ S) (hs' : s ∈ S') (T : Finset B) (hT : T ∈ parabolics R a) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ x, i (chamber a (D.J (s + t)) (D.opp (s + t)) T ℓ x) =
      chamber a (D'.J s) (D'.opp s) T ℓ (i x) := by
  let U : ↥(parabolics R a) := ⟨T, hT⟩
  obtain ⟨fin, q, m, n, J, O, hq, hJ, hO, _, _, hr, hj⟩ := h.2.2.2.2.2.1 U
  obtain ⟨fin', q', m', n', J', O', hq', hJ', hO', _, _, hr', hj'⟩ := h'.2.2.2.2.2.1 U
  have hK : N.toSubgroup ≤ (C.chart U).L.chart.K := by
    change _ ≤ (C.A.parabolic U).chart.K
    rw [C.A.sameCompact U]
    exact h.1
  have hP : StandardIntegral.Factors C.baseChart := C.A.factor C.A.base
  have hQ : StandardIntegral.Factors (C.chart U) := C.A.factor U
  obtain ⟨R₁, hR₁⟩ := (twistedInduction.{u,v,0} (C.chart U) e σ ha hl).1.exists
  obtain ⟨j, hjq⟩ := hq.transfer_up hq' hK hQ hR₁ f
  obtain ⟨c, hc, hcomp⟩ := StandardIntegral.compare_split hl hP hQ hR hR₁ hp hq hq' hK hi hjq hJ hJ'
  obtain ⟨d, hd, hop⟩ := StandardIntegral.compare_split hl hQ hP hR₁ hR hp h.2.1 h'.2.1 h.1 hjq hi hO hO'
  have hnear := (shift_mem C h.2.2.1 hs).and (shift_mem C h'.2.2.1 hs')
  have hhalf : Tendsto (fun l : StrongDual ℝ a => (2 : ℝ)⁻¹ • l) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero, id_eq] using
      (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
  filter_upwards [hnear, hhalf.eventually hnear] with ℓ hℓ hℓ'
  apply WeightBlock.compare_chamber T (s + t) s i j hc hd ℓ
  intro l hl'
  have hls : s + t + C.shift l ∈ S ∧ s + C.shift l ∈ S' := by
    rcases hl' with rfl | hmem
    · exact hnear.self_of_nhds
    rcases hmem with rfl | hmem
    · exact hℓ
    · rw [Set.mem_singleton_iff.mp hmem]
      exact hℓ'
  rw [add_right_comm] at hls
  obtain ⟨hA, hB⟩ := hr hls.1
  obtain ⟨hA', hB'⟩ := hr' hls.2
  change (D.J (s + t) U.val l).IsInvertible ∧ (D'.J s U.val l).IsInvertible ∧
      (D.opp (s + t) U.val l).IsInvertible ∧ (D'.opp s U.val l).IsInvertible ∧
      (∀ x, j (D.J (s + t) U.val l x) = c • D'.J s U.val l (i x)) ∧
      (∀ y, i (D.opp (s + t) U.val l y) = d • D'.opp s U.val l (j y))
  rw [(hj (s+t) l).1, (hj' s l).1, (hj (s+t) l).2, (hj' s l).2, add_right_comm]
  exact ⟨hA.2, hA'.2, hB.2, hB'.2, hcomp _ hA hA', hop _ hB hB'⟩

/-- At one level, an equivariantly split map intertwines the weights at
parameters differing by the twist, including singular parameters. -/
theorem IsWeightBlock.split (hl : FullLattice Λ) (ha : AdmissibleCharacter X)
    (h : C.IsWeightBlock σ N D S) (h' : C.IsWeightBlock τ N D' S')
    (hR : SameRestriction C.baseChart e σ R₀) (hp : Function.LeftInverse p f)
    {i : D.H →L[ℂ] D'.H} (hi : ∀ x, D'.incl (i x) = sectionUp (R₀ t) f (D.incl x))
    (x : D.H) (s : RealTorus Λ) : i (D.weight (s + t) x) = D'.weight s (i x) := by
  have hr := h.2.2.2.2.2.2.2
  have hr' := h'.2.2.2.2.2.2.2
  have hd : Dense ((fun s => s + t) ⁻¹' S) := h.2.2.2.1.preimage (Homeomorph.addRight t).isOpenMap
  have he : (fun s => i (D.weight (s + t) x)) = fun s => D'.weight s (i x) := by
    apply Continuous.ext_on (hd.inter_of_isOpen_right h'.2.2.2.1 h'.2.2.1)
      (i.continuous.comp ((hr.continuous_weight.comp (continuous_id.add continuous_const)).clm_apply
        continuous_const)) (hr'.continuous_weight.clm_apply continuous_const)
    intro s hs
    exact WeightBlock.compare_weight C.A.roots C.A.flat hr hr' hs.1 hs.2 i
      (split_germ hl ha h h' hR hp hi hs.1 hs.2) x
  exact congrFun he s

set_option maxHeartbeats 800000 in
/-- Choose a level fixing the input section, then use the defining weight
identity in the two fixed blocks at that level. -/
theorem splitWeightNaturality (hex : BlockExistenceStatement.{u,v,r})
    (C : RationalChambers L e R a) (hl : FullLattice Λ) (ha : AdmissibleCharacter X) :
    C.SplitWeightNaturality.{u} := by
  intro τ σ W W' hW hW' t f p hp v w hw k hk
  obtain ⟨R₀, hR⟩ := (twistedInduction.{u,v,0} C.baseChart e σ ha hl).1.exists
  obtain ⟨P, hP⟩ := ((twistedInduction.{u,v,0} C.baseChart e σ ha hl).2 R₀ hR).1.exists
  obtain ⟨U, hU⟩ := (P.admissible 0).1 ((R₀ 0).symm v)
  let K : OpenSubgroup (rationalPoints X.G) := ⟨C.baseChart.L.chart.K, C.A.openCompact⟩
  let N := U ⊓ K
  have hn : N.toSubgroup ≤ C.baseChart.L.chart.K := fun _ h => h.2
  obtain ⟨D, S, h⟩ := hex C σ hl N hn
  obtain ⟨D', S', h'⟩ := hex C τ hl N hn
  have hv : v ∈ LinearMap.range D.incl := by
    apply (h.2.1.2 v).mpr
    intro x n
    have hfix : P.ρ 0 n.val ((R₀ 0).symm v) = (R₀ 0).symm v := hU ⟨n.val, n.property.1⟩
    have he := hP.1 0 n.val ((R₀ 0).symm v) x
    rw [hfix, LinearEquiv.apply_symm_apply] at he
    exact he.symm
  obtain ⟨x, rfl⟩ := hv
  obtain ⟨i, hi⟩ := h.2.1.transfer_up h'.2.1 hn (C.A.factor C.A.base) hR f
  have he : w = D'.incl (i x) := by
    rw [hi]
    apply sub_eq_zero.mp
    apply section_eq_zero_of_compact C.baseChart e
    intro y hy
    change w.val y - (sectionUp (R₀ t) f (D.incl x)).val y = 0
    rw [sectionUp_eval, hR t _ y hy, hw y hy, sub_self]
  have heq := h.split hl ha h' hR hp hi x 0
  rw [zero_add] at heq
  rw [he, hW N D' S' h', hW' N D S h, ← heq, hi, sectionUp_eval, hR t _ k hk]

end RationalChambers
end Langlands.Stabilization.Local.WeightedPadic
