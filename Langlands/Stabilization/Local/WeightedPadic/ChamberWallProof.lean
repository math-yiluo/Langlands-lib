import Langlands.Stabilization.Local.WeightedPadic.GenericWall

/-! # Wall identities at all simultaneously regular parameters -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

namespace RationalChambers

private theorem continuous_inverse {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {A : H →L[ℂ] K} (ha : A.IsInvertible) : ContinuousAt ContinuousLinearMap.inverse A := by
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  obtain ⟨e, rfl⟩ := ha
  rw [show (ContinuousLinearMap.inverse : (H →L[ℂ] K) → K →L[ℂ] H) = fun f =>
    (Ring.inverse (e.symm.toContinuousLinearMap.comp f)).comp e.symm.toContinuousLinearMap from
      funext (ContinuousLinearMap.inverse_eq_ringInverse e)]
  have h : ContinuousAt Ring.inverse (e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap) := by
    rw [show e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap = 1 by ext x; simp]
    exact NormedRing.inverse_continuousAt 1
  exact (h.comp (continuousAt_const.clm_comp continuousAt_id)).clm_comp continuousAt_const

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

private theorem continuous_fraction {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (A : IntertwinerFraction Λ H K) {s : RealTorus Λ} (hs : s ∈ A.regular) :
    ContinuousAt A.imaginary s := by
  have ev {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (p : Λ →₀ V) :
      Continuous (fun t => laurent p (fun x => phase x t)) := by
    unfold laurent Finsupp.sum
    exact continuous_finsetSum _ fun x _ => (phase_continuous x).smul continuous_const
  exact ((ev A.den).continuousAt.inv₀ hs.1).smul (ev A.num).continuousAt

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {P Q : ↥(parabolics R a)} {v : a}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}
  {s t : RealTorus Λ}

private theorem regular_pair (h : C.HasStandardPairs τ N D S) (hs : s ∈ S)
    (P : ↥(parabolics R a)) :
    (D.J s P.val 0).IsInvertible ∧ IsUnit (product a (D.J s) (D.opp s) P.val 0) ∧
    ContinuousAt (fun x => D.J x P.val 0) s ∧
    ContinuousAt (fun x => product a (D.J x) (D.opp x) P.val 0) s := by
  obtain ⟨_, _, _, _, A, B, _, _, _, _, _, hr, he⟩ := h.2.2.2.2.2.1 P
  have hf : (fun x => D.J x P.val 0) = A.imaginary := funext fun x => by
    simpa only [show C.shift 0 = 0 from rfl, add_zero] using (he x 0).1
  have hg : (fun x => D.opp x P.val 0) = B.imaginary := funext fun x => by
    simpa only [show C.shift 0 = 0 from rfl, add_zero] using (he x 0).2
  obtain ⟨ha, hb⟩ := hr hs
  have ht := hb.2.comp ha.2
  unfold product
  simp only [show ∀ x, D.J x P.val 0 = A.imaginary x from congrFun hf,
    show ∀ x, D.opp x P.val 0 = B.imaginary x from congrFun hg]
  exact ⟨ha.2, isUnit_iff_exists.mpr ⟨_, ht.self_comp_inverse, ht.inverse_comp_self⟩,
    continuous_fraction A ha, (continuous_fraction B hb).clm_comp (continuous_fraction A ha)⟩

private def ratios (D : C.Block τ) (P Q : ↥(parabolics R a)) (s : RealTorus Λ) :
    (D.K P.val →L[ℂ] D.K Q.val) × (D.H →L[ℂ] D.H) :=
  ((D.J s Q.val 0).comp (D.J s P.val 0).inverse,
    Ring.inverse (product a (D.J s) (D.opp s) P.val 0) * product a (D.J s) (D.opp s) Q.val 0)

private theorem ratios_continuous (h : C.HasStandardPairs τ N D S) (hs : s ∈ S)
    (P Q : ↥(parabolics R a)) : ContinuousAt (ratios D P Q) s := by
  obtain ⟨hf, hp, cf, cp⟩ := regular_pair h hs P
  obtain ⟨_, _, cg, cq⟩ := regular_pair h hs Q
  have hr : ContinuousAt Ring.inverse (product a (D.J s) (D.opp s) P.val 0) :=
    NormedRing.inverse_continuousAt hp.unit
  have cf' : ContinuousAt (fun x => (D.J x P.val 0).inverse) s :=
    (continuous_inverse hf).comp (f := fun x => D.J x P.val 0) cf
  have cp' : ContinuousAt (fun x => Ring.inverse (product a (D.J x) (D.opp x) P.val 0)) s :=
    hr.comp (f := fun x => product a (D.J x) (D.opp x) P.val 0) cp
  exact (cg.clm_comp cf').prodMk (cp'.mul cq)

private theorem ratios_eq (h : C.HasStandardPairs τ N D S) (hs : s ∈ S)
    {A : D.K P.val →L[ℂ] D.K Q.val} {Z : D.H →L[ℂ] D.H}
    (hf : D.J s Q.val 0 = A.comp (D.J s P.val 0))
    (hg : product a (D.J s) (D.opp s) Q.val 0 = product a (D.J s) (D.opp s) P.val 0 * Z) :
    ratios D P Q s = (A, Z) := by
  obtain ⟨hi, hp, _⟩ := regular_pair h hs P
  unfold ratios
  rw [hf, hg, Ring.inverse_mul_cancel_left _ _ hp]
  congr 1
  ext x
  simp only [ContinuousLinearMap.comp_apply, hi.self_apply_inverse]

private theorem extend_ratios {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {U : Set (RealTorus Λ)} (ho : IsOpen U) (hd : Dense U) (f : RealTorus Λ → Y) (δ : RealTorus Λ)
    (h : ∀ x ∈ U, x + δ ∈ U → f x = f (x + δ))
    (hs : ContinuousAt f s) (ht : ContinuousAt f (s + δ)) : f s = f (s + δ) := by
  let g := Homeomorph.addRight δ
  have h' : Dense (g ⁻¹' U) := g.isOpenQuotientMap.dense_preimage_iff.mpr hd
  have hu := hd.inter_of_isOpen_right h' (ho.preimage g.continuous)
  apply tendsto_nhds_unique_of_frequently_eq hs (ht.comp (f := g) (g.continuous.continuousAt (x := s)))
  exact (mem_closure_iff_frequently.mp (hu s)).mono fun x hx => h x hx.1 hx.2

private theorem move_parameter (h : C.HasStandardPairs τ N D S) (P : ↥(parabolics R a))
    (s : RealTorus Λ) (l : StrongDual ℝ a) :
    D.J s P.val l = D.J (s + C.shift l) P.val 0 ∧
    product a (D.J s) (D.opp s) P.val l =
      product a (D.J (s + C.shift l)) (D.opp (s + C.shift l)) P.val 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he⟩ := h.2.2.2.2.2.1 P
  unfold product
  rw [(he s l).1, (he s l).2, (he _ 0).1, (he _ 0).2, show C.shift 0 = 0 from rfl, add_zero]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 750000 in
private theorem ordered_wall [CharZero F] (hst : StandardIntertwiningStatement.{u,v,0,0,0})
    (hc : StandardCompositionStatement.{u,v,r}) (hr : StandardReturnStatement.{u,v,r})
    (hΛ : FullLattice Λ) (h : C.HasStandardPairs τ N D S) (hs : s ∈ S)
    (hv : IsAdjacentAlong R a P.val Q.val v) (hb : Between C.A.base P Q) :
    ∃ (A : D.K P.val ≃L[ℂ] D.K Q.val) (Z : (D.H →L[ℂ] D.H)ˣ),
      ∀ l : StrongDual ℝ a, s + C.shift l ∈ S → l v = 0 →
        D.J s Q.val l = A.toContinuousLinearMap.comp (D.J s P.val l) ∧
        product a (D.J s) (D.opp s) Q.val l = product a (D.J s) (D.opp s) P.val l * (Z : D.H →L[ℂ] D.H) := by
  obtain ⟨U, ho, hd, hu⟩ := generic_wall hst hc hr hΛ h hv hb
  obtain ⟨hf, hp, _⟩ := regular_pair h hs P
  obtain ⟨hg, hq, _⟩ := regular_pair h hs Q
  obtain ⟨A, hA⟩ : (ratios D P Q s).1.IsInvertible := hg.comp hf.inverse
  have hz : IsUnit (ratios D P Q s).2 := by
    simp only [ratios, Ring.inverse_of_isUnit hp]
    exact (hp.unit⁻¹).isUnit.mul hq
  obtain ⟨Z, hZ⟩ := hz
  refine ⟨A, Z, ?_⟩
  intro l ht hl
  have he : ratios D P Q s = ratios D P Q (s + C.shift l) := by
    apply extend_ratios (ho.inter h.2.2.1) (hd.inter_of_isOpen_right h.2.2.2.1 h.2.2.1)
      (ratios D P Q) (C.shift l) _ (ratios_continuous h hs P Q) (ratios_continuous h ht P Q)
    intro x hx hy
    obtain ⟨L, W, hw⟩ := hu x hx.1 l hl hy.1
    obtain ⟨f, g⟩ := hw x (Or.inl rfl)
    obtain ⟨f', g'⟩ := hw _ (Or.inr rfl)
    exact (ratios_eq (P := P) (Q := Q) h hx.2 f g).trans
      (ratios_eq (P := P) (Q := Q) h hy.2 f' g').symm
  obtain ⟨hi, hu', _⟩ := regular_pair h ht P
  rw [hA, hZ, he, (move_parameter h P s l).1, (move_parameter h Q s l).1,
    (move_parameter h P s l).2, (move_parameter h Q s l).2]
  constructor
  · ext x
    simp only [ratios, ContinuousLinearMap.comp_apply, hi.inverse_apply_self]
  · exact (Ring.mul_inverse_cancel_left _ _ hu').symm

private theorem shift_near (C : RationalChambers L e R a) (s : RealTorus Λ) :
    Tendsto (fun l => s + C.shift l) (𝓝 0) (𝓝 s) := by
  have hc : Continuous C.shift := by
    apply QuotientAddGroup.continuous_mk.comp
    apply continuous_induced_rng.mpr
    exact continuous_pi fun x => continuous_id.clm_apply (continuous_const (y := C.realize x))
  have ht : Tendsto (fun l => s + C.shift l) (𝓝 0) (𝓝 (s + C.shift 0)) :=
    (continuous_const.add hc : Continuous (fun l => s + C.shift l)).tendsto 0
  rw [show C.shift 0 = 0 from rfl, add_zero] at ht
  exact ht

end RationalChambers

open RationalChambers

set_option maxHeartbeats 750000 in
/-- A common neighborhood is obtained by keeping the displaced parameter in
the simultaneous regular set of the operators from the base chamber. -/
theorem chamberWallReduction : ChamberWallReductionStatement.{u,v,r} := by
  intro hst hc hr F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hΛ N D S h s hs
  refine ⟨{l | s + C.shift l ∈ S}, (shift_near C s) (h.2.2.1.mem_nhds hs), ?_⟩
  intro P hp Q hq v hv
  let P' : ↥(parabolics R a) := ⟨P, hp⟩
  let Q' : ↥(parabolics R a) := ⟨Q, hq⟩
  rcases between_adjacent (P := P') (Q := Q') C.A.base hv with hb | hb
  · exact ordered_wall (P := P') (Q := Q') hst hc hr hΛ h hs hv hb
  obtain ⟨A, Z, he⟩ := ordered_wall (P := Q') (Q := P') hst hc hr hΛ h hs hv.symm hb
  refine ⟨A.symm, Z⁻¹, ?_⟩
  intro l hl hv'
  obtain ⟨hJ, hP⟩ := he l hl (by rw [map_neg, hv', neg_zero])
  change D.J s P l = A.toContinuousLinearMap.comp (D.J s Q l) at hJ
  change product a (D.J s) (D.opp s) P l = product a (D.J s) (D.opp s) Q l * _ at hP
  rw [hJ, hP, Units.mul_inv_cancel_right]
  refine ⟨?_, rfl⟩
  ext x
  simp

end Langlands.Stabilization.Local.WeightedPadic
