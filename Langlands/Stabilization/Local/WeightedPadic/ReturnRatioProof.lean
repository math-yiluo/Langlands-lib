import Langlands.Stabilization.Local.WeightedPadic.ReturnRatio
import Langlands.Stabilization.Local.WeightedPadic.WallRatio
import Langlands.Stabilization.Local.WeightedPadic.RootDenominatorProof
import Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof
import Langlands.Stabilization.Local.WeightedPadic.StandardCompositionProof
import Langlands.Stabilization.Local.WeightedPadic.StandardReturnProof
import Langlands.Stabilization.Local.WeightedPadic.ShiftedFraction

/-! # Rational dependence of return eigenvalue ratios along walls -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight TwistPolynomial
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace RationalChambers
open private base_arrows from Langlands.Stabilization.Local.WeightedPadic.GenericWall
open private same_chart from Langlands.Stabilization.Local.WeightedPadic.RootDenominatorProof
open private regular_pair move_parameter shift_near from Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}
  {P Q : ↥(parabolics R a)}

private theorem constant_arrow {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {i : H →ₗ[ℂ] sections (C.chart P) e τ 0}
    {j : K →ₗ[ℂ] sections (C.chart P) e τ 0} {A : RealTorus Λ → H →L[ℂ] K}
    (h : IsStandardFamily (C.chart P) (C.chart P) e τ N S i j A) :
    ∃ U, ∀ s ∈ S, A s = U := by
  obtain ⟨_,hj,m,J,hJ,hr,he⟩ := h
  obtain ⟨s,hs,hn⟩ := hJ.1
  let U := J.value (twistValues s)
  have hnum : ∀ z : ComplexTwist Λ,
      laurent J.num (twistValues z) = laurent J.den (twistValues z) • U := by
    refine (FiniteExpansion.of_laurent J.num).eq_of_eventually
      ((FiniteExpansion.of_laurent J.den).smul (FiniteExpansion.const U)) s ?_
    filter_upwards [isOpen_interior.mem_nhds hs,
      (ComplexTwist.continuous_laurent J.den).continuousAt.eventually_ne hn] with t ht hnt
    have htU : J.value (twistValues t) = U :=
      same_chart hj.1 (hJ.2 t ht hnt) (hJ.2 s hs hn)
    rw [← htU]
    exact (smul_inv_smul₀ hnt _).symm
  refine ⟨U,fun t ht => ?_⟩
  rw [he t ht]
  change (laurent J.den (twistValues (ComplexTwist.unitary t)))⁻¹ •
    laurent J.num (twistValues (ComplexTwist.unitary t)) = U
  rw [hnum]
  exact inv_smul_smul₀ (hr ht).1 U

variable {T : D.H →L[ℂ] D.H} {b : ↥(parabolics R a) → RealTorus Λ → ℂ}

set_option maxHeartbeats 950000 in
private theorem return_fraction (h : C.HasStandardPairs τ N D S) (hT : T ≠ 0)
    (P : ↥(parabolics R a))
    (hb : ∀ s ∈ S, b P s ≠ 0 ∧ product a (D.J s) (D.opp s) P.val 0 * T = b P s • T) :
    ∃ p q : Λ →₀ ℂ, ∀ s ∈ S, laurent q (twistValues (ComplexTwist.unitary s)) ≠ 0 ∧
      laurent p (twistValues (ComplexTwist.unitary s)) =
        laurent q (twistValues (ComplexTwist.unitary s)) * b P s := by
  obtain ⟨i,⟨_,_,_,J,_,hr,he⟩,_,_,_,O,_,hr',he'⟩ := base_arrows h P
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hT
  let L : (D.H →L[ℂ] D.H) →ₗ[ℂ] ℂ := l.comp (LinearMap.mulRight ℂ T)
  dsimp only at he he'
  obtain ⟨p,hp⟩ := (FiniteExpansion.comp_laurent J.num O.num).map L
  obtain ⟨q,hq⟩ := (FiniteExpansion.of_laurent O.den).smul (FiniteExpansion.of_laurent J.den)
  refine ⟨p,q,fun s hs => ?_⟩
  let z := ComplexTwist.unitary s
  have hj : laurent J.den (twistValues z) ≠ 0 := (hr hs).1
  have ho : laurent O.den (twistValues z) ≠ 0 := (hr' hs).1
  have hJ : laurent J.num (twistValues z) = laurent J.den (twistValues z) • D.J s P.val 0 := by
    rw [he s hs]
    exact (smul_inv_smul₀ hj _).symm
  have hO : laurent O.num (twistValues z) = laurent O.den (twistValues z) • D.opp s P.val 0 := by
    rw [he' s hs]
    exact (smul_inv_smul₀ ho _).symm
  have hL : L (product a (D.J s) (D.opp s) P.val 0) = b P s := by
    change l (_ * T) = _
    rw [(hb s hs).2,map_smul,hl,smul_eq_mul,mul_one]
  dsimp only at hq hp
  rw [← hq z,← hp z,smul_eq_mul,hO,hJ,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,smul_smul,map_smul,smul_eq_mul]
  refine ⟨mul_ne_zero ho hj,?_⟩
  unfold product at hL
  rw [hL]

set_option maxHeartbeats 500000 in
private theorem wall_quotient [CharZero F] (hl : FullLattice Λ) (h : C.HasStandardPairs τ N D S)
    (hT : T ≠ 0) (hb : ∀ P, ContinuousOn (b P) S ∧ ∀ s ∈ S, b P s ≠ 0 ∧
      product a (D.J s) (D.opp s) P.val 0 * T = b P s • T)
    {v : a} (hv : IsAdjacentAlong R a P.val Q.val v) (s : RealTorus Λ) (hs : s ∈ S) :
    ∀ᶠ l : Wall.Tangent v in 𝓝 0, s + C.shift l.val ∈ S ∧
      b Q (s + C.shift l.val) / b P (s + C.shift l.val) = b Q s / b P s := by
  obtain ⟨U,hU,hwall⟩ := chamberWallReduction standardIntertwining standardComposition
    standardReturn C τ hl N D S h s hs
  obtain ⟨_,Z,hZ⟩ := hwall P.val P.prop Q.val Q.prop v hv
  have hz (t : RealTorus Λ) (ht : t ∈ S)
      (he : product a (D.J t) (D.opp t) Q.val 0 = product a (D.J t) (D.opp t) P.val 0 * Z.val) :
      Z.val * T = (b Q t / b P t) • T := by
    apply (regular_pair h ht P).2.1.mul_right_inj.mp
    rw [← mul_assoc,← he,((hb Q).2 t ht).2,mul_smul_comm,((hb P).2 t ht).2,
      smul_smul,div_mul_cancel₀ _ ((hb P).2 t ht).1]
  have h0 := hz s hs (hZ 0 (mem_of_mem_nhds hU) rfl).2
  have ht : Tendsto (fun l : Wall.Tangent v => l.val) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.tendsto 0
  filter_upwards [ht hU, ((shift_near C s).comp ht) (h.2.2.1.mem_nhds hs)] with l hl' hs'
  refine ⟨hs',smul_left_injective ℂ hT (Eq.trans (hz (s + C.shift l.val) hs' ?_).symm h0)⟩
  rw [← (move_parameter h Q s l.val).2,← (move_parameter h P s l.val).2]
  exact (hZ l.val hl' l.prop).2

private theorem quotient_expansion {f g : RealTorus Λ → ℂ} (hn : ∀ s ∈ S, g s ≠ 0)
    {p q r t : Λ →₀ ℂ}
    (hf : ∀ s ∈ S, laurent q (twistValues (ComplexTwist.unitary s)) ≠ 0 ∧
      laurent p (twistValues (ComplexTwist.unitary s)) =
        laurent q (twistValues (ComplexTwist.unitary s)) * f s)
    (hg : ∀ s ∈ S, laurent t (twistValues (ComplexTwist.unitary s)) ≠ 0 ∧
      laurent r (twistValues (ComplexTwist.unitary s)) =
        laurent t (twistValues (ComplexTwist.unitary s)) * g s) :
    ∃ u w : Λ →₀ ℂ, ∀ s ∈ S, laurent w (twistValues (ComplexTwist.unitary s)) ≠ 0 ∧
      laurent u (twistValues (ComplexTwist.unitary s)) =
        laurent w (twistValues (ComplexTwist.unitary s)) * (f s / g s) := by
  obtain ⟨u,hu⟩ := (FiniteExpansion.of_laurent p).smul (FiniteExpansion.of_laurent t)
  obtain ⟨w,hw⟩ := (FiniteExpansion.of_laurent q).smul (FiniteExpansion.of_laurent r)
  refine ⟨u,w,fun s hs => ?_⟩
  dsimp only at hu hw
  rw [← hu,← hw,smul_eq_mul,smul_eq_mul,(hf s hs).2,(hg s hs).2]
  refine ⟨mul_ne_zero (hf s hs).1 (mul_ne_zero (hg s hs).1 (hn s hs)),?_⟩
  rw [← mul_assoc,mul_assoc _ (g s),mul_comm (g s),div_mul_cancel₀ _ (hn s hs),mul_right_comm]

end RationalChambers
open RationalChambers
open private RationalChambers.base_arrows from Langlands.Stabilization.Local.WeightedPadic.GenericWall
open private RationalChambers.eval_orbit from Langlands.Stabilization.Local.WeightedPadic.RankOneFractionProof

set_option maxHeartbeats 700000 in
/-- A joint return eigenvalue is constant at the base. Each adjacent ratio
is regular and nonvanishing as a function of the normal phase on the regular set. -/
theorem returnRatio : ReturnRatioStatement.{u,v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl N D S h T b hT hb
  constructor
  · obtain ⟨i,hf,hg⟩ := RationalChambers.base_arrows h C.A.base
    obtain ⟨U,hU⟩ := constant_arrow (C := C) (P := C.A.base) hf
    obtain ⟨V,hV⟩ := constant_arrow (C := C) (P := C.A.base) hg
    have he (s : RealTorus Λ) (hs : s ∈ S) : b C.A.base s • T = V.comp U * T := by
      rw [← ((hb C.A.base).2 s hs).2,← hU s hs,← hV s hs]
      rfl
    obtain ⟨s,hs⟩ := h.2.2.2.1.nonempty
    exact ⟨_,((hb C.A.base).2 s hs).1,fun t ht => smul_left_injective ℂ hT
      ((he t ht).trans (he s hs).symm)⟩
  intro P Q v hv g hg
  obtain ⟨_,_,hQ⟩ := return_fraction h hT Q (hb Q).2
  obtain ⟨_,_,hP⟩ := return_fraction h hT P (hb P).2
  have hn : ∀ s ∈ S, b P s ≠ 0 := fun s hs => ((hb P).2 s hs).1
  obtain ⟨p,q,he⟩ := quotient_expansion hn hQ hP
  have horb (s : RealTorus Λ) (hs : s ∈ S) : ∀ᶠ l in 𝓝 0,
      Wall.orbit C.realize v p (ComplexTwist.unitary s) l =
        Wall.orbit C.realize v q (ComplexTwist.unitary s) l * (b Q s / b P s) := by
    filter_upwards [wall_quotient (P := P) (Q := Q) hl h hT hb hv s hs] with l hl'
    rw [← RationalChambers.eval_orbit (C := C),← RationalChambers.eval_orbit (C := C),← ComplexTwist.unitary_add,
      (he _ hl'.1).2,hl'.2]
  obtain ⟨p',q',h'⟩ := Wall.polynomial_ratio (f := fun s => b Q s / b P s) C.realize v g hg
    h.2.2.2.1 ((hb Q).1.div (hb P).1 hn) (fun s hs => div_ne_zero ((hb Q).2 s hs).1 (hn s hs))
    p q (fun s hs => (he s hs).1) horb
  refine ⟨p',q',fun s hs => ⟨(h' s hs).1,(h' s hs).2.1,?_⟩⟩
  rw [(h' s hs).2.2,mul_assoc,div_mul_cancel₀ _ (hn s hs)]

end Langlands.Stabilization.Local.WeightedPadic
