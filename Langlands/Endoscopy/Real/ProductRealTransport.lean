import Langlands.Endoscopy.Real.ProductRealAdapted
import Langlands.Endoscopy.Real.ProductRealSpectrum

/-! # Real Weyl transport in a compact Cartan character formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ} {Θ : R.zeroGroup → ℂ} {c : ℂ}

local notation "H" => R.cartanSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ
local notation "ε" => cartanWeylSignature hc hh (P := Q)

private theorem reassemble (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ) :
    R.rhoCoverCharacter 𝔥 Q (rhoCoverCharacterToBase hg) = τ := by
  refine MonoidHom.ext fun x => ?_
  rw [rhoCoverCharacter_apply, rhoCoverCharacterToBase_apply, mul_div_cancel]

include hc ht hQ in
/-- The real Weyl action on cover characters preserves the quotient formula
up to multiplication of its scalar by the imaginary signature. -/
theorem StrongFormula.weyl {hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ}
    (h : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) (w : W)
    (hg' : R.IsGenuineRhoCoverCharacter 𝔥 Q (τ.comp (wm w))) :
    StrongFormula Q (rhoCoverCharacterToBase hg') Θ (c * ε w) := by
  let _ : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let _ : Fintype W := Fintype.ofFinite W
  intro t ht'
  rw [h t ht', mul_assoc]
  congr 1
  obtain ⟨x,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 Q t
  have hx : x ∈ R.rhoCoverRegularSet 𝔥 Q := fun α hα =>
    cartanRootCharacter_ne_one_of_regular hc hh (hQ.isCartanRoot hα) _ ht'.1
  apply mul_left_cancel₀ (weylDenominator_ne_zero_of_isRegular hc hh hQ x ht'.1)
  change R.weylDenominator 𝔥 Q x * weylQuotient Q _ x.val.1 =
    R.weylDenominator 𝔥 Q x * (ε w * weylQuotient Q _ x.val.1)
  rw [mul_left_comm _ (ε w), weylQuotient_mul hc ht.isEllipticCartan hQ _ x hx,
    weylQuotient_mul hc ht.isEllipticCartan hQ _ x hx, reassemble, reassemble,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v => ?_
  change ε w * (ε v * (τ (wm w (wm v x)) : ℂ)) = ε (v * w) * (τ (wm (v * w) x) : ℂ)
  rw [cartanWeylSignature_mul hc hh hQ, rhoCoverWeylMap_mul, mul_left_comm, mul_assoc]

namespace Frame
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum} {F : Frame R 𝔥 P s}
  {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}

/-- Match a genuine character by the spectrum of its differential up to real
Weyl transport, with the central comparison needed on disconnected Cartans. -/
def SpectralParameter (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints)
    (ht : R.IsCompactCartan 𝔥) (x : RealSum) (τ : R.rhoCover 𝔥 Q →* ℂˣ) : Prop :=
  R.IsGenuineRhoCoverCharacter 𝔥 Q τ ∧
    ∃ (lam : 𝔥 →ₗ[ℝ] ℂ) (w : W) (e : Index s → ℤ), R.IsRhoCoverDifferential 𝔥 Q τ lam ∧
      SignedSpectrum x e ∧
      R.sliceWeylRate (connectedRealPointsInnerType A G R hc) ht.isThetaStableCartan lam w =
        F.weightForm e ∧ (PreconnectedSpace H ∨
          rhoCoverCentralCharacter hc τ = rhoCoverCentralCharacter hc (F.weightLift e))

include hc ht hP in
theorem spectralParameter_weightLift (hx : Discrete D x k) {e : Index s → ℤ}
    (he : SignedSpectrum x e) : F.SpectralParameter hc ht x (F.weightLift e) := by
  obtain ⟨p,b,hd,hl⟩ := F.exists_position hx he
  rw [hl]
  refine ⟨F.genuine k p b,_,1,e,F.differential k p b hh hP,he,?_,Or.inr (by rw [hl])⟩
  rw [sliceWeylRate_one hI ht, hd]

include hP hQ in
theorem SpectralParameter.occurs (hs : F.SpectralParameter hc ht x τ)
    (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (h : StrongFormula Q (rhoCoverCharacterToBase hs.1) Θ c) :
    F.SpectralFamily μ x π := by
  obtain ⟨lam,w,e,hd,he,hw,hz⟩ := hs.2
  obtain ⟨p,b,hd',hl⟩ := F.exists_position hx he
  have hg : R.IsGenuineRhoCoverCharacter 𝔥 Q (τ.comp (wm w)) :=
    isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh w.out hQ hs.1
  have hwd : R.IsRhoCoverDifferential 𝔥 Q (τ.comp (wm w)) (F.parameter k p b) := by
    rw [← hd', ← hw]
    exact isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh w.out hQ hc hd
  have hb : rhoCoverCharacterToBase hg = adapt P Q (F.base k p b) := by
    rcases hz with hconn | hz
    · let _ := hconn
      refine MonoidHom.ext fun t => F.base_eq_on_component hc ht hP hQ k p b hg hwd t ?_
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    · refine F.base_eq_adapt hc ht hP hQ k p b hg hwd ?_
      rw [← hl, ← hz]
      refine MonoidHom.ext fun z => ?_
      change τ (wm w (rhoCoverCentralLift hI Q z)) = τ (rhoCoverCentralLift hI Q z)
      rw [rhoCoverWeylMap_centralLift]
  have hf := StrongFormula.weyl hc ht hQ h w hg
  rw [hb] at hf
  have hr := F.regular_position hx.chamber ht hP (F.standardCoroots hI ht hP hind) p b
  have hε : ε w ≠ 0 := by unfold cartanWeylSignature imaginarySignature; simp
  exact (spectralFamily_iff hx).mpr ⟨p,b, StrongFormula.occurs hc hP
    (StrongFormula.of_adapt hc ht hP hQ hf) ht (F.continuous_base _ _ _)
    (mul_ne_zero (mul_ne_zero hn hε) (by simp)) hπ hΘ (F.differential k p b hh hP) hr⟩

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
