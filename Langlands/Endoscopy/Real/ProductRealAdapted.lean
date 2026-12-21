import Langlands.Endoscopy.Real.ProductRealStrong
import Langlands.Endoscopy.Real.ProductRealFamily
import Langlands.Representation.RealReductive.CartanSubgroupExponential

/-! # Changing the positive system in a signed Cartan formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup MeasureTheory CM
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)

local notation "H" => R.cartanSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "sgn" => (-1 : ℂ) ^ Finset.card (Q \ P)

/-- Base character for the same genuine character expressed using `Q` instead of `P`. -/
def adapt (P Q : Finset (𝔥 →ₗ[ℝ] ℂ)) (ψ : H →* ℂˣ) : H →* ℂˣ :=
  ψ / R.rhoShiftCharacter 𝔥 P Q

variable (ψ : R.cartanSubgroup 𝔥 →* ℂˣ)

include ht hP hQ in
theorem rootQuotient_adapt (t : H) :
    rootQuotient Q (adapt P Q ψ) t = sgn * rootQuotient P ψ t := by
  obtain ⟨x,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 P t
  let hd := daggerLie_mem_of_isThetaStableCartan ht.isThetaStableCartan
  let y := rhoCoverTransferMap hd hP hQ x
  have hη : R.rhoCoverCharacter 𝔥 Q (adapt P Q ψ) y = R.rhoCoverCharacter 𝔥 P ψ x := by
    change (x.val.2 * ∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α x.val.1) *
      (ψ x.val.1 / R.rhoShiftCharacter 𝔥 P Q x.val.1) = x.val.2 * ψ x.val.1
    rw [rhoShiftCharacter_apply, mul_assoc, mul_div_cancel]
  change rootQuotient Q (adapt P Q ψ) y.val.1 = sgn * rootQuotient P ψ x.val.1
  rw [rootQuotient_eq _ y, rootQuotient_eq _ x, hη,
    weylDenominator_rhoCoverTransferMap hd hP hQ x, div_mul_eq_div_div_swap,
    div_eq_mul_inv _ sgn, ← inv_pow, inv_neg, inv_one, mul_comm]

include hc ht hP hQ in
theorem weylQuotient_adapt (t : H) :
    weylQuotient Q (adapt P Q ψ) t = sgn * weylQuotient P ψ t := by
  let _ : Finite W := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hc) ht.isThetaStableCartan
  let _ : Fintype W := Fintype.ofFinite W
  simp only [weylQuotient, finsum_eq_sum_of_fintype, Finset.mul_sum,
    rootQuotient_adapt ht hP hQ ψ]

variable {ψ} {Θ : R.zeroGroup → ℂ} {c : ℂ}

include hc ht hP hQ in
theorem StrongFormula.of_adapt (h : StrongFormula Q (adapt P Q ψ) Θ c) :
    StrongFormula P ψ Θ (c * sgn) := by
  intro t hr
  rw [h t hr, weylQuotient_adapt hc ht hP hQ, mul_assoc]

namespace Frame
variable {s : Shape} (F : Frame R 𝔥 P s) (k : s.I → ℕ) (p : Position s)
  (flip : Orthogonal s → Bool) {τ : R.rhoCover 𝔥 Q →* ℂˣ}

include ht hP hQ in
theorem adapt_exp (Y : R.cartanZeroLieAlgebra 𝔥) (b : H)
    (hb : (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y) :
    (adapt P Q (F.base k p flip) b : ℂ) = Complex.exp
      ((F.parameter k p flip - R.rhoFunctional 𝔥 Q) (R.cartanZeroToCartan 𝔥 Y)) := by
  have hξ (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ Q \ P) : (R.cartanRootCharacter 𝔥 α b : ℂ) =
      Complex.exp (α (R.cartanZeroToCartan 𝔥 Y)) :=
    cartanRootCharacter_cartanZeroExp_of_finrank_one
      (R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan
        (hQ.isCartanRoot (Finset.mem_sdiff.mp hα).1)) Y b hb
  rw [adapt, MonoidHom.div_apply, Units.val_div_eq_div_val, F.base_exp k p flip Y b hb,
    rhoShiftCharacter_apply, Units.coe_prod, Finset.prod_congr rfl hξ, ← Complex.exp_sum,
    ← Complex.exp_sub, ← rhoFunctional_add_sum_sdiff hP hQ, ← sub_sub,
    LinearMap.sub_apply _ (∑ α ∈ Q \ P, α), LinearMap.sum_apply]

include hc ht hP hQ in
/-- The comparison on the identity component uses just the differential. -/
theorem base_eq_on_component (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ)
    (hd : R.IsRhoCoverDifferential 𝔥 Q τ (F.parameter k p flip))
    (b : H) (hb : b ∈ connectedComponent (1 : H)) :
    rhoCoverCharacterToBase hg b = adapt P Q (F.base k p flip) b := by
  obtain ⟨Y,hY⟩ := R.exists_cartanZeroExp_of_mem_connectedComponent hc
    ht.isThetaStableCartan.1 hb
  apply Units.ext
  rw [rhoCoverCharacterToBase_exp hg hd Y b hY.symm, F.adapt_exp ht hP hQ k p flip Y b hY.symm]

include hc ht hP hQ in
/-- Agreement on the canonical central lifts supplies the component data. -/
theorem base_eq_adapt (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ)
    (hd : R.IsRhoCoverDifferential 𝔥 Q τ (F.parameter k p flip))
    (hz : rhoCoverCentralCharacter hc τ = rhoCoverCentralCharacter hc (F.lift k p flip)) :
    rhoCoverCharacterToBase hg = adapt P Q (F.base k p flip) := by
  have hI := connectedRealPointsInnerType A G R hc
  refine MonoidHom.ext fun t => ?_
  obtain ⟨z,hz',b,hb,rfl⟩ := exists_center_mul_of_mem_ellipticCartan hc hI ht.isEllipticCartan t
  rw [map_mul, map_mul, F.base_eq_on_component hc ht hP hQ k p flip hg hd b hb]
  congr 1
  let z' : R.cartanCentralSubgroup 𝔥 := ⟨z,hz'⟩
  have he := DFunLike.congr_fun hz z'
  change τ (rhoCoverCentralLift hI Q z') = 1 * F.base k p flip z at he
  have hξ : R.rhoShiftCharacter 𝔥 P Q z = 1 := by
    rw [rhoShiftCharacter_apply]
    exact Finset.prod_eq_one fun α _ => cartanRootCharacter_eq_one_of_mem_cartanCentralSubgroup hI α z'
  change rhoCoverCharacterToBase hg (rhoCoverCentralLift hI Q z').val.1 =
    F.base k p flip z / R.rhoShiftCharacter 𝔥 P Q z
  rw [rhoCoverCharacterToBase_apply, he, hξ, one_mul, div_one]
  exact div_one _

variable {F k p flip} {D : RealData.{r} s} {x : RealSum} {μ : Measure R.zeroGroup}
  {π : HilbertRepresentation.{v,w} G}

include hc ht hP hQ in
theorem family_of_adapt (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (C : Chamber s k) (flip : Orthogonal s → Bool)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (h : StrongFormula Q (adapt P Q (F.base k C.place flip)) Θ c) :
    F.Family μ x π := by
  have hf := StrongFormula.of_adapt hc ht hP hQ h
  have hF := F.standardCoroots (connectedRealPointsInnerType A G R hc) ht hP hind
  exact ⟨k,hx.weightModel,hx.weights,C,flip,StrongFormula.occurs hc hP hf ht
    (F.continuous_base _ _ _) (mul_ne_zero hn (by simp)) hπ hΘ
    (F.differential k C.place flip ht.isThetaStableCartan hP) (F.regular C flip ht hP hF)⟩

include hc ht hP hQ in
/-- Membership from the formula for a genuine character in its own positive system. -/
theorem family_of_strong (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (C : Chamber s k) (flip : Orthogonal s → Bool)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ)
    (hd : R.IsRhoCoverDifferential 𝔥 Q τ (F.parameter k C.place flip))
    (hz : rhoCoverCentralCharacter hc τ = rhoCoverCentralCharacter hc (F.lift k C.place flip))
    (hn : c ≠ 0) (h : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) : F.Family μ x π := by
  rw [F.base_eq_adapt hc ht hP hQ k C.place flip hg hd hz] at h
  exact family_of_adapt hc ht hP hQ hind hx C flip hπ hΘ hn h

include hc ht hP hQ in
/-- For a connected Cartan, the differential already determines the base character. -/
theorem family_of_strong_connected [PreconnectedSpace H]
    (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (C : Chamber s k) (flip : Orthogonal s → Bool)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ)
    (hd : R.IsRhoCoverDifferential 𝔥 Q τ (F.parameter k C.place flip))
    (hn : c ≠ 0) (h : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c) : F.Family μ x π := by
  have hb : rhoCoverCharacterToBase hg = adapt P Q (F.base k C.place flip) := by
    refine MonoidHom.ext fun b => F.base_eq_on_component hc ht hP hQ k C.place flip hg hd b ?_
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  rw [hb] at h
  exact family_of_adapt hc ht hP hQ hind hx C flip hπ hΘ hn h

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
