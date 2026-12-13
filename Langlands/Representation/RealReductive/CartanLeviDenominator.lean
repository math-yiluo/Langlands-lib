import Langlands.Representation.RealReductive.CartanNilradicalRootDeterminant
import Langlands.Representation.RealReductive.CartanFullLeviRoots
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.CartanRootComplexConjugation
import Langlands.Representation.RealReductive.CartanInvariantIntegralChange
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # The Weyl denominator under Cartan-to-Levi reduction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup Classical
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem prod_conjugate_pairs {ι : Type*} (σ : ι → ι) (hσ : Function.Involutive σ)
    (f g : ι → ℂ) (s : Finset ι) (hs : ∀ i ∈ s, σ i ∈ s)
    (he : ∀ i ∈ s, σ i = i → f i = g i)
    (hp : ∀ i ∈ s, σ i ≠ i → f i * f (σ i) = g i * g (σ i)) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
  induction s using Finset.strongInduction with | H s ih => ?_
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have hsub : {x, σ x} ⊆ s := by simp [Finset.insert_subset_iff, hx, hs]
  have heq : ∏ i ∈ ({x, σ x} : Finset ι), f i = ∏ i ∈ ({x, σ x} : Finset ι), g i := by
    by_cases h : σ x = x
    · simp [h, he x hx h]
    · simpa [Ne.symm h] using hp x hx h
  have hlt : s \ {x, σ x} ⊂ s := Finset.ssubset_iff.mpr ⟨x, by simp [Finset.insert_subset_iff, hx]⟩
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub (f := g), heq]
  congr 1
  refine ih _ hlt ?_ (fun i hi => he i (Finset.sdiff_subset hi))
    (fun i hi => hp i (Finset.sdiff_subset hi))
  intro i hi
  have hmem := hs i (Finset.sdiff_subset hi)
  have h1 := hσ i
  have h2 := hσ x
  grind

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
  (had : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re)

private theorem not_real_of_imaginary {α : 𝔥 →ₗ[ℝ] ℂ} (hi : R.IsImaginaryCartanRoot 𝔥 α) :
    ¬ R.IsRealCartanRoot 𝔥 α := by
  intro hr
  exact hi.1.1 (LinearMap.ext fun Y => Complex.ext (hi.2 Y) (hr.2 Y))

include h𝔥 hSplit hΦ had in
private theorem signed_nonimaginary_prod (h : R.cartanSubgroup 𝔥) :
    (∏ α ∈ Φ.filter (fun α => ¬ R.IsImaginaryCartanRoot 𝔥 α),
      signedCartanDenominatorFactor h α) =
    ∏ α ∈ Φ.filter (fun α => ¬ R.IsImaginaryCartanRoot 𝔥 α),
      (‖cartanDenominatorFactor h α‖ : ℂ) := by
  let H : 𝔥 := ⟨P.regularLie, P.regularLie_mem_of_splitPart_eq hSplit⟩
  have hf (α : 𝔥 →ₗ[ℝ] ℂ) (hα : R.IsCartanRoot 𝔥 α) :
      conjugateCartanRoot α = α ↔ R.IsRealCartanRoot 𝔥 α := by
    constructor
    · intro he
      refine ⟨hα, fun Y => ?_⟩
      have hi := congrArg Complex.im (LinearMap.congr_fun he Y)
      simp only [conjugateCartanRoot_apply, Complex.conj_im] at hi
      linarith
    · intro hr
      exact LinearMap.ext fun Y => Complex.ext rfl (by simp [hr.2 Y])
  refine prod_conjugate_pairs conjugateCartanRoot conjugateCartanRoot_conjugate _ _ _ ?_ ?_ ?_
  · intro α hα
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hα
    have hr := isCartanRoot_conjugate (hΦ.isCartanRoot hm)
    have hp : 0 < (conjugateCartanRoot α H).re := by
      simpa using had α hm hn H rfl
    refine Finset.mem_filter.mpr ⟨?_, fun hi => hp.ne' (hi.2 H)⟩
    rcases (hΦ.1 _).mp hr with h | h
    · exact h
    have hneg : (-conjugateCartanRoot α H).re < 0 := by rw [Complex.neg_re]; linarith
    have hni : ¬ R.IsImaginaryCartanRoot 𝔥 (-conjugateCartanRoot α) :=
      fun hi => hneg.ne (hi.2 H)
    exact False.elim (hneg.not_ge (had _ h hni H rfl).le)
  · intro α hα hh
    exact ite_eq_left ((hf α (hΦ.isCartanRoot (Finset.mem_filter.mp hα).1)).mp hh)
  · intro α hα hh
    have hr := hΦ.isCartanRoot (Finset.mem_filter.mp hα).1
    have hn := mt (hf α hr).mpr hh
    have hn' : ¬ R.IsRealCartanRoot 𝔥 (conjugateCartanRoot α) := by
      intro h'
      have he := (hf _ (isCartanRoot_conjugate hr)).mpr h'
      exact hh (he.symm.trans (conjugateCartanRoot_conjugate α))
    have hd : cartanDenominatorFactor h (conjugateCartanRoot α) = conj (cartanDenominatorFactor h α) := by
      simp only [cartanDenominatorFactor, cartanRootCharacter_conjugate h𝔥 hr, map_sub,
        map_one, map_inv₀]
    rw [signedCartanDenominatorFactor, ite_eq_right hn, signedCartanDenominatorFactor, ite_eq_right hn', hd,
      Complex.mul_conj', RCLike.norm_conj, sq]

local notation "L" => P.leviGroup
local notation "B" => P.leviCartan 𝔥

include h𝔥 hSplit in
private theorem imaginary_character_at_split {α : 𝔥 →ₗ[ℝ] ℂ}
    (hi : R.IsImaginaryCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥)
    (t : (L).cartanSubgroup B) (Y : P.splitZeroPart)
    (htY : ((P.leviZeroToSlice (t : (L).zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
      R.zeroGroup) = (h : R.zeroGroup)) :
    (L).cartanRootCharacter B (α.comp P.leviCartanInclusion) t = R.cartanRootCharacter 𝔥 α h := by
  let a : R.cartanSubgroup 𝔥 := ⟨P.leviZeroInclusion t,
    (P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit _).mpr t.property⟩
  rw [P.fullLeviCartanRootCharacter_eq h𝔥 hSplit Langlands.RealReductive.zeroLeviLieAlgebra hi t a rfl]
  obtain ⟨Z, hZ, hZ0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hi.1.2
  have hY : ((Y : P.splitPart) : 𝔸) ∈
      (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype :=
    hSplit ▸ (Y : P.splitPart).property
  obtain ⟨X, hX, hXY⟩ := Submodule.mem_map.mp hY
  let A : 𝔥 := ⟨X, hX.1⟩
  have he : α A = 0 := Complex.ext (hi.2 A)
    (cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hi.1 A hX.2)
  have hG : ((h : R.zeroGroup) : G) = ((a : R.zeroGroup) : G) * R.exp (A : R.lieAlgebra) := by
    have h' : (A : R.lieAlgebra) = ⟨((Y : P.splitPart) : 𝔸), P.splitPart_le (Y : P.splitPart).2⟩ :=
      Subtype.ext hXY
    rw [h', ← htY]
    rfl
  apply Units.ext
  apply smul_left_injective ℂ hZ0
  dsimp only
  rw [← complexAdjoint_eq_rootCharacter_smul h𝔥 hi.1 a hZ,
    ← complexAdjoint_eq_rootCharacter_smul h𝔥 hi.1 h hZ, hG, map_mul]
  change _ = R.complexAdjoint ((a : R.zeroGroup) : G) (R.complexAdjoint (R.exp _) Z)
  rw [R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hZ A, he, Complex.exp_zero, one_smul]

include h𝔥 hSplit in
private theorem signed_imaginary_prod (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥)
    (t : (L).cartanSubgroup B) (Y : P.splitZeroPart)
    (htY : ((P.leviZeroToSlice (t : (L).zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
      R.zeroGroup) = (h : R.zeroGroup)) :
    (∏ α ∈ P.fullLeviPositiveSystem Φ, signedCartanDenominatorFactor t α) =
      ∏ α ∈ Φ.filter (R.IsImaginaryCartanRoot 𝔥), signedCartanDenominatorFactor h α := by
  have hinj : Function.Injective (fun α : 𝔥 →ₗ[ℝ] ℂ => α.comp P.leviCartanInclusion) :=
    fun _ _ hab => LinearMap.ext fun X => DFunLike.congr_fun hab (P.toLeviCartan h𝔥 hSplit X)
  rw [fullLeviPositiveSystem, Finset.prod_image hinj.injOn]
  refine Finset.prod_congr rfl fun α hα => ?_
  have hi := (Finset.mem_filter.mp hα).2
  have hi' : (L).IsImaginaryCartanRoot B (α.comp P.leviCartanInclusion) :=
    ⟨(P.isFullLeviCartanRoot_iff h𝔥 hSplit Langlands.RealReductive.zeroLeviLieAlgebra α).mpr hi,
      fun X => hi.2 (P.leviCartanInclusion X)⟩
  rw [signedCartanDenominatorFactor, ite_eq_right (not_real_of_imaginary hi'),
    signedCartanDenominatorFactor, ite_eq_right (not_real_of_imaginary hi),
    cartanDenominatorFactor, P.imaginary_character_at_split h𝔥 hSplit hi h t Y htY]
  rfl

private theorem cancel_jacobian (z w b : ℂ) (hw : w ≠ 0) (r D d : ℝ) (hD : 0 < D)
    (he : D = Real.exp (2 * r) * d) :
    z * (b * (d : ℂ)) * ((Real.exp r : ℂ) / D) =
      z * (Real.exp (-r) : ℂ) / w * (w * b) := by
  have hn : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have he' : (D : ℂ) * (Real.exp (-r) : ℂ) = (Real.exp r : ℂ) * d := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, he, mul_right_comm, ← Real.exp_add,
      show 2 * r + -r = r by ring]
  conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ hw]
  rw [← mul_div_assoc, div_eq_iff hn]
  calc
    _ = z * b * ((Real.exp r : ℂ) * d) := by ring
    _ = _ := by rw [← he']; ring

include h𝔥 hSplit hΦ had in
/-- The signed Weyl denominator times the orbital Jacobian factor reduces to the signed
Levi denominator times the ratio of the two cover coordinates and `exp (-ρ(Y))`. -/
theorem signedWeylDenominator_levi_reduction (x : R.rhoCover 𝔥 Φ)
    (hreg : ∀ α ∈ Φ, ((R.cartanRootCharacter 𝔥 α x.val.1 : ℂˣ) : ℂ) ≠ 1)
    (t : (L).cartanSubgroup B) (Y : P.splitZeroPart)
    (htY : ((P.leviZeroToSlice (t : (L).zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
      R.zeroGroup) = (x.val.1 : R.zeroGroup))
    (w : ℂˣ) (hw : (t, w) ∈ (L).rhoCover B (P.fullLeviPositiveSystem Φ)) :
    let D := P.nilradicalLangJacobian
      (P.leviSliceToLevi (P.leviZeroToSlice (t : (L).zeroGroup) * P.splitZeroExp Y))⁻¹
    (R.realRootSign 𝔥 Φ x.val.1 : ℂ) * R.weylDenominator 𝔥 Φ x *
        ((Real.exp (P.rho (Y : P.splitPart)) : ℂ) / D) =
      ((x.val.2 : ℂ) * (Real.exp (-P.rho (Y : P.splitPart)) : ℂ) / (w : ℂ)) *
        (((L).realRootSign B (P.fullLeviPositiveSystem Φ) t : ℂ) *
          (L).weylDenominator B (P.fullLeviPositiveSystem Φ) ⟨(t, w), hw⟩) := by
  intro D
  let z := P.leviSliceToLevi (P.leviZeroToSlice (t : (L).zeroGroup) * P.splitZeroExp Y)
  have hz : (z : G) = ((x.val.1 : R.zeroGroup) : G) :=
    congrArg (fun y : R.zeroGroup => (y : G)) htY
  have hD : 0 < D := P.nilradicalLangJacobian_pos_of_injective z⁻¹
    (P.injective_nilradicalLangLinear_inv_of_rootCharacter_ne_one h𝔥 hSplit hΦ x.val.1 hreg z hz)
  have hcoord : P.splitCoord z = (Y : P.splitPart) :=
    P.splitCoord_mul_splitPartExp (m := ((t : (L).zeroGroup) : P.leviSubgroup))
      ⟨((t : (L).zeroGroup) : P.leviSubgroup).2, (t : (L).zeroGroup).2⟩ (Y : P.splitPart)
  have he := P.nilradicalLangJacobian_inv_eq_prod h𝔥 hSplit hΦ had x.val.1 z hz
  rw [hcoord] at he
  have hL := realRootSign_mul_weylDenominator (P.leviCartan_isElliptic h𝔥 hSplit).1
    (⟨(t, w), hw⟩ : (L).rhoCover B (P.fullLeviPositiveSystem Φ))
  dsimp only at hL
  rw [realRootSign_mul_weylDenominator h𝔥 x, hL,
    ← Finset.prod_filter_mul_prod_filter_not Φ (R.IsImaginaryCartanRoot 𝔥)
      (signedCartanDenominatorFactor x.val.1),
    P.signed_imaginary_prod h𝔥 hSplit Φ x.val.1 t Y htY,
    P.signed_nonimaginary_prod h𝔥 hSplit hΦ had x.val.1, ← Complex.ofReal_prod]
  exact cancel_jacobian _ _ _ (Units.ne_zero w) _ _ _ hD he

end Langlands.RealReductive.ParabolicPair
