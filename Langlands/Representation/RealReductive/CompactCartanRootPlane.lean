import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCartanWeightPairing

/-! # Real planes of imaginary roots -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Two real vectors in the compact Lie algebra describing an imaginary root plane.
The Cartan rotates the plane and the bracket points along the trace dual of the root. -/
def IsCompactCartanRootPlane (α : h →ₗ[ℝ] ℂ) (X Y : R.lieAlgebra) : Prop :=
  X ∈ R.realKAlgebra ∧ Y ∈ R.realKAlgebra ∧ X ≠ 0 ∧
    (∀ Z : h, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X) ∧
    ⁅X, Y⁆ = R.lieAlgebraTraceForm X X • (R.corootVector h α : R.lieAlgebra)

/-- Two real vectors in the noncompact part of the Cartan decomposition describing an
imaginary root plane. The Cartan rotates the plane and the bracket is a multiple of the
trace dual of the root. -/
def IsNoncompactCartanRootPlane (α : h →ₗ[ℝ] ℂ) (X Y : R.lieAlgebra) : Prop :=
  X ∈ R.pSpace ∧ Y ∈ R.pSpace ∧ X ≠ 0 ∧
    (∀ Z : h, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X) ∧
    ⁅X, Y⁆ = R.lieAlgebraTraceForm X X • (R.corootVector h α : R.lieAlgebra)

private theorem complexLieAlgebraCoefficient_mem_realKAlgebra (f : ℂ →ₗ[ℝ] ℝ)
    {E : R.complexLieAlgebra} (hE : E ∈ R.kAlgebra) :
    R.complexLieAlgebraCoefficient f E ∈ R.realKAlgebra := by
  obtain ⟨T, rfl⟩ := hE
  induction T using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, complexLieAlgebraCoefficient_tmul]
    exact R.realKAlgebra.smul_mem (f z) X.property
  | add T U hT hU => simpa only [map_add] using R.realKAlgebra.add_mem hT hU

private theorem exists_im_ne_zero {α : h →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot h α) :
    ∃ Z : h, (α Z).im ≠ 0 := by
  by_contra! he
  apply hα.1.1
  ext Z
  exact Complex.ext (hα.2 Z) (he Z)

private theorem imaginaryRootPlane_bracket
    (hh : R.IsCartanSubalgebra h) (α : h →ₗ[ℝ] ℂ) {X Y : R.lieAlgebra}
    (hLie : ∀ Z : h, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X) :
    ⁅X, Y⁆ = R.lieAlgebraTraceForm X X • (R.corootVector h α : R.lieAlgebra) := by
  have hK : ⁅X, Y⁆ ∈ h := by
    rw [← hh.self_normalizing]
    apply (h.mem_normalizer_iff _).mpr
    intro Z hZ
    have hZ' := hLie ⟨Z, hZ⟩
    have hcomm : ⁅Z, ⁅X, Y⁆⁆ = 0 := by
      rw [leibniz_lie, hZ'.1, hZ'.2, smul_lie, lie_smul, lie_self, lie_self, smul_zero,
        smul_zero, add_zero]
    rw [← lie_skew, hcomm, neg_zero]
    exact h.zero_mem
  let H := R.corootVector h α
  let s := R.lieAlgebraTraceForm X X
  have hH : R.IsCorootVector h α H :=
    R.isCorootVector_corootVector h (R.existsUnique_isCorootVector hh α).exists
  have hDiff : ⁅X, Y⁆ - s • (H : R.lieAlgebra) ∈ h :=
    h.sub_mem hK (h.smul_mem s H.property)
  apply sub_eq_zero.mp (R.eq_zero_of_cartanTraceForm_eq_zero hh hDiff ?_)
  intro Z hZ
  have hOpp : ⁅Y, Z⁆ = -((α ⟨Z, hZ⟩).im • X) := by
    rw [← lie_skew, (hLie ⟨Z, hZ⟩).2]
  have hTrace := R.lieAlgebraTraceForm_lie_left Y X Z
  rw [← lie_skew, hOpp, map_neg, LinearMap.neg_apply, map_neg, neg_neg, map_smul,
    smul_eq_mul] at hTrace
  have hTraceH : R.lieAlgebraTraceForm (H : R.lieAlgebra) Z = -(α ⟨Z, hZ⟩).im := by
    rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact neg_eq_iff_eq_neg.mp (hH ⟨Z, hZ⟩)
  change R.lieAlgebraTraceForm (⁅X, Y⁆ - s • (H : R.lieAlgebra)) Z = 0
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hTraceH]
  dsimp only [s]
  linarith

private theorem imaginaryRootPlane_rotation {α : h →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot h α) {X Y : R.lieAlgebra}
    (hE : (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h α)
    (Z : h) : ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X := by
  let Zc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
  have hEig := (R.mem_cartanRootSpace h).mp hE Z
  change ⁅Zc, _⁆ = _ at hEig
  rw [lie_add Zc, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul,
    smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] at hEig
  simp only [smul_eq_mul, mul_one] at hEig
  constructor
  · simpa [Complex.mul_re, hα.2 Z, neg_smul] using
      congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hEig
  · simpa [Complex.mul_im, hα.2 Z] using
      congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hEig

/-- Real and imaginary parts of a nonzero compact imaginary root vector form a root plane. -/
theorem exists_isCompactCartanRootPlane (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) (hαk : R.IsCompactRoot h α) :
    ∃ X Y : R.lieAlgebra, R.IsCompactCartanRootPlane α X Y ∧
      (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h α := by
  obtain ⟨E, hE, hE0⟩ := (Submodule.ne_bot_iff _).mp hα.1.2
  have hk : E ∈ R.kAlgebra := hαk.2 hE
  obtain ⟨X, Y, hXY⟩ := R.exists_eq_one_tmul_add_I_tmul E
  have hX : X ∈ R.realKAlgebra := by
    have h := R.complexLieAlgebraCoefficient_mem_realKAlgebra Complex.reLm hk
    simpa [hXY] using h
  have hY : Y ∈ R.realKAlgebra := by
    have h := R.complexLieAlgebraCoefficient_mem_realKAlgebra Complex.imLm hk
    simpa [hXY] using h
  have hRoot : (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h α := hXY ▸ hE
  have hLie := R.imaginaryRootPlane_rotation hα hRoot
  obtain ⟨Z, hZ⟩ := R.exists_im_ne_zero hα
  have hX0 : X ≠ 0 := by
    intro hX0
    have hYZ := (hLie Z).1
    rw [hX0, lie_zero, eq_comm, smul_eq_zero] at hYZ
    have hY0 := hYZ.resolve_left (neg_ne_zero.mpr hZ)
    apply hE0
    simp [hXY, hX0, hY0]
  exact ⟨X, Y, ⟨hX, hY, hX0, hLie, R.imaginaryRootPlane_bracket hh α hLie⟩, hRoot⟩

/-- The symmetric parts of the coefficients of a root vector outside `𝔨_ℂ` give a
noncompact imaginary root plane on a compact Cartan. -/
theorem exists_isNoncompactCartanRootPlane (hh : R.IsCompactCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsRoot h α) (hαk : ¬R.IsCompactRoot h α) :
    ∃ X Y : R.lieAlgebra, R.IsNoncompactCartanRootPlane α X Y := by
  have hImag : R.IsImaginaryCartanRoot h α := ⟨hα, (compactCartanRootNegation R h hh α hα).1⟩
  have hex : ∃ E ∈ R.cartanRootSpace h α, E ∉ R.kAlgebra := by
    by_contra! h
    exact hαk ⟨hα, h⟩
  obtain ⟨E, hE, hEk⟩ := hex
  obtain ⟨X, Y, hXY⟩ := R.exists_eq_one_tmul_add_I_tmul E
  have hRoot : (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h α := hXY ▸ hE
  have hLie := R.imaginaryRootPlane_rotation hImag hRoot
  let Xp := X + R.daggerLie X
  let Yp := Y + R.daggerLie Y
  have hp (W : R.lieAlgebra) : W + R.daggerLie W ∈ R.pSpace := by
    apply R.mem_pSpace.mpr
    have he : R.daggerLie (W + R.daggerLie W) = W + R.daggerLie W := by
      rw [map_add, daggerLie_daggerLie, add_comm]
    exact congrArg (fun V : R.lieAlgebra => (V : A)) he
  have hSymmLie (Z : h) (W : R.lieAlgebra) :
      ⁅(Z : R.lieAlgebra), W + R.daggerLie W⁆ =
        ⁅(Z : R.lieAlgebra), W⁆ + R.daggerLie ⁅(Z : R.lieAlgebra), W⁆ := by
    have hd : R.daggerLie (Z : R.lieAlgebra) = -(Z : R.lieAlgebra) :=
      Subtype.ext (R.mem_realKAlgebra.mp (hh.2 Z.property))
    rw [lie_add, R.daggerLie_lie, hd, lie_neg, lie_skew]
  have hLieP (Z : h) : ⁅(Z : R.lieAlgebra), Xp⁆ = -(α Z).im • Yp ∧
      ⁅(Z : R.lieAlgebra), Yp⁆ = (α Z).im • Xp := by
    constructor
    · rw [hSymmLie, (hLie Z).1, map_smul, ← smul_add]
    · rw [hSymmLie, (hLie Z).2, map_smul, ← smul_add]
  have hXp : Xp ≠ 0 := by
    intro hX
    obtain ⟨Z, hZ⟩ := R.exists_im_ne_zero hImag
    have hYZ := (hLieP Z).1
    rw [hX, lie_zero, eq_comm, smul_eq_zero] at hYZ
    have hY := hYZ.resolve_left (neg_ne_zero.mpr hZ)
    have hk (W : R.lieAlgebra) (hW : W + R.daggerLie W = 0) : W ∈ R.realKAlgebra :=
      R.mem_realKAlgebra.mpr
        (congrArg (fun V : R.lieAlgebra => (V : A)) (eq_neg_of_add_eq_zero_right hW))
    apply hEk
    rw [hXY]
    apply R.kAlgebra.add_mem
    · exact Submodule.tmul_mem_baseChange_of_mem _ (hk X hX)
    · exact Submodule.tmul_mem_baseChange_of_mem _ (hk Y hY)
  exact ⟨Xp, Yp, hp X, hp Y, hXp, hLieP, R.imaginaryRootPlane_bracket hh.1 α hLieP⟩

/-- A noncompact imaginary root plane admits a normalization in which the bracket of
the two symmetric vectors is the Cartan vector on which the root takes the value `i`. -/
theorem exists_normalizedNoncompactCartanRootPlane (hh : R.IsCompactCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsRoot h α) (hαk : ¬R.IsCompactRoot h α) :
    ∃ (T : h) (U V : R.lieAlgebra), (α T).im = 1 ∧
      R.IsNoncompactCartanRootPlane α U V ∧ ⁅U, V⁆ = (T : R.lieAlgebra) := by
  obtain ⟨X, Y, hX, hY, hX0, hLie, hBracket⟩ := R.exists_isNoncompactCartanRootPlane hh hα hαk
  let H := R.corootVector h α
  let a := (α H).im
  let s := R.lieAlgebraTraceForm X X
  have ha : 0 < a := by
    change 0 < R.rootPairing h α α
    rw [← R.compactCartanWeightPairing_eq_rootPairing h hh]
    exact R.compactCartanWeightPairing_self_pos h hh (compactCartanRootNegation R h hh α hα).1 hα.1
  have hs : 0 < s := by
    change 0 < R.lieAlgebraTraceForm X X
    have hpos := R.dagger_isPositive (X : A) (fun he => hX0 (Subtype.ext he))
    rw [R.mem_pSpace.mp hX] at hpos
    simpa only [R.lieAlgebraTraceForm_apply, regularTrace_apply] using hpos
  let T : h := a⁻¹ • H
  let c := (Real.sqrt (s * a))⁻¹
  have hd : 0 < Real.sqrt (s * a) := Real.sqrt_pos_of_pos (mul_pos hs ha)
  have hc : c ≠ 0 := inv_ne_zero hd.ne'
  let U := c • X
  let V := c • Y
  have hLieUV (Z : h) : ⁅(Z : R.lieAlgebra), U⁆ = -(α Z).im • V ∧
      ⁅(Z : R.lieAlgebra), V⁆ = (α Z).im • U := by
    constructor
    · rw [lie_smul, (hLie Z).1, smul_comm c]
    · rw [lie_smul, (hLie Z).2, smul_comm c]
  refine ⟨T, U, V, ?_, ⟨R.pSpace.smul_mem c hX, R.pSpace.smul_mem c hY, smul_ne_zero hc hX0,
    hLieUV, R.imaginaryRootPlane_bracket hh.1 α hLieUV⟩, ?_⟩
  · change (α (a⁻¹ • H)).im = 1
    rw [map_smul, Complex.real_smul, Complex.mul_im]
    simpa [a] using inv_mul_cancel₀ ha.ne'
  · have hscale : c * c * s = a⁻¹ := by
      dsimp only [c]
      field_simp [hd.ne', ha.ne']
      nlinarith [Real.sq_sqrt (mul_nonneg hs.le ha.le)]
    change ⁅c • X, c • Y⁆ = a⁻¹ • (H : R.lieAlgebra)
    rw [smul_lie, lie_smul, smul_smul, hBracket, smul_smul, hscale]

/-- The complex triple of a normalized noncompact root plane has the split real-form
conjugation, which interchanges the raising and lowering vectors and negates the
diagonal vector. -/
theorem normalizedNoncompactCartanRootPlane_sl2 {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : R.lieAlgebra} (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    let H : R.complexLieAlgebra := ((-2 : ℂ) * Complex.I) ⊗ₜ[ℝ] (T : R.lieAlgebra)
    let E : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V
    let F : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] U - Complex.I ⊗ₜ[ℝ] V
    let σ := TensorProduct.map Complex.conjAe.toLinearMap
      (LinearMap.id : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    IsSl2Triple H E F ∧ σ E = F ∧ σ H = -H := by
  obtain ⟨_, _, hU, hLie, _⟩ := hUV
  have hTU : ⁅(T : R.lieAlgebra), U⁆ = -V := by
    simpa [hT] using (hLie T).1
  have hTV : ⁅(T : R.lieAlgebra), V⁆ = U := by
    simpa [hT] using (hLie T).2
  have hVU : ⁅V, U⁆ = -(T : R.lieAlgebra) := by
    rw [← lie_skew, hBracket]
  have hT0 : (T : R.lieAlgebra) ≠ 0 := by
    intro he
    apply hU
    simpa [he] using hTV.symm
  let c : ℂ := (-2 : ℂ) * Complex.I
  have hc : c * Complex.I = 2 := by
    rw [show c = -2 * Complex.I by rfl, mul_assoc, Complex.I_mul_I]
    ring
  have hIc : Complex.I + Complex.I = -c := by
    dsimp only [c]
    ring
  dsimp only
  change IsSl2Triple (c ⊗ₜ[ℝ] (T : R.lieAlgebra)) _ _ ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro hn
    have he := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hn
    rw [complexLieAlgebraCoefficient_tmul, map_zero, smul_eq_zero] at he
    exact he.elim (by norm_num [c, Complex.mul_im]) hT0
  · rw [add_lie, lie_sub, lie_sub, lie_self, lie_self, zero_sub, sub_zero,
      LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      hBracket, hVU, one_mul, mul_one, TensorProduct.tmul_neg,
      ← neg_add, ← TensorProduct.add_tmul, ← TensorProduct.neg_tmul, hIc, neg_neg]
  · rw [lie_add, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      hTU, hTV, mul_one, hc, TensorProduct.tmul_neg, ← TensorProduct.neg_tmul,
      two_nsmul, add_add_add_comm, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
      hIc, one_add_one_eq_two, add_comm]
  · rw [lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      hTU, hTV, mul_one, hc, TensorProduct.tmul_neg, two_nsmul, sub_add_sub_comm,
      ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hIc, one_add_one_eq_two,
      TensorProduct.neg_tmul]
    abel
  · rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp [Complex.conj_I, TensorProduct.neg_tmul, sub_eq_add_neg]
  · rw [TensorProduct.map_tmul]
    have h2 : (starRingEnd ℂ) 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
    simp [Complex.conj_I, TensorProduct.neg_tmul, h2]

end Langlands.RealReductive.RealReductiveGroup
