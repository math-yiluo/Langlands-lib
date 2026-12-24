import Langlands.Endoscopy.LieKernel.Weil
import Langlands.Theta.WeilIndex.OneDimensional
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport

/-! # Weil phases for the invariant half quadratic form: proof

The module proves `Langlands.Endoscopy.LieKernel.WeilStatement` as
`Langlands.Endoscopy.LieKernel.weil`. The phase `x ↦ ψ(B(x, x)/2)` of a symmetric
nondegenerate form is a character of second degree with bicharacter `ψ ∘ B`
(`WeilProof.isCharacterOfSecondDegree_halfPhase`), the Weil index stabilizes beyond the
annihilator of a compact open subgroup on which the phase is trivial
(`WeilProof.exists_threshold`), it is the product of the one-dimensional indices along an
orthogonal basis (`WeilProof.weilIndex_halfPhase_basis`), and its eighth power is one
(`WeilProof.weilIndex_halfPhase_pow_eight`): each one-dimensional index is computed on the
universe-zero model `Shrink.{0} F` of the field, where `Theta.weilIndexOne_pow_eight` applies.
-/

noncomputable section

open MeasureTheory
open Langlands.HarmonicAnalysis Langlands.Theta Langlands.Theta.WeilIndex.Internal

namespace Langlands.Endoscopy.LieKernel

namespace WeilProof

universe u v w

section Phase

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Space

variable {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V] in
/-- `ψ(B(x + y, x + y)/2) = ψ(B(x, x)/2) ψ(B(y, y)/2) ψ(B(x, y))` for a symmetric form `B`. -/
theorem halfPhase_add [NeZero (2 : F)] (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : ∀ x y, B x y = B y x) (x y : V) :
    ψ.complex (B (x + y) (x + y) / 2) =
      ψ.complex (B x x / 2) * ψ.complex (B y y / 2) *
        UnitConjugation.pairingCharacter ψ B x y := by
  rw [UnitConjugation.pairingCharacter, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simp only [map_add, LinearMap.add_apply]
  rw [hs y x]
  field_simp
  ring

/-- The phase `x ↦ ψ(B(x, x)/2)` is continuous. -/
theorem continuous_halfPhase (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F V) :
    Continuous fun x => ψ.complex (B x x / 2) := by
  have h := IsModuleTopology.continuous_bilinear_of_finite_left B
  exact ψ.continuous_complex.comp ((h.comp (continuous_id.prodMk continuous_id)).div_const 2)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V] in
/-- The half phase does not vanish. -/
theorem halfPhase_ne_zero (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F V)
    (x : V) : ψ.complex (B x x / 2) ≠ 0 := by
  intro h
  have := ψ.norm_complex (B x x / 2)
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- **The half phase is a character of second degree** (GKT 3.1.3 for `q(x) = B(x, x)/2`):
for a symmetric nondegenerate form `B`, `x ↦ ψ(B(x, x)/2)` is locally constant of modulus one
with the self-dual bicharacter `(x, y) ↦ ψ(B(x, y))`. -/
theorem isCharacterOfSecondDegree_halfPhase [NeZero (2 : F)] (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hnd : B.Nondegenerate) :
    IsCharacterOfSecondDegree fun x => ψ.complex (B x x / 2) :=
  IsCharacterOfSecondDegree.of_bicharacter
    (UnitConjugation.isSelfDualBicharacter_pairingCharacter ψ hs hnd)
    (fun _ => ψ.norm_complex _)
    ((isLocallyConstant_of_continuous_addChar _ ψ.continuous_complex).comp_continuous
      (((IsModuleTopology.continuous_bilinear_of_finite_left B).comp
        (continuous_id.prodMk continuous_id)).div_const 2))
    (halfPhase_add ψ hs.eq)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V] in
/-- The bicharacter of the half phase is `ψ ∘ B` (polarization of `B(x, x)/2`). -/
theorem secondDegreeBicharacter_halfPhase [NeZero (2 : F)] (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) :
    secondDegreeBicharacter (fun x => ψ.complex (B x x / 2)) =
      UnitConjugation.pairingCharacter ψ B :=
  secondDegreeBicharacter_eq (halfPhase_ne_zero ψ B) (halfPhase_add ψ hs.eq)

end Space

/-- The one-dimensional phase `t ↦ ψ(a t²/2)`, `a ≠ 0`, is a character of second degree. -/
theorem isCharacterOfSecondDegree_mul_sq_half [NeZero (2 : F)] (ψ : UnitaryAdditiveCharacter F)
    {a : F} (ha : a ≠ 0) :
    IsCharacterOfSecondDegree fun t : F => ψ.complex (a * t ^ 2 / 2) := by
  let B : LinearMap.BilinForm F F := a • LinearMap.mul F F
  have hB : ∀ s t, B s t = a * (s * t) := fun s t => rfl
  have hs : B.IsSymm := ⟨fun s t => by rw [hB, hB, mul_comm s t]⟩
  have hnd : B.Nondegenerate :=
    ⟨fun s hs => by simpa [hB, ha] using hs 1, fun t ht => by simpa [hB, ha] using ht 1⟩
  have h := isCharacterOfSecondDegree_halfPhase (V := F) ψ hs hnd
  have e : (fun t : F => ψ.complex (a * t ^ 2 / 2)) = fun t => ψ.complex (B t t / 2) := by
    funext t
    rw [hB]
    ring_nf
  rw [e]
  exact h

end Phase

/-! ### Stabilization over compact open subgroups -/

section Threshold

variable {X : Type v} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [CompactOpenExhaustion X]
  [MeasurableSpace X] [BorelSpace X] {f : X → ℂ}

/-- **A uniform threshold for the Gauss integrals** (GKT Proposition 3.10, Corollary 3.12): for
a character of second degree `f` there is a compact open subgroup `M` such that for every compact
open subgroup `L ⊇ M`, `∫_L f = γ(f)` for the self-dual measure, and for every Haar measure `dV`
the integral `I = ∫_L f dV` is nonzero with `γ(f) = I/|I|`. `M` is the annihilator of a
compact open subgroup on which `f = 1`. -/
theorem exists_threshold (hf : IsCharacterOfSecondDegree f) :
    ∃ M : AddSubgroup X, IsCompact (M : Set X) ∧ IsOpen (M : Set X) ∧
      ∀ L : AddSubgroup X, IsCompact (L : Set X) → IsOpen (L : Set X) → M ≤ L →
        (∫ x in (L : Set X), f x ∂(selfDualMeasure (secondDegreeBicharacter f))) =
            weilIndex f ∧
          ∀ dV : Measure X, dV.IsAddHaarMeasure →
            (∫ x in (L : Set X), f x ∂dV) ≠ 0 ∧
              weilIndex f = (∫ x in (L : Set X), f x ∂dV) /
                (‖∫ x in (L : Set X), f x ∂dV‖ : ℂ) := by
  obtain ⟨M₀, hM₀c, hM₀o, hM₀⟩ := hf.exists_addSubgroup_eq_one
  have he := hf.isSelfDualBicharacter
  refine ⟨he.annihilator (M₀ : Set X), hf.isCompact_annihilator hM₀c hM₀o,
    he.isOpen_annihilator hM₀c, fun L hLc hLo hML => ⟨?_, fun dV hdV => ?_⟩⟩
  · have : (selfDualMeasure (secondDegreeBicharacter f)).IsAddHaarMeasure :=
      isAddHaarMeasure_selfDualMeasure he
    rw [setIntegral_eq_weilIndex hf _ hM₀c hM₀o hM₀ hLc hLo (fun x hx => hML hx),
      bicharacterFourierConstant_selfDualMeasure he, Real.sqrt_one, Complex.ofReal_one, one_mul]
  · have := hdV
    rw [setIntegral_eq_weilIndex hf dV hM₀c hM₀o hM₀ hLc hLo (fun x hx => hML hx)]
    have hC := Real.sqrt_pos.2 (bicharacterFourierConstant_pos dV (secondDegreeBicharacter f))
    have hw := norm_weilIndex hf
    have hC' : (Real.sqrt (bicharacterFourierConstant dV (secondDegreeBicharacter f)) : ℂ) ≠ 0 := by
      exact_mod_cast hC.ne'
    refine ⟨mul_ne_zero hC' (weilIndex_ne_zero hf), ?_⟩
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
    field_simp

end Threshold

/-! ### Orthogonal bases and isometries -/

section Diagonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] in
/-- In the coordinates of an orthogonal basis, `B(x, x) = ∑ B(vᵢ, vᵢ) tᵢ²`. -/
theorem form_equivFun_symm {ι : Type w} [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm F V}
    (v : Module.Basis ι F V) (hv : ∀ i j, i ≠ j → B (v i) (v j) = 0) (t : ι → F) :
    B (v.equivFun.symm t) (v.equivFun.symm t) = ∑ i, B (v i) (v i) * t i ^ 2 := by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hv j i hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  ring

/-- **The Weil index along an orthogonal basis** (GKT p. 82, Proposition 3.13 (a), (d)):
`γ(ψ(B(x, x)/2)) = ∏ γ(t ↦ ψ(B(vᵢ, vᵢ) t²/2))`. -/
theorem weilIndex_halfPhase_basis [NeZero (2 : F)] (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hnd : B.Nondegenerate) {n : ℕ}
    (v : Module.Basis (Fin n) F V) (hv : ∀ i j, i ≠ j → B (v i) (v j) = 0) :
    weilIndex (fun x => ψ.complex (B x x / 2)) =
      ∏ i, weilIndex (fun t : F => ψ.complex (B (v i) (v i) * t ^ 2 / 2)) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  have := locallyCompactSpace_of_finiteDimensional F F
  have := secondCountableTopology_of_finiteDimensional F F
  have := compactOpenExhaustion_of_finiteDimensional F F
  have := t2Space_of_finiteDimensional F F
  have : CompactOpenExhaustion (Fin n → F) := CompactOpenExhaustion.pi
  have hf := isCharacterOfSecondDegree_halfPhase ψ hs hnd
  have hnd' : B.SeparatingLeft := hnd.1
  have hvi : ∀ i, B (v i) (v i) ≠ 0 := fun i =>
    LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft
      (LinearMap.isOrthoᵢ_def.mpr hv) hnd' i
  have hfac : ∀ i, IsCharacterOfSecondDegree
      (fun t : F => ψ.complex (B (v i) (v i) * t ^ 2 / 2)) := fun i =>
    isCharacterOfSecondDegree_mul_sq_half ψ (hvi i)
  let T : (Fin n → F) ≃ₜ+ V := HarmonicAnalysis.linearEquivToContinuousAddEquiv v.equivFun.symm
  rw [← weilIndex_comp_addEquiv hf T, ← weilIndex_pi hfac]
  congr 1
  funext t
  rw [HarmonicAnalysis.linearEquivToContinuousAddEquiv_apply, form_equivFun_symm v hv,
    Finset.sum_div,
    complex_sum]

/-- **Invariance under identification of the phases** (GKT Proposition 3.13 (a)): a linear
equivalence carrying one half phase to the other preserves the Weil index. -/
theorem weilIndex_halfPhase_linearEquiv [NeZero (2 : F)]
    {W : Type w} [AddCommGroup W] [Module F W] [FiniteDimensional F W] [TopologicalSpace W]
    [IsModuleTopology F W] (ψ ψ' : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F V)
    {B' : LinearMap.BilinForm F W} (hs' : B'.IsSymm) (hnd' : B'.Nondegenerate) (e : V ≃ₗ[F] W)
    (he : ∀ x, ψ'.complex (B' (e x) (e x) / 2) = ψ.complex (B x x / 2)) :
    weilIndex (fun y => ψ'.complex (B' y y / 2)) = weilIndex (fun x => ψ.complex (B x x / 2)) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  have := IsModuleTopology.isTopologicalAddGroup F W
  have := locallyCompactSpace_of_finiteDimensional F W
  have := secondCountableTopology_of_finiteDimensional F W
  have := compactOpenExhaustion_of_finiteDimensional F W
  have := t2Space_of_finiteDimensional F W
  have hg := isCharacterOfSecondDegree_halfPhase ψ' hs' hnd'
  rw [← weilIndex_comp_addEquiv hg (HarmonicAnalysis.linearEquivToContinuousAddEquiv e)]
  congr 1
  funext x
  rw [HarmonicAnalysis.linearEquivToContinuousAddEquiv_apply, he]

end Diagonal

/-! ### The eighth power -/

section EighthPower

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **`γ(t ↦ ψ(a t²/2))⁸ = 1`** through a topological field isomorphism `e : S ≃+* F` with a
universe-zero nonarchimedean local field `S`: the phase is `s ↦ ψ'(c s²)` on `S` with
`ψ' = ψ ∘ e`, `c = e⁻¹(a/2)`, whose index is `γ(ψ'_c)` and `γ(ψ'_c)⁸ = 1` (GKT Corollary 3.20). -/
theorem weilIndex_mul_sq_half_pow_eight_of_ringEquiv [NeZero (2 : F)] {S : Type} [Field S]
    [ValuativeRel S] [TopologicalSpace S] [IsNonarchimedeanLocalField S] (e : S ≃+* F)
    (he : Continuous e) (he' : Continuous e.symm) (ψ : UnitaryAdditiveCharacter F) {a : F}
    (ha : a ≠ 0) :
    weilIndex (fun t : F => ψ.complex (a * t ^ 2 / 2)) ^ 8 = 1 := by
  have h2S : (2 : S) ≠ 0 := fun h => by
    have h' := congrArg e h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'
  have : NeZero (2 : S) := ⟨h2S⟩
  have := secondCountableTopology_self (F := S)
  have := locallyCompactSpace_self (F := S)
  have := compactOpenExhaustion_self (F := S)
  have := t2Space_of_finiteDimensional S S
  have := locallyCompactSpace_of_finiteDimensional F F
  have := secondCountableTopology_of_finiteDimensional F F
  have := compactOpenExhaustion_of_finiteDimensional F F
  have := t2Space_of_finiteDimensional F F
  let ψ' : UnitaryAdditiveCharacter S := ψ.comapSurjective e.toAddMonoidHom he e.surjective
  have hc : e.symm (a / 2) ≠ 0 := by
    simpa [two_ne_zero] using ha
  let c : Sˣ := Units.mk0 (e.symm (a / 2)) hc
  let T : F ≃ₜ+ S :=
    { e.symm.toAddEquiv with
      continuous_toFun := he'
      continuous_invFun := he }
  have hg := isCharacterOfSecondDegree_mul_sq ψ' c
  have h := weilIndex_comp_addEquiv hg T
  have hfun : (fun t : F => ψ.complex (a * t ^ 2 / 2)) =
      fun t => ψ'.complex ((c : S) * (T t) ^ 2) := by
    funext t
    show ψ.complex (a * t ^ 2 / 2) = ψ.complex (e (e.symm (a / 2) * (e.symm t) ^ 2))
    rw [map_mul, map_pow, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    congr 1
    ring
  rw [hfun, h, ← weilIndexOne_scale]
  exact weilIndexOne_pow_eight _

/-- **`γ(ψ(B(x, x)/2))⁸ = 1`** (GKT Corollary 3.15) in every universe: diagonalize `B` and
compute each one-dimensional index on the universe-zero model `Shrink.{0} F`. -/
theorem weilIndex_halfPhase_pow_eight [CharZero F] {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F V} (hs : B.IsSymm)
    (hnd : B.Nondegenerate) :
    weilIndex (fun x => ψ.complex (B x x / 2)) ^ 8 = 1 := by
  have : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hs)
  have hv' : ∀ i j, i ≠ j → B (v i) (v j) = 0 := LinearMap.isOrthoᵢ_def.mp hv
  rw [weilIndex_halfPhase_basis ψ hs hnd v hv', ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  let : Small.{0} F := LocalFieldTheory.smallLocalField F
  let : ValuativeRel (Shrink.{0} F) := LocalFieldTheory.shrinkLocalFieldValuativeRel F
  have : IsNonarchimedeanLocalField (Shrink.{0} F) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField F
  exact weilIndex_mul_sq_half_pow_eight_of_ringEquiv (Shrink.ringEquiv F)
    (Shrink.homeomorph F).symm.continuous (Shrink.homeomorph F).continuous ψ
    (LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft hv hnd.1 i)

end EighthPower

end WeilProof

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open WeilProof

/-- **Weil constants of the invariant pairing.** The half phase `x ↦ ψ(B(x, x)/2)` is a
character of second degree with bicharacter `ψ ∘ B`, its Weil index `P.gamma` has modulus one and
eighth power one, it is the stable value of the Gauss integrals beyond a compact open subgroup
uniformly in the Haar measure, the product of the one-dimensional indices along an orthogonal
basis, and it depends only on the phase up to linear isomorphism. -/
theorem weil : WeilStatement.{u} := by
  intro F _ _ _ _ _ G _ _ ψ P
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have hf := isCharacterOfSecondDegree_halfPhase ψ P.pairing.symmetric P.pairing.nonsingular
  have hb := secondDegreeBicharacter_halfPhase ψ P.pairing.symmetric (B := P.pairing.form)
  obtain ⟨M, hMc, hMo, hM⟩ := exists_threshold hf
  rw [hb] at hM
  refine ⟨hf, hb, norm_weilIndex hf,
    weilIndex_halfPhase_pow_eight ψ P.pairing.symmetric P.pairing.nonsingular,
    ⟨M, hMc, hMo, fun L hLc hLo hML => hM L hLc hLo hML⟩,
    fun n v hv => weilIndex_halfPhase_basis ψ P.pairing.symmetric P.pairing.nonsingular v hv,
    fun H _ _ ψ' Q e he => ?_⟩
  exact weilIndex_halfPhase_linearEquiv ψ ψ' P.pairing.form Q.pairing.symmetric
    Q.pairing.nonsingular e he

end Langlands.Endoscopy.LieKernel
