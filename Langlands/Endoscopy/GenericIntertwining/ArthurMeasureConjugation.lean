import Langlands.Endoscopy.GenericIntertwining.ArthurMeasure
import Langlands.Group.OpenHomLeftQuotient
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Cohomology.Continuous.InnerConjugation

/-! # Arthur's measures under conjugation

Let `G` be a group of invertible `D × D` matrices over `L`, `X` a finite family of matrices and
`g ∈ G` an element whose matrix `W` permutes the family up to scalars:
`W X_q W⁻¹ = ε_q X_{σ q}` with `σ` a permutation and `ε_q ∈ F` nonzero. If multiplication by
each `ε_q` preserves the measure `μF` on `F`, the factors satisfy `c (σ q) = c q`, and
conjugation by `g` carries `Q, Q'` to `R, R'` (`Lift.Transports`), then conjugation by `g`
carries Arthur's measure `arthurMeasure μF X c Q Q'` to `arthurMeasure μF X c R R'`: the
integrals of `Φ` and `Φ'` agree whenever `Φ (y) = Φ' (g y g⁻¹)`
(`arthurMeasure_lintegral_conj`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport

universe u v w

namespace ArthurMeasure

/-- An image measure under `g ∘ e`, for a measurable equivalence `e`, is the image under `g` of
the image under `e`, without any measurability assumption on `g`. -/
theorem map_comp_measurableEquiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (e : α ≃ᵐ β) (g : β → γ) (μ : Measure α) :
    μ.map (g ∘ e) = (μ.map e).map g := by
  by_cases hg : AEMeasurable g (μ.map e)
  · exact (hg.map_map_of_aemeasurable e.measurable.aemeasurable).symm
  · have hge : ¬ AEMeasurable (g ∘ e) μ := by
      rwa [← e.measurableEmbedding.aemeasurable_map_iff]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    have hμe : μ.map e ≠ 0 := by
      rwa [Ne, Measure.map_eq_zero_iff e.measurable.aemeasurable]
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hg hμe,
      Measure.map_of_not_aemeasurable_of_ne_zero hge hμ]

/-- For a measurable embedding `ι` and measurable maps `A` and `g`, the map sending `t` to
`g a` when `A t = ι a`, and to `d` when `A t` is not in the range of `ι`, is measurable. -/
theorem measurable_dite_choose {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {ι : α → β} (hι : MeasurableEmbedding ι)
    {A : γ → β} (hA : Measurable A) {g : α → δ} (hg : Measurable g) (d : δ)
    [∀ t, Decidable (∃ a, ι a = A t)] :
    Measurable fun t => if h : ∃ a, ι a = A t then g (Classical.choose h) else d := by
  classical
  obtain ⟨g', hg', hext⟩ := hι.exists_measurable_extend hg fun _ => ⟨d⟩
  have heq : (fun t => if h : ∃ a, ι a = A t then g (Classical.choose h) else d) =
      (A ⁻¹' Set.range ι).piecewise (g' ∘ A) fun _ => d := by
    funext t
    split_ifs with h
    · rw [Set.piecewise_eq_of_mem (A ⁻¹' Set.range ι) (g' ∘ A) (fun _ => d) h]
      exact (congrFun hext _).symm.trans (congrArg g' (Classical.choose_spec h))
    · rw [Set.piecewise_eq_of_notMem (A ⁻¹' Set.range ι) (g' ∘ A) (fun _ => d) h]
  rw [heq]
  exact Measurable.piecewise (hι.measurableSet_range.preimage hA) (hg'.comp hA)
    measurable_const

variable {L : Type v} [Field L] {D : ℕ}

/-- The exponential polynomial commutes with conjugation by an invertible matrix. -/
theorem expMat_conj (W : GeneralLinear D L) (A : Matrix (Fin D) (Fin D) L) :
    expMat ((W : Matrix (Fin D) (Fin D) L) * A * ((W⁻¹ : GeneralLinear D L) : Matrix _ _ L)) =
      (W : Matrix (Fin D) (Fin D) L) * expMat A * ((W⁻¹ : GeneralLinear D L) : Matrix _ _ L) := by
  unfold expMat
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Units.conj_pow, Matrix.mul_smul, Matrix.smul_mul]

variable {G : Subgroup (GeneralLinear D L)}

/-- If conjugation by `g` carries `N` onto `N₁`, a matrix `A` is the matrix of an element of `N`
exactly when `W A W⁻¹` is the matrix of an element of `N₁`, `W` the matrix of `g`. -/
theorem matrixIn_conj {N N₁ : Subgroup G} (g : G) (h : ∀ y : G, y ∈ N ↔ g * y * g⁻¹ ∈ N₁)
    (A : Matrix (Fin D) (Fin D) L) :
    MatrixIn N A ↔ MatrixIn N₁ (((g : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * A *
      (((g : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨g * y * g⁻¹, (h y).mp hy, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_mul]
  · rintro ⟨z, hz, hzA⟩
    refine ⟨g⁻¹ * z * g, (h _).mpr (by simpa only [mul_assoc, mul_inv_cancel_left,
      mul_inv_cancel, mul_one] using hz), ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_mul, hzA]
    simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]

variable {F : Type w} [Field F] [Algebra F L]

/-- If `W X_q W⁻¹ = ε_q X_{σ q}` with `ε_q ≠ 0` and conjugation by `g` carries `N, N'` onto
`N₁, N₁'`, then `q` is a root of `N'` that is not a root of `N` exactly when `σ q` is a root of
`N₁'` that is not a root of `N₁`. -/
theorem mem_movingRoots_conj {ι : Type u} [Fintype ι] (X : ι → Matrix (Fin D) (Fin D) L)
    (g : G) (σ : ι ≃ ι) (ε : ι → F) (hε0 : ∀ q, ε q ≠ 0)
    (hX : ∀ q, ((g : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * X q *
      (((g : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) =
        ε q • X (σ q))
    {N N' N₁ N₁' : Subgroup G} (hN : ∀ y : G, y ∈ N ↔ g * y * g⁻¹ ∈ N₁)
    (hN' : ∀ y : G, y ∈ N' ↔ g * y * g⁻¹ ∈ N₁') (q : ι) :
    q ∈ movingRoots F X N N' ↔ σ q ∈ movingRoots F X N₁ N₁' := by
  have key : ∀ {N N₁ : Subgroup G}, (∀ y : G, y ∈ N ↔ g * y * g⁻¹ ∈ N₁) →
      ((∀ t : F, MatrixIn N (expMat (t • X q))) ↔
        ∀ t : F, MatrixIn N₁ (expMat (t • X (σ q)))) := by
    intro N N₁ hN
    have hconj : ∀ t : F, MatrixIn N (expMat (t • X q)) ↔
        MatrixIn N₁ (expMat ((t * ε q) • X (σ q))) := by
      intro t
      rw [matrixIn_conj g hN, ← expMat_conj, Matrix.mul_smul, Matrix.smul_mul, hX, smul_smul]
    simp only [hconj]
    exact ⟨fun H s => by simpa only [div_mul_cancel₀ _ (hε0 q)] using H (s / ε q),
      fun H t => H _⟩
  simp only [movingRoots, Finset.mem_filter, Finset.mem_univ, true_and, key hN, key hN']

/-- If conjugation by `g` carries `N'` onto `N₁'` and `T` sends the class of `y ∈ N'` to the
class of `g y g⁻¹`, then `T` sends the coset of a matrix `A` to the coset of `W A W⁻¹`. -/
theorem cosetOf_conj {N N' N₁ N₁' : Subgroup G} (g : G)
    (hN' : ∀ y : G, y ∈ N' ↔ g * y * g⁻¹ ∈ N₁')
    (T : WeylQuotient N N' 1 → WeylQuotient N₁ N₁' 1)
    (hT : ∀ (y : N') (y₁ : N₁'), (y₁ : G) = g * y * g⁻¹ →
      T (Quotient.mk _ y) = Quotient.mk _ y₁)
    (A : Matrix (Fin D) (Fin D) L) :
    T (cosetOf (N := N) (N' := N') A) =
      cosetOf (N := N₁) (N' := N₁') (((g : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * A *
        (((g : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L)) := by
  have hiff : (∃ y : N', ((((y : G) : GeneralLinear D L)) : Matrix (Fin D) (Fin D) L) = A) ↔
      ∃ y₁ : N₁', ((((y₁ : G) : GeneralLinear D L)) : Matrix (Fin D) (Fin D) L) =
        ((g : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * A *
          (((g : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨⟨g * y * g⁻¹, (hN' y).mp y.2⟩, ?_⟩
      rw [← hy, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
        Units.val_mul]
    · rintro ⟨y₁, hy₁⟩
      refine ⟨⟨g⁻¹ * y₁ * g, (hN' _).mpr (by simpa only [mul_assoc, mul_inv_cancel_left,
        mul_inv_cancel, mul_one] using y₁.2)⟩, ?_⟩
      change ((((g⁻¹ * (y₁ : G) * g : G)) : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) = A
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_mul,
        hy₁]
      simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]
  unfold cosetOf
  split_ifs with hA hA' hA'
  · apply hT
    apply Subtype.ext
    apply Units.ext
    rw [Classical.choose_spec hA', Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul, Units.val_mul, Classical.choose_spec hA]
  · exact absurd (hiff.mp hA) hA'
  · exact absurd (hiff.mpr hA') hA
  · exact hT 1 1 (by simp)

end ArthurMeasure

open ArthurMeasure

/-- **Arthur's measures under conjugation.** Let `x : Lift P P'` carry `Q, Q'` onto `R, R'`, and
let the matrix `W` of `x̃ = x.rep` permute the root vectors up to scalars,
`W X_q W⁻¹ = ε_q X_{σ q}`, where multiplication by each `ε_q ≠ 0` preserves `μF` and
`c (σ q) = c q`. Then for functions `Φ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on
`(N_R ∩ N_{R'}) \ N_{R'}` with `Φ (y) = Φ' (x̃ y x̃⁻¹)`, the integrals of `Φ` for
`arthurMeasure μF X c Q Q'` and of `Φ'` for `arthurMeasure μF X c R R'` agree. -/
theorem arthurMeasure_lintegral_conj {L : Type v} [Field L] {D : ℕ} {F : Type w} [Field F]
    [Algebra F L] [MeasurableSpace F] [MeasurableMul F] (μF : Measure F) [SigmaFinite μF]
    {ι : Type u} [Fintype ι] (X : ι → Matrix (Fin D) (Fin D) L) (c : ι → ℝ≥0∞)
    {G : Subgroup (GeneralLinear D L)} [TopologicalSpace G] [IsTopologicalGroup G]
    {P P' : Parabolic G} (x : Lift P P') (σ : ι ≃ ι) (ε : ι → F) (hε0 : ∀ q, ε q ≠ 0)
    (hε : ∀ q, MeasurePreserving (fun t => ε q * t) μF μF) (hc : ∀ q, c (σ q) = c q)
    (hX : ∀ q, ((x.rep : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * X q *
      (((x.rep : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) =
        ε q • X (σ q))
    {Q Q' : LeviParabolic P.M} {R R' : LeviParabolic P'.M}
    (h : x.Transports Q R) (h' : x.Transports Q' R')
    (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient R.N R'.N 1 → ℝ≥0∞)
    (hf : @AEMeasurable _ _ (borel _) _ (fun t : movingRoots F X Q.N Q'.N → F =>
      cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) (Measure.pi fun _ => μF))
    (hΦ : ∀ (y : Q'.N) (y' : R'.N), (y' : G) = x.rep * y * x.rep⁻¹ →
      Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) :
    ∫⁻ z, Φ z ∂(arthurMeasure μF X c Q Q') = ∫⁻ z, Φ' z ∂(arthurMeasure μF X c R R') := by
  classical
  let : MeasurableSpace (WeylQuotient Q.N Q'.N 1) := borel _
  have : BorelSpace (WeylQuotient Q.N Q'.N 1) := ⟨rfl⟩
  let : MeasurableSpace (WeylQuotient R.N R'.N 1) := borel _
  have : BorelSpace (WeylQuotient R.N R'.N 1) := ⟨rfl⟩
  let e : Q'.N ≃ₜ* R'.N := subgroupEquiv (Continuous.innerConjugationEquiv x.rep) h'.radical
  have he : ∀ y : Q'.N, ((e y : R'.N) : G) = x.rep * (y : G) * x.rep⁻¹ := fun _ => rfl
  have hΓ : (movedRadical Q.N 1).subgroupOf Q'.N =
      ((movedRadical R.N 1).subgroupOf R'.N).comap e.toMonoidHom := by
    ext y
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change (MulAut.conj (1 : G)⁻¹).toMonoidHom (y : G) ∈ Q.N ↔
      (MulAut.conj (1 : G)⁻¹).toMonoidHom ((e y : R'.N) : G) ∈ R.N
    simp only [inv_one, map_one, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulAut.one_apply]
    rw [he, h.radical]
  let T : WeylQuotient Q.N Q'.N 1 ≃ₜ WeylQuotient R.N R'.N 1 :=
    QuotientIntegration.leftQuotientHomeomorphOfOpenHom e.toMonoidHom _ _ hΓ
      e.continuous e.isOpenMap (fun y => ⟨e.symm y, by
        change y * (e (e.symm y))⁻¹ ∈ _
        rw [ContinuousMulEquiv.apply_symm_apply, mul_inv_cancel]
        exact Subgroup.one_mem _⟩)
  have hT : ∀ (y : Q'.N) (y₁ : R'.N), (y₁ : G) = x.rep * y * x.rep⁻¹ →
      T (Quotient.mk _ y) = Quotient.mk _ y₁ := by
    intro y y₁ hy
    have hey : e y = y₁ := Subtype.ext ((he y).trans hy.symm)
    rw [← hey]
    rfl
  have hmem : ∀ q, q ∈ movingRoots F X Q.N Q'.N ↔ σ q ∈ movingRoots F X R.N R'.N :=
    mem_movingRoots_conj X x.rep σ ε hε0 hX h.radical h'.radical
  let eM : movingRoots F X Q.N Q'.N ≃ movingRoots F X R.N R'.N := σ.subtypeEquiv hmem
  let π : (movingRoots F X Q.N Q'.N → F) ≃ᵐ (movingRoots F X R.N R'.N → F) :=
    (MeasurableEquiv.piCongrRight fun q : movingRoots F X Q.N Q'.N => MeasurableEquiv.mulLeft₀ (ε q) (hε0 q)).trans
      (MeasurableEquiv.piCongrLeft (fun _ => F) eM)
  have hπt : ∀ (t : movingRoots F X Q.N Q'.N → F) (q : movingRoots F X Q.N Q'.N),
      π t (eM q) = ε q * t q := by
    intro t q
    simp only [π, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrRight]
    rfl
  have hπ : MeasurePreserving π (Measure.pi fun _ => μF) (Measure.pi fun _ => μF) :=
    (measurePreserving_piCongrLeft (fun _ => μF) eM).comp
      (measurePreserving_pi (fun _ => μF) (fun _ => μF) fun q => hε q)
  have hfun : (T ∘ fun t : movingRoots F X Q.N Q'.N → F =>
        cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) =
      (fun t : movingRoots F X R.N R'.N → F =>
        cosetOf (N := R.N) (N' := R'.N) (expMat (∑ r, t r • X r))) ∘ π := by
    funext t
    simp only [Function.comp_apply]
    rw [cosetOf_conj x.rep h'.radical T hT, ← expMat_conj]
    congr 2
    rw [Finset.mul_sum, Finset.sum_mul, ← eM.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_smul, hπt, mul_comm]
    rfl
  have hscal : ∏ q ∈ movingRoots F X Q.N Q'.N, c q =
      ∏ r ∈ movingRoots F X R.N R'.N, c r := by
    rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (movingRoots F X R.N R'.N),
      ← eM.prod_comp]
    exact Finset.prod_congr rfl fun q _ => (hc q).symm
  have hmap : (arthurMeasure μF X c Q Q').map T.toMeasurableEquiv =
      arthurMeasure μF X c R R' := by
    unfold arthurMeasure
    rw [Measure.map_smul, hscal]
    congr 1
    have hT' : AEMeasurable T.toMeasurableEquiv ((Measure.pi fun _ => μF).map
        fun t : movingRoots F X Q.N Q'.N → F =>
          cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) :=
      T.toMeasurableEquiv.measurable.aemeasurable
    rw [hT'.map_map_of_aemeasurable hf]
    change Measure.map (T ∘ _) _ = _
    rw [hfun, map_comp_measurableEquiv π, hπ.map_eq]
    exact T.toMeasurableEquiv.measurable.aemeasurable
  rw [← hmap, lintegral_map_equiv]
  congr 1
  funext z
  induction z using Quotient.inductionOn with
  | h y => exact hΦ y (e y) rfl

end Langlands.Endoscopy.GenericIntertwining
