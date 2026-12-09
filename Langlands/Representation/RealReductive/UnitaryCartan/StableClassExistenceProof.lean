import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport
import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistence
import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure
import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Langlands.Shimura.Unitary.SignatureUnitaryClassCode
import Langlands.Shimura.Unitary.SignatureProductTraceForm
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion

/-!
# Stable class measures at regular points of `∏_i U(p_i, n - p_i)`

This file proves `UnitaryRegularStableClassMeasuresStatement`: at every regular point `γ` of
`G = productUnitaryGroup ι n p`, for every Haar measure on `G` and every density scale `c > 0`,
there is a `StableClassMeasures` package.

* `exists_regular_stableClass_representatives`: the stable class of a regular point meets
  finitely many conjugacy classes of `G`. In each factor, a sign code on the eigenlines
  (`Langlands.Shimura.exists_signatureUnitary_classCode` with multiplier one) detects
  conjugacy by the unitary group of the factor.
* `isExpLieAlgebra_centralizerRange`: the matrix image of the centralizer of a point is a
  linear Lie group with exponential Lie algebra `centralizerLie`.
* `nonempty_orbitMeasures_of_isRegularPoint`: at a regular point the trace form is
  nondegenerate on `centralizerLie`, so the centralizer carries a two-sided Haar measure of
  trace density `c`, and a compatible quotient measure exists.
-/

namespace Langlands.RealReductive

export private centralizerLie_eq_skewCommutant from Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport

open MeasureTheory MeasureTheory.Measure Filter _root_.Topology Langlands.Shimura
  Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.TraceFormula

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ

/-! ## Finitely many conjugacy classes in a regular stable class -/

section Representatives

omit [Fintype ι] in
/-- A matrix whose characteristic polynomial has distinct roots is semisimple. -/
theorem isSemisimple_toLin'_of_nodup {g : M₀} (h : g.charpoly.roots.Nodup) :
    Module.End.IsSemisimple g.toLin' := by
  have hsep := (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic g).ne_zero
    (IsAlgClosed.splits g.charpoly)).mp h
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  rw [← Matrix.charpoly_toLin']
  exact LinearMap.aeval_self_charpoly _

/-- The factor `i` of a unit of `ι → M_n(ℂ)`. -/
def factorUnitHom (i : ι) : Aˣ →* M₀ˣ where
  toFun a := MulEquiv.piUnits a i
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype ι] in
/-- Every factor of a point of `G` is unitary for its signature form. -/
theorem factorUnit_mul_signatureAdjoint (δ : G) (i : ι) :
    (factorUnitHom i (δ : Aˣ)).val *
        signatureAdjoint n (p i) (factorUnitHom i (δ : Aˣ)).val =
      algebraMap ℝ M₀ ((1 : ℝˣ) : ℝ) := by
  rw [Units.val_one, map_one]
  exact ((signatureAdjoint n (p i)).mem_unitary_iff _).mp
    ((mem_productUnitaryGroup_iff p (δ : Aˣ)).mp δ.property i)

omit [Fintype ι] in
/-- Factorwise conjugacy by the unitary groups of the factors is conjugacy in `G`. -/
theorem isConj_of_factorwise {x y : G}
    (h : ∀ i, ∃ k : signatureUnitary n (p i),
      SemiconjBy k.val.val (factorUnitHom i (x : Aˣ)).val (factorUnitHom i (y : Aˣ)).val) :
    IsConj x y := by
  choose k hk using h
  let u : Aˣ := MulEquiv.piUnits.symm fun i => (k i).val
  have hu : u ∈ productUnitaryGroup ι n p :=
    (mem_productUnitaryGroup_iff p u).mpr fun i => by simp [u]
  refine isConj_iff.mpr ⟨⟨u, hu⟩, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply Subtype.ext
  apply Units.ext
  funext i
  exact (hk i).eq

/-- **Finiteness of the real classes in a regular stable class.** The stable class of a
regular point `γ` meets finitely many conjugacy classes of `G`: there are finitely many
pairwise non-conjugate points, stably conjugate to `γ`, meeting every conjugacy class of `G`
in the stable class. -/
theorem exists_regular_stableClass_representatives [DecidableEq ι] (γ : G)
    (hγ : IsRegularPoint ι n p γ) :
    ∃ (m : ℕ) (g : Fin m → G), (∀ j, IsStablyConjugate ι n p γ (g j)) ∧
      (Pairwise fun j k => ¬ IsConj (g j) (g k)) ∧
      ∀ δ, IsStablyConjugate ι n p γ δ → ∃ j, IsConj (g j) δ := by
  classical
  let S := {δ : G // IsStablyConjugate ι n p γ δ}
  have hcode (i : ι) : ∃ b : S → (Fin n → Bool), ∀ x y : S, b x = b y →
      ∃ k : signatureUnitary n (p i), SemiconjBy k.val.val
        (factorUnitHom i (x.val : Aˣ)).val (factorUnitHom i (y.val : Aˣ)).val := by
    obtain ⟨b, hb⟩ := exists_signatureUnitary_classCode (p i) (factorUnitHom i (γ : Aˣ)) 1
      (factorUnit_mul_signatureAdjoint γ i) (isSemisimple_toLin'_of_nodup (hγ i))
    let j : S → {z : M₀ˣ // z.val * signatureAdjoint n (p i) z.val =
        algebraMap ℝ M₀ ((1 : ℝˣ) : ℝ) ∧ IsConj (factorUnitHom i (γ : Aˣ)) z} :=
      fun x => ⟨factorUnitHom i (x.val : Aˣ), factorUnit_mul_signatureAdjoint x.val i,
        (factorUnitHom i).map_isConj (show IsConj (γ : Aˣ) (x.val : Aˣ) from x.property)⟩
    exact ⟨b ∘ j, fun x y h => hb (j x) (j y) h⟩
  choose b hb using hcode
  let q : Setoid S :=
    ⟨fun x y => IsConj x.val y.val, ⟨fun x => IsConj.refl x.val, IsConj.symm, IsConj.trans⟩⟩
  let c : S → (ι → Fin n → Bool) := fun x i => b i x
  let a : Set.range c → S := fun v => Classical.choose v.property
  have ha (v : Set.range c) : c (a v) = v.val := Classical.choose_spec v.property
  have hq : Function.Surjective (fun v : Set.range c => Quotient.mk q (a v)) := by
    intro x
    let v : Set.range c := ⟨c x.out, ⟨x.out, rfl⟩⟩
    refine ⟨v, (@Quotient.sound _ q _ _ ?_).trans (Quotient.out_eq x)⟩
    exact isConj_of_factorwise fun i => hb i (a v) x.out (congrFun (ha v) i)
  have : Finite (Quotient q) := Finite.of_surjective _ hq
  let : Fintype (Quotient q) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient q)
  let g := fun j => (e.symm j).out
  refine ⟨_, fun j => (g j).val, fun j => (g j).property, ?_, ?_⟩
  · intro j k hjk hc'
    apply hjk
    apply e.symm.injective
    exact Quotient.out_equiv_out.mp hc'
  · intro δ hδ
    let x : S := ⟨δ, hδ⟩
    have hmk : Quotient.mk q (e.symm (e (Quotient.mk q x))).out = Quotient.mk q x := by
      rw [e.symm_apply_apply, Quotient.out_eq]
    exact ⟨e (Quotient.mk q x), @Quotient.exact _ q _ _ hmk⟩

end Representatives

/-! ## Normalized Haar measures on the centralizers -/

section Measures

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

private local instance : NormedAlgebra ℚ (ProductMatrices ι n) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

omit [Fintype ι] in
/-- Membership in `centralizerLie`: skew-adjoint for the signature adjoint and commuting
with `D`. -/
theorem mem_centralizerLie_iff_mem_unitaryLie {D X : A} :
    X ∈ centralizerLie ι n p D ↔ X ∈ unitaryLie ι n p ∧ Commute X D := by
  simp only [centralizerLie, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.eq.symm⟩⟩

variable (ι n p) in
/-- The matrix units of the centralizer of a point. -/
def centralizerUnitHom (δ : G) : pointCentralizer ι n p δ →* Aˣ :=
  (productUnitaryGroup ι n p).subtype.comp (pointCentralizer ι n p δ).subtype

variable (ι n p) in
/-- The centralizer of a point is a closed embedded subgroup of `(ι → M_n(ℂ))ˣ`. -/
theorem isClosedEmbedding_centralizerUnitHom (δ : G) :
    _root_.Topology.IsClosedEmbedding (centralizerUnitHom ι n p δ) :=
  (isExpLieAlgebra_unitaryLie ι n p).isClosed.isClosedEmbedding_subtypeVal.comp
    (isClosed_pointCentralizer ι n p δ).isClosedEmbedding_subtypeVal

variable (ι n p) in
/-- **The exponential Lie algebra of a centralizer.** The matrix image of the centralizer of
`δ` has exponential Lie algebra `centralizerLie ι n p δ = {X | σ_p(X) = -X, Xδ = δX}`. -/
theorem isExpLieAlgebra_centralizerRange (δ : G) :
    IsExpLieAlgebra (centralizerUnitHom ι n p δ).range
      (centralizerLie ι n p (unitaryMatrices ι n p δ)) := by
  set h := isExpLieAlgebra_unitaryLie ι n p
  let D : Aˣ := (δ : Aˣ)
  refine ⟨fun X hX => ?_, ?_⟩
  · obtain ⟨hXl, hXc⟩ := mem_centralizerLie_iff_mem_unitaryLie.mp hX
    have hG : expUnit A X ∈ productUnitaryGroup ι n p := h.expUnit_mem X hXl
    have hC : (⟨expUnit A X, hG⟩ : G) ∈ pointCentralizer ι n p δ :=
      mem_pointCentralizer_iff_commute.mpr hXc.exp_left
    exact ⟨⟨⟨expUnit A X, hG⟩, hC⟩, rfl⟩
  · refine ⟨h.nhd ∩ (fun X => ((D⁻¹ : Aˣ) : A) * X * D) ⁻¹' (expPartialHomeomorph A).source,
      ?_, ?_, fun X hX => h.nhd_subset hX.1, ?_⟩
    · exact h.isOpen_nhd.inter ((expPartialHomeomorph A).open_source.preimage (by fun_prop))
    · refine ⟨h.zero_mem_nhd, ?_⟩
      simp only [Set.mem_preimage, mul_zero, zero_mul]
      exact zero_mem_expPartialHomeomorph_source A
    · rintro X ⟨hXn, hXs⟩ ⟨y, hy⟩
      have hyX : unitaryMatrices ι n p y.1 = NormedSpace.exp X := congrArg Units.val hy
      have hG : expUnit A X ∈ productUnitaryGroup ι n p := hy ▸ y.1.2
      have hXl : X ∈ unitaryLie ι n p := h.mem_of_mem_nhd hXn hG
      have hc : unitaryMatrices ι n p y.1 * (D : A) = (D : A) * unitaryMatrices ι n p y.1 :=
        (mem_pointCentralizer_iff_commute.mp y.2).eq
      have hconj : NormedSpace.exp (((D⁻¹ : Aˣ) : A) * X * D) = NormedSpace.exp X := by
        rw [NormedSpace.exp_units_conj', ← hyX, mul_assoc, hc, ← mul_assoc, Units.inv_mul,
          one_mul]
      have hinj : ((D⁻¹ : Aˣ) : A) * X * D = X :=
        (expPartialHomeomorph A).injOn hXs (h.nhd_subset hXn) hconj
      refine mem_centralizerLie_iff_mem_unitaryLie.mpr ⟨hXl, ?_⟩
      show X * (D : A) = D * X
      conv_rhs => rw [← hinj]
      rw [mul_assoc, Units.mul_inv_cancel_left]

/-- **Haar measures of prescribed trace density.** Let `J ⊆ (ι → M_n(ℂ))ˣ` have exponential
Lie algebra `V`, on which the trace form `∑_i Re tr(X_i Y_i)` is nondegenerate, and let `H` be
a topological group isomorphic to `J`. For every `c > 0`, `H` carries a two-sided Haar measure
with trace density `c` on `V`. -/
theorem exists_hasTraceDensity_of_isExpLieAlgebra {J : Subgroup Aˣ} {V : Submodule ℝ A}
    (hJ : IsExpLieAlgebra J V) {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (φ : H ≃ₜ* J)
    (hB : ((productMatrixTraceForm (I := ι) (n := n)).restrict V).Nondegenerate)
    {c : ℝ} (hc : 0 < c) :
    ∃ μ : Measure H, IsHaarMeasure μ ∧ IsMulRightInvariant μ ∧
      HasTraceDensity ι n μ (fun x => (((φ x : J) : Aˣ) : A)) V c := by
  let : MeasurableSpace J := borel J
  have : BorelSpace J := ⟨rfl⟩
  set B := (productMatrixTraceForm (I := ι) (n := n)).restrict V with hBdef
  have hpres : ∀ (g : J) (X Y : V), B (hJ.adjoint g X) (hJ.adjoint g Y) = B X Y := by
    intro g X Y
    simp only [hBdef, LinearMap.BilinForm.restrict_apply,
      IsExpLieAlgebra.adjoint_val]
    exact productMatrixTraceForm_units_conj (g : Aˣ) X Y
  obtain ⟨η, hη, hr, hd⟩ := hJ.exists_normalizedInvariantHaar B hB hpres
  have : IsHaarMeasure η := hη
  have : IsMulRightInvariant η := hr
  let a : NNReal := c.toNNReal
  have ha : (a : ℝ) = c := Real.coe_toNNReal _ hc.le
  have ha0 : a ≠ 0 := by
    intro h0
    have := congrArg (fun x : NNReal => (x : ℝ)) h0
    simp only [ha, NNReal.coe_zero] at this
    exact hc.ne' this
  let η' : Measure J := a • η
  have : IsHaarMeasure η' := IsHaarMeasure.nnreal_smul (μ := η) ha0
  have : IsMulRightInvariant η' := inferInstance
  have hd' := hd.nnreal_smul a
  refine ⟨η'.map φ.symm, φ.symm.isHaarMeasure_map η', isMulRightInvariant_map φ.symm η', ?_⟩
  intro b
  have hgram : LinearMap.BilinForm.toMatrix b B = Matrix.of fun i j =>
      ∑ τ : ι, (Matrix.trace ((b i : A) τ * (b j : A) τ)).re := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
    exact productMatrixTraceForm_apply _ _
  have hl := hd'.tendsto_basis hJ b
  rw [hgram, ha, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpre : φ.symm ⁻¹' ((fun x => (((φ x : J) : Aˣ) : A)) ⁻¹'
      ((fun X : V => NormedSpace.exp (X : A)) '' {X | ∀ i, |b.repr X i| < ε})) =
        hJ.exponentialBox b ε := by
    ext g
    change (((φ (φ.symm g) : J) : Aˣ) : A) ∈ (fun X : V => NormedSpace.exp (X : A)) ''
      {X | ∀ i, |b.repr X i| < ε} ↔ _
    rw [φ.apply_symm_apply]
    constructor
    · rintro ⟨X, hX, hXg⟩
      refine ⟨b.equivFun X, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε]
        simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, Module.Basis.equivFun_apply,
          Set.mem_ofPred_eq] using hX
      · change hJ.expG (b.equivFun.symm (b.equivFun X)) = g
        rw [LinearEquiv.symm_apply_apply]
        exact Subtype.ext (Units.ext hXg)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨b.equivFun.symm x, ?_, rfl⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hε] at hx
      have heq : ∀ i, b.repr (b.equivFun.symm x) i = x i := fun i =>
        congrFun (b.equivFun.apply_symm_apply x) i
      simpa only [Set.mem_ofPred_eq, heq, Real.dist_eq, Pi.zero_apply, sub_zero] using hx
  have hm : (η'.map φ.symm) ((fun x => (((φ x : J) : Aˣ) : A)) ⁻¹'
      ((fun X : V => NormedSpace.exp (X : A)) '' {X | ∀ i, |b.repr X i| < ε})) =
        η' (hJ.exponentialBox b ε) := by
    rw [← hpre]
    exact φ.symm.toHomeomorph.toMeasurableEquiv.map_apply _
  simp only [measureReal_def, hm]
  rfl

/-- **Orbit measures at a regular point.** For every Haar measure `μG` on `G`, every `c > 0`
and every regular point `δ`, the centralizer of `δ` carries a two-sided Haar measure with
trace density `c` on `centralizerLie`, together with a compatible measure on the space of left
cosets. -/
theorem nonempty_orbitMeasures_of_isRegularPoint (μG : Measure G) [IsHaarMeasure μG] {c : ℝ}
    (hc : 0 < c) {δ : G} (hδ : IsRegularPoint ι n p δ) :
    Nonempty (OrbitMeasures ι n p μG δ c) := by
  let f := centralizerUnitHom ι n p δ
  let φ : pointCentralizer ι n p δ ≃ₜ* f.range :=
    rangeHomeomorph (isClosedEmbedding_centralizerUnitHom ι n p δ)
  have hB : ((productMatrixTraceForm (I := ι) (n := n)).restrict
      (centralizerLie ι n p (unitaryMatrices ι n p δ))).Nondegenerate := by
    rw [centralizerLie_eq_skewCommutant]
    refine productMatrixTraceForm_nondegenerate_skewCommutant p (δ : Aˣ) 1
      (fun i => isSemisimple_toLin'_of_nodup (hδ i)) ?_
    rw [Units.val_one, map_one]
    exact ((productUnitaryInvolution ι n p).mem_unitary_iff _).mp δ.property
  obtain ⟨η, hη, hr, hd⟩ :=
    exists_hasTraceDensity_of_isExpLieAlgebra (isExpLieAlgebra_centralizerRange ι n p δ) φ hB hc
  have : IsHaarMeasure η := hη
  have : IsMulRightInvariant η := hr
  have : IsMulRightInvariant μG := isMulRightInvariant_of_isHaarMeasure ι n p μG
  have : μG.Regular := inferInstance
  have : SecondCountableTopology (pointCentralizer ι n p δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : TopologicalSpace.PseudoMetrizableSpace G := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (pointCentralizer ι n p δ) :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (pointCentralizer ι n p δ : Set G)
  have : SigmaCompactSpace (pointCentralizer ι n p δ) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : IsLocallyFiniteMeasure η := inferInstance
  have : η.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure η
  obtain ⟨ν, hν⟩ :=
    compatibleMeasureExists (pointCentralizer ι n p δ) (isClosed_pointCentralizer ι n p δ) μG η
  exact ⟨{
    centralizer := η
    haar := hη
    rightInvariant := hr
    density := hd
    quotient := ν
    compatible := hν }⟩

end Measures

end

/-! ## The stable class measures

The theorem has exactly the binders of `UnitaryRegularStableClassMeasuresStatement`:
`(ι : Type u_1) [Fintype ι] (n : ℕ) (p : ι → ℕ)`. The statement does not take a
`DecidableEq ι` instance, so the proof supplies one classically. The theorem is stated outside
the section above, whose variable `ι` would otherwise occupy the universe name `u_1`. -/

/-- **Stable class measures exist at regular points** of `∏_i U(p_i, n - p_i)`. -/
theorem unitaryRegularStableClassMeasures (ι : Type*) [Fintype ι] (n : ℕ) (p : ι → ℕ) :
    UnitaryRegularStableClassMeasuresStatement ι n p := by
  classical
  intro μG _ c hc γ hγ
  obtain ⟨m, g, hs, hd, he⟩ := exists_regular_stableClass_representatives γ hγ
  have hreg (j : Fin m) : IsRegularPoint ι n p (g j) := fun i => by
    rw [← (hs j).charpoly_eq p i]
    exact hγ i
  exact ⟨{
    size := m
    representatives := g
    stablyConjugate := hs
    distinct := hd
    exhaustive := he
    orbit := fun j => Classical.choice (nonempty_orbitMeasures_of_isRegularPoint μG hc (hreg j)) }⟩

end Langlands.RealReductive
