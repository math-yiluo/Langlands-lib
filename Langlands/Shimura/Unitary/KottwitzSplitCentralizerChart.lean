import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates
import Langlands.Shimura.Unitary.CentralExchangeCayley
import Langlands.HarmonicAnalysis.UnitConjugation.ChartDerivativeCalculus
import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor

/-! # Centralizers of a split chart as unit groups of centralizer algebras -/

noncomputable section

open NumberField IsDedekindDomain Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open TraceFormula

@[simp] theorem subalgebraCentralizerUnitsEquiv_val {R C : Type*} [CommRing R] [Ring C] [Algebra R C]
    (u : Cˣ) (g : Subgroup.centralizer {u}) :
    (((Langlands.CentralSimple.elementCentralizerUnits (F := R) u).symm g : (Subalgebra.centralizer R {(u : C)})ˣ) : C) = g.1 :=
  rfl

/-- A group isomorphism carries the centralizer of an element onto the centralizer of its
image. -/
def centralizerSingletonMulEquiv {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (x : G) :
    Subgroup.centralizer {x} ≃* Subgroup.centralizer {Φ x} where
  toFun g := ⟨Φ g.1, by
    rw [Subgroup.mem_centralizer_singleton_iff]
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 g.2]⟩
  invFun g := ⟨Φ.symm g.1, by
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply Φ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact Subgroup.mem_centralizer_singleton_iff.1 g.2⟩
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' g g' := by ext; simp


variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n) (h : IsSplitAbovePrime E K p)

omit [IsScalarTower E K A] in
/-- The chart projection maps scalars of `ℚ_p` to scalars. -/
theorem chartSplitting_projection_algebraMap (s : BaseField p) :
    (chartSplitting c h).projection (algebraMap (BaseField p) (BaseField p ⊗[ℚ] A) s) =
      algebraMap (BaseField p) (UpperMatrices E K n p) s := by
  funext w
  change chartEquiv c.charts (algebraMap _ _ s) w.1 = _
  rw [← chartAlgEquiv_apply, AlgEquiv.commutes]
  rfl

/-- The point group of a split chart as the units of `Π_{w upper} M_n(K_w) × ℚ_p`. -/
def chartUnitsEquiv :
    LocalPoints σ (rationalPrimePlace p) ≃* (UpperMatrices E K n p × BaseField p)ˣ :=
  (basePointsEquiv c h).trans MulEquiv.prodUnits.symm

omit [IsScalarTower E K A] in
theorem chartUnitsEquiv_val (g : LocalPoints σ (rationalPrimePlace p)) :
    ((chartUnitsEquiv c h g : (UpperMatrices E K n p × BaseField p)ˣ) :
        UpperMatrices E K n p × BaseField p) =
      ((chartSplitting c h).projection (g.1.1 : BaseField p ⊗[ℚ] A), (g.1.2 : BaseField p)) :=
  rfl

/-- The centralizer algebra of a point `x` in `Π_{w upper} M_n(K_w) × ℚ_p`. -/
abbrev chartCentralizerAlgebra (x : LocalPoints σ (rationalPrimePlace p)) :
    Subalgebra (BaseField p) (UpperMatrices E K n p × BaseField p) :=
  Subalgebra.centralizer (BaseField p)
    {((chartUnitsEquiv c h x : (UpperMatrices E K n p × BaseField p)ˣ) :
      UpperMatrices E K n p × BaseField p)}

/-- The centralizer of a point of a split chart as the unit group of its centralizer
algebra. -/
def chartCentralizerEquiv (x : LocalPoints σ (rationalPrimePlace p)) :
    twistedCentralizer (MonoidHom.id _) x ≃* (chartCentralizerAlgebra c h x)ˣ :=
  (MulEquiv.subgroupCongr (twistedCentralizer_id x)).trans
    ((centralizerSingletonMulEquiv (chartUnitsEquiv c h) x).trans
      (Langlands.CentralSimple.elementCentralizerUnits (F := BaseField p) _).symm)

omit [IsScalarTower E K A] in
theorem chartCentralizerEquiv_val (x : LocalPoints σ (rationalPrimePlace p))
    (g : twistedCentralizer (MonoidHom.id _) x) :
    ((chartCentralizerEquiv c h x g : (chartCentralizerAlgebra c h x)ˣ) :
        UpperMatrices E K n p × BaseField p) =
      ((chartSplitting c h).projection (g.1.1.1 : BaseField p ⊗[ℚ] A),
        (g.1.1.2 : BaseField p)) :=
  rfl

omit [IsScalarTower E K A] in
/-- The chart projection is `ℚ_p`-linear. -/
theorem chartSplitting_projection_smul (s : BaseField p) (z : BaseField p ⊗[ℚ] A) :
    (chartSplitting c h).projection (s • z) = s • (chartSplitting c h).projection z :=
  (chartSplitting c h).projection_smul (chartSplitting_projection_algebraMap c h) s z

/-- The tangent map of the chart: a tangent vector `(Z, t)` goes to `(π Z, t)`. -/
def chartTangentMap :
    (BaseField p ⊗[ℚ] A) × BaseField p →ₗ[BaseField p] UpperMatrices E K n p × BaseField p where
  toFun z := ((chartSplitting c h).projection z.1, z.2)
  map_add' z z' := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' s z := by
    simp only [Prod.smul_fst, Prod.smul_snd, chartSplitting_projection_smul, RingHom.id_apply,
      Prod.smul_mk]

omit [IsScalarTower E K A] in
theorem chartTangentMap_apply (z : (BaseField p ⊗[ℚ] A) × BaseField p) :
    chartTangentMap c h z = ((chartSplitting c h).projection z.1, z.2) := rfl

/-- The tangent map sends tangent vectors of the centralizer of `x` into the centralizer
algebra of `x`. -/
theorem chartTangentMap_mem (x : LocalPoints σ (rationalPrimePlace p))
    {z : (BaseField p ⊗[ℚ] A) × BaseField p}
    (hz : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z) :
    chartTangentMap c h z ∈ chartCentralizerAlgebra c h x := by
  rw [isCentralizerTangent_id_iff] at hz
  rw [Subalgebra.mem_centralizer_iff]
  rintro y rfl
  rw [chartUnitsEquiv_val, chartTangentMap_apply]
  refine Prod.ext ?_ (mul_comm _ _)
  exact ((chartSplitting c h).commute_iff_projection (chartSplitting_projection_algebraMap c h)
    x hz.1).1 hz.2

omit [IsScalarTower E K A] in
/-- **Cayley points in the chart.** The chart image of a Cayley point of a tangent vector `z` is
the similitude Cayley chart at the image of `z`. -/
theorem chartUnitsEquiv_of_isCayleyPoint {z : (BaseField p ⊗[ℚ] A) × BaseField p}
    {g : LocalPoints σ (rationalPrimePlace p)} (hg : IsCayleyPoint z g) :
    ((chartUnitsEquiv c h g : (UpperMatrices E K n p × BaseField p)ˣ) :
        UpperMatrices E K n p × BaseField p) =
      Langlands.HarmonicAnalysis.UnitConjugation.similitudeCayley (F := BaseField p)
        (chartTangentMap c h z) := by
  obtain ⟨hu, heq, hν⟩ := hg
  have hπ := chartSplitting_projection_algebraMap c h
  set P := chartSplitting c h
  have hP := P.projection_cayley_eq hπ z (g.1.1 : BaseField p ⊗[ℚ] A) heq
  rw [P.projection_halfVector hπ] at hP
  have hunit : IsUnit (1 - (2⁻¹ : BaseField p) •
      (P.projection z.1 - algebraMap (BaseField p) (UpperMatrices E K n p) (z.2 / 2))) := by
    have := hu.map P.projection
    rwa [map_sub, map_one, ← AlgebraInvolution.CentralExchangeSplitting.halfVector,
      P.projection_halfVector hπ] at this
  rw [chartUnitsEquiv_val, chartTangentMap_apply]
  refine Prod.ext ?_ hν
  simp only [Langlands.HarmonicAnalysis.UnitConjugation.similitudeCayley,
    Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap]
  rw [← smul_mul_assoc, ← hP, mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one]

omit [IsScalarTower E K A] in
/-- An element commuting with `b` commutes with `Ring.inverse b`. -/
theorem commute_ring_inverse {C : Type*} [Ring C] {a b : C} (hab : Commute a b) :
    Commute a (Ring.inverse b) := by
  by_cases hu : IsUnit b
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact hab.units_inv_right
  · rw [Ring.inverse_non_unit _ hu]
    exact Commute.zero_right a

omit [IsScalarTower E K A] in
/-- The similitude Cayley chart preserves the centralizer algebra of `x`. -/
theorem similitudeCayley_mem (x : LocalPoints σ (rationalPrimePlace p))
    {v : UpperMatrices E K n p × BaseField p} (hv : v ∈ chartCentralizerAlgebra c h x) :
    Langlands.HarmonicAnalysis.UnitConjugation.similitudeCayley (F := BaseField p) v ∈
      chartCentralizerAlgebra c h x := by
  rw [Subalgebra.mem_centralizer_iff] at hv ⊢
  rintro y rfl
  have hv' := hv _ rfl
  rw [chartUnitsEquiv_val] at hv' ⊢
  set X : UpperMatrices E K n p := (chartSplitting c h).projection (x.1.1 : BaseField p ⊗[ℚ] A)
  have h1 : Commute X v.1 := congrArg Prod.fst hv'
  have hw : Commute X (v.1 - algebraMap (BaseField p) (UpperMatrices E K n p) (v.2 / 2)) :=
    h1.sub_right (Algebra.commutes _ _).symm
  have hc : Commute X (Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap (F := BaseField p)
      (v.1 - algebraMap (BaseField p) (UpperMatrices E K n p) (v.2 / 2))) := by
    simp only [Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap]
    exact ((Commute.one_right X).add_right (hw.smul_right _)).mul_right
      (commute_ring_inverse ((Commute.one_right X).sub_right (hw.smul_right _)))
  refine Prod.ext ?_ (mul_comm _ _)
  exact (hc.smul_right _).eq

/-- The coordinate vectors `T b i` of a tangent basis of the centralizer of `x`, in the
centralizer algebra. -/
def chartCentralizerVector (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) (i : Fin d) :
    chartCentralizerAlgebra c h x :=
  ⟨chartTangentMap c h (b i), chartTangentMap_mem c h x (hb.1 i)⟩

/-- Tangent vectors of the centralizer are determined by their image in the chart. -/
theorem eq_of_chartTangentMap_eq (x : LocalPoints σ (rationalPrimePlace p))
    {z z' : (BaseField p ⊗[ℚ] A) × BaseField p}
    (hz : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z)
    (hz' : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z')
    (he : chartTangentMap c h z = chartTangentMap c h z') : z = z' := by
  rw [isCentralizerTangent_id_iff] at hz hz'
  have h1 : (chartSplitting c h).projection z.1 = (chartSplitting c h).projection z'.1 :=
    congrArg Prod.fst he
  have h2 : z.2 = z'.2 := by
    have h2' := congrArg Prod.snd he
    rwa [chartTangentMap_apply, chartTangentMap_apply] at h2'
  exact (chartSplitting c h).tangent_eq_of_projection_eq (chartSplitting_projection_algebraMap c h)
    hz.1 hz'.1 h1 h2

/-- Every element of the centralizer algebra is the image of a tangent vector of the
centralizer. -/
theorem exists_chartTangentMap_eq (x : LocalPoints σ (rationalPrimePlace p))
    (w : chartCentralizerAlgebra c h x) :
    ∃ z, IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z ∧ chartTangentMap c h z = w := by
  set P := chartSplitting c h
  have hπ := chartSplitting_projection_algebraMap c h
  refine ⟨P.tangentOfProjection (w : UpperMatrices E K n p × BaseField p).1
    (w : UpperMatrices E K n p × BaseField p).2, ?_, ?_⟩
  · rw [isCentralizerTangent_id_iff]
    refine ⟨P.tangentOfProjection_tangent hπ _ _, ?_⟩
    rw [P.commute_iff_projection hπ x (P.tangentOfProjection_tangent hπ _ _),
      P.projection_tangentOfProjection]
    have hw := (Subalgebra.mem_centralizer_iff _).1 w.2 _ rfl
    rw [chartUnitsEquiv_val] at hw
    exact congrArg Prod.fst hw
  · rw [chartTangentMap_apply, P.projection_tangentOfProjection]
    rfl

/-- The basis of the centralizer algebra given by the chart images of a tangent basis. -/
def chartCentralizerBasis (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) :
    Module.Basis (Fin d) (BaseField p) (chartCentralizerAlgebra c h x) :=
  Module.Basis.mk (v := chartCentralizerVector c h x b hb)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : chartTangentMap c h (∑ i, g i • b i) = chartTangentMap c h 0 := by
        rw [map_sum, map_zero]
        simpa [chartCentralizerVector] using congrArg Subtype.val hg
      have hzero := eq_of_chartTangentMap_eq c h x (isCentralizerTangent_id_sum _ hb.1 g)
        (by simpa using isCentralizerTangent_id_sum (∅ : Finset (Fin d)) hb.1 g) hsum
      obtain ⟨a, -, ha⟩ := hb.2 0 (by simpa using isCentralizerTangent_id_sum ∅ hb.1 g)
      have hg0 : g = a := ha g hzero.symm
      have h00 : (0 : Fin d → BaseField p) = a := ha 0 (by simp)
      intro i
      rw [hg0, ← h00]
      rfl)
    (by
      rintro w -
      obtain ⟨z, hz, hzw⟩ := exists_chartTangentMap_eq c h x w
      obtain ⟨a, ha, -⟩ := hb.2 z hz
      refine Submodule.mem_span_range_iff_exists_fun _ |>.2 ⟨a, ?_⟩
      apply Subtype.ext
      simp only [chartCentralizerVector]
      rw [← hzw, ha, map_sum]
      simp)

/-- The similitude Cayley chart restricted to the centralizer algebra of `x`. -/
def chartCentralizerCayley (x : LocalPoints σ (rationalPrimePlace p))
    (v : chartCentralizerAlgebra c h x) : chartCentralizerAlgebra c h x :=
  ⟨Langlands.HarmonicAnalysis.UnitConjugation.similitudeCayley (F := BaseField p)
    (v : UpperMatrices E K n p × BaseField p), similitudeCayley_mem c h x v.2⟩

omit [IsScalarTower E K A] in
theorem chartCentralizerCayley_val (x : LocalPoints σ (rationalPrimePlace p))
    (v : chartCentralizerAlgebra c h x) :
    (chartCentralizerCayley c h x v : UpperMatrices E K n p × BaseField p) =
      Langlands.HarmonicAnalysis.UnitConjugation.similitudeCayley (F := BaseField p)
        (v : UpperMatrices E K n p × BaseField p) := rfl

omit [IsScalarTower E K A] in
/-- The restricted Cayley chart fixes `1` at `0`. -/
theorem chartCentralizerCayley_zero (x : LocalPoints σ (rationalPrimePlace p)) :
    chartCentralizerCayley c h x 0 = 1 := by
  apply Subtype.ext
  rw [chartCentralizerCayley_val]
  simp [Langlands.HarmonicAnalysis.UnitConjugation.similitudeCayley,
    Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap]

omit [IsScalarTower E K A] in
/-- The restricted Cayley chart has identity derivative in the coordinates of any basis of the
centralizer algebra. -/
theorem hasChartDerivative_chartCentralizerCayley (x : LocalPoints σ (rationalPrimePlace p))
    {d : ℕ} (bC : Module.Basis (Fin d) (BaseField p) (chartCentralizerAlgebra c h x)) :
    Langlands.HarmonicAnalysis.UnitConjugation.HasChartDerivative bC
      (chartCentralizerCayley c h x) LinearMap.id := by
  let bhat := Module.finBasis (BaseField p) (UpperMatrices E K n p × BaseField p)
  have hC := Langlands.HarmonicAnalysis.UnitConjugation.hasChartDerivative_similitudeCayley
    (F := BaseField p) (P := UpperMatrices E K n p)
    (by have := algebraRat.charZero (BaseField p); exact two_ne_zero) bhat
  exact hC.of_injective bC (chartCentralizerAlgebra c h x).val.toLinearMap
    Subtype.val_injective one_pos (fun v _ => rfl) (fun v => rfl)

theorem chartCentralizerBasis_apply (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) (i : Fin d) :
    ((chartCentralizerBasis c h x b hb i : chartCentralizerAlgebra c h x) :
        UpperMatrices E K n p × BaseField p) = chartTangentMap c h (b i) := by
  rw [chartCentralizerBasis, Module.Basis.mk_apply]
  rfl

/-- The element of the centralizer algebra with coordinates `a` is the chart image of the tangent
vector `∑ a i • b i`. -/
theorem chartCentralizerBasis_equivFun_symm (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b)
    (a : Fin d → BaseField p) :
    (((chartCentralizerBasis c h x b hb).equivFun.symm a : chartCentralizerAlgebra c h x) :
        UpperMatrices E K n p × BaseField p) = chartTangentMap c h (∑ i, a i • b i) := by
  rw [Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SetLike.val_smul, chartCentralizerBasis_apply, map_smul]

include c h in
/-- **Small Cayley points exist in the centralizer.** For small coordinates `a`, the tangent
vector `∑ a i • b i` of the centralizer of `x` has a Cayley point in the centralizer whose chart
image is the restricted Cayley chart at the element with coordinates `a`. -/
theorem exists_isCayleyPoint_chartCentralizer (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Fin d → BaseField p, ‖a‖ ≤ r →
      ∃ g : twistedCentralizer (MonoidHom.id _) x,
        IsCayleyPoint (∑ i, a i • b i) (g : LocalPoints σ (rationalPrimePlace p)) := by
  have hπ := chartSplitting_projection_algebraMap c h
  set P := chartSplitting c h
  let bhat := Module.finBasis (BaseField p) (UpperMatrices E K n p × BaseField p)
  let Zl : (Fin d → BaseField p) →ₗ[BaseField p] (BaseField p ⊗[ℚ] A) × BaseField p :=
    Fintype.linearCombination (BaseField p) b
  let Lh : UpperMatrices E K n p × BaseField p →ₗ[BaseField p]
      UpperMatrices E K n p × BaseField p :=
    LinearMap.inl (BaseField p) _ _ ∘ₗ ((2⁻¹ : BaseField p) •
      (LinearMap.fst (BaseField p) _ _ - (2⁻¹ : BaseField p) •
        (Algebra.linearMap (BaseField p) (UpperMatrices E K n p) ∘ₗ
          LinearMap.snd (BaseField p) _ _)))
  let Lt : UpperMatrices E K n p × BaseField p →ₗ[BaseField p]
      UpperMatrices E K n p × BaseField p :=
    LinearMap.inr (BaseField p) _ _ ∘ₗ ((2⁻¹ : BaseField p) • LinearMap.snd (BaseField p) _ _)
  obtain ⟨r1, hr1, h1⟩ := Langlands.HarmonicAnalysis.UnitConjugation.exists_isUnit_one_add_linearMap
    bhat (Lh ∘ₗ chartTangentMap c h ∘ₗ Zl)
  obtain ⟨r2, hr2, h2⟩ := Langlands.HarmonicAnalysis.UnitConjugation.exists_isUnit_one_add_linearMap
    bhat (-(Lh ∘ₗ chartTangentMap c h ∘ₗ Zl))
  obtain ⟨r3, hr3, h3⟩ := Langlands.HarmonicAnalysis.UnitConjugation.exists_isUnit_one_add_linearMap
    bhat (Lt ∘ₗ chartTangentMap c h ∘ₗ Zl)
  refine ⟨min r1 (min r2 r3), lt_min hr1 (lt_min hr2 hr3), fun a ha => ?_⟩
  set z := ∑ i, a i • b i
  have hzt : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z :=
    isCentralizerTangent_id_sum _ hb.1 a
  have hzt' := (isCentralizerTangent_id_iff x z).1 hzt
  have hZl : Zl a = z := Fintype.linearCombination_apply _ _ _
  have hhalf : P.projection (AlgebraInvolution.CentralExchangeSplitting.halfVector z) =
      ((Lh ∘ₗ chartTangentMap c h ∘ₗ Zl) a).1 := by
    rw [P.projection_halfVector hπ]
    simp [Lh, hZl, chartTangentMap_apply, div_eq_inv_mul, smul_sub, Algebra.smul_def, mul_sub]
    rfl
  have hu1 : IsUnit (1 + P.projection (AlgebraInvolution.CentralExchangeSplitting.halfVector z)) := by
    have := (Prod.isUnit_iff.1 (h1 a (ha.trans (min_le_left _ _)))).1
    rwa [Prod.fst_add, Prod.fst_one, ← hhalf] at this
  have hu2 : IsUnit (1 - P.projection (AlgebraInvolution.CentralExchangeSplitting.halfVector z)) := by
    have := (Prod.isUnit_iff.1 (h2 a (ha.trans ((min_le_right _ _).trans (min_le_left _ _))))).1
    rwa [LinearMap.neg_apply, Prod.fst_add, Prod.fst_one, Prod.fst_neg, ← hhalf,
      ← sub_eq_add_neg] at this
  have ht : 1 + z.2 / 2 ≠ 0 := by
    have := (Prod.isUnit_iff.1 (h3 a (ha.trans ((min_le_right _ _).trans (min_le_right _ _))))).2
    have he : ((Lt ∘ₗ chartTangentMap c h ∘ₗ Zl) a).2 = z.2 / 2 := by
      simp [Lt, hZl, chartTangentMap_apply, div_eq_inv_mul]
    rw [Prod.snd_add, Prod.snd_one, he] at this
    exact this.ne_zero
  -- the characteristic is passed explicitly: a local `CharZero` instance would change the
  -- `ℚ`-algebra structure found on `ℚ_p`
  obtain ⟨g', hU, hE, hM⟩ :=
    @AlgebraInvolution.CentralExchangeSplitting.exists_similitude_cayley _ _ _ _ _ _ _ _ _ P
      (algebraRat.charZero (BaseField p)) hπ _ hzt'.1 hu2 hu1 ht
  set g'' : LocalPoints σ (rationalPrimePlace p) := g'
  have hcay : IsCayleyPoint z g'' := ⟨hU, hE, hM⟩
  have hmem : g'' ∈ twistedCentralizer (MonoidHom.id _) x := by
    refine (mem_twistedCentralizer_id_iff x g'').2 ?_
    apply (chartUnitsEquiv c h).injective
    rw [map_mul, map_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, chartUnitsEquiv_of_isCayleyPoint c h hcay]
    have hin := similitudeCayley_mem c h x (chartTangentMap_mem c h x hzt)
    exact ((Subalgebra.mem_centralizer_iff _).1 hin _ rfl).symm
  exact ⟨⟨g'', hmem⟩, hcay⟩

omit [IsScalarTower E K A] in
/-- The chart image of a centralizer element is the chart image of the point. -/
theorem chartCentralizerEquiv_val' (x : LocalPoints σ (rationalPrimePlace p))
    (g : twistedCentralizer (MonoidHom.id _) x) :
    (((chartCentralizerEquiv c h x g : (chartCentralizerAlgebra c h x)ˣ) :
        chartCentralizerAlgebra c h x) : UpperMatrices E K n p × BaseField p) =
      ((chartUnitsEquiv c h (g : LocalPoints σ (rationalPrimePlace p)) :
        (UpperMatrices E K n p × BaseField p)ˣ) : UpperMatrices E K n p × BaseField p) :=
  rfl

/-- **Cayley boxes as chart images.** For all sufficiently small `ρ`, the preimage under
`chartCentralizerEquiv` of the set of values of the restricted Cayley chart on the coordinate box
of radius `ρ` (for the basis `chartCentralizerBasis`) is the set of centralizer elements that are
Cayley points of `∑ a i • b i` with `‖a‖ ≤ ρ`. -/
theorem chartCentralizerEquiv_preimage_eq (x : LocalPoints σ (rationalPrimePlace p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, ρ ≤ r →
      chartCentralizerEquiv c h x ⁻¹'
          {u : (chartCentralizerAlgebra c h x)ˣ | ∃ v : chartCentralizerAlgebra c h x,
            ‖(chartCentralizerBasis c h x b hb).equivFun v‖ ≤ ρ ∧
              chartCentralizerCayley c h x v = u} =
        {g : twistedCentralizer (MonoidHom.id _) x | ∃ a : Fin d → BaseField p, ‖a‖ ≤ ρ ∧
          IsCayleyPoint (∑ i, a i • b i) (g : LocalPoints σ (rationalPrimePlace p))} := by
  obtain ⟨r, hr, hex⟩ := exists_isCayleyPoint_chartCentralizer c h x b hb
  refine ⟨r, hr, fun ρ hρ => ?_⟩
  set bC := chartCentralizerBasis c h x b hb
  have hval : ∀ (a : Fin d → BaseField p) (g : twistedCentralizer (MonoidHom.id _) x),
      IsCayleyPoint (∑ i, a i • b i) (g : LocalPoints σ (rationalPrimePlace p)) →
      chartCentralizerCayley c h x (bC.equivFun.symm a) =
        ((chartCentralizerEquiv c h x g : (chartCentralizerAlgebra c h x)ˣ) :
          chartCentralizerAlgebra c h x) := by
    intro a g hg
    apply Subtype.ext
    rw [chartCentralizerCayley_val, chartCentralizerBasis_equivFun_symm,
      chartCentralizerEquiv_val', chartUnitsEquiv_of_isCayleyPoint c h hg]
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hφ⟩
    refine ⟨bC.equivFun v, hv, ?_⟩
    obtain ⟨g', hg'⟩ := hex (bC.equivFun v) (hv.trans hρ)
    have hgg : g' = g := by
      apply (chartCentralizerEquiv c h x).injective
      apply Units.ext
      rw [← hval _ g' hg', LinearEquiv.symm_apply_apply, hφ]
    rwa [← hgg]
  · rintro ⟨a, ha, hg⟩
    refine ⟨bC.equivFun.symm a, ?_, hval a g hg⟩
    rwa [LinearEquiv.apply_symm_apply]

section Topology

variable [Module.Finite ℚ A]

omit [IsScalarTower E K A] in
variable (E K n p) in
/-- The chart algebra `Π_{w upper} M_n(K_w) × ℚ_p` has the `ℚ_p`-module topology. -/
theorem isModuleTopology_chartAlgebra :
    IsModuleTopology (BaseField p) (UpperMatrices E K n p × BaseField p) := by
  have hK : ∀ w : UpperPlace E K p,
      IsModuleTopology (BaseField p) (w.1.1.adicCompletion K) :=
    fun w => Langlands.BaseChange.isModuleTopology_adicCompletion w.1
  have hM : ∀ w : UpperPlace E K p,
      IsModuleTopology (BaseField p) (Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) :=
    fun w => inferInstanceAs
      (IsModuleTopology (BaseField p) (Fin n → Fin n → w.1.1.adicCompletion K))
  infer_instance

/-- The centralizer algebra has the `ℚ_p`-module topology. -/
theorem isModuleTopology_chartCentralizerAlgebra (x : LocalPoints σ (rationalPrimePlace p)) :
    IsModuleTopology (BaseField p) (chartCentralizerAlgebra c h x) := by
  have := isModuleTopology_chartAlgebra E K n p
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (chartCentralizerAlgebra c h x))

omit [IsScalarTower E K A] in
/-- The chart image of a point depends continuously on the point. -/
theorem continuous_chartUnitsEquiv_val :
    Continuous fun g : LocalPoints σ (rationalPrimePlace p) =>
      ((chartUnitsEquiv c h g : (UpperMatrices E K n p × BaseField p)ˣ) :
        UpperMatrices E K n p × BaseField p) := by
  let : TopologicalSpace (BaseField p ⊗[ℚ] A) := moduleTopology (BaseField p) _
  have hc := continuous_chartEquiv c
  have hfun : (fun g : LocalPoints σ (rationalPrimePlace p) =>
      ((chartUnitsEquiv c h g : (UpperMatrices E K n p × BaseField p)ˣ) :
        UpperMatrices E K n p × BaseField p)) =
      fun g => ((chartSplitting c h).projection (g.1.1 : BaseField p ⊗[ℚ] A),
        (g.1.2 : BaseField p)) :=
    funext fun g => chartUnitsEquiv_val c h g
  rw [hfun]
  refine Continuous.prodMk (continuous_pi fun w => ?_) ?_
  · change Continuous fun g : LocalPoints σ (rationalPrimePlace p) =>
      chartEquiv c.charts (g.1.1 : BaseField p ⊗[ℚ] A) w.1
    exact (continuous_apply w.1).comp
      (hc.comp (Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)))
  · exact Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)

/-- `chartCentralizerEquiv` is continuous. -/
theorem continuous_chartCentralizerEquiv (x : LocalPoints σ (rationalPrimePlace p)) :
    Continuous (chartCentralizerEquiv c h x) := by
  have hval := continuous_chartUnitsEquiv_val c h
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_induced_rng.2 (hval.comp continuous_subtype_val)
  · refine continuous_induced_rng.2
      (((hval.comp continuous_inv).comp continuous_subtype_val).congr fun g => ?_)
    change _ = ((((chartCentralizerEquiv c h x g)⁻¹ : (chartCentralizerAlgebra c h x)ˣ) :
      chartCentralizerAlgebra c h x) : UpperMatrices E K n p × BaseField p)
    rw [← map_inv]
    rfl

omit [IsScalarTower E K A] in
/-- The centralizer of a point is closed. -/
theorem isClosed_twistedCentralizer_id (x : LocalPoints σ (rationalPrimePlace p)) :
    IsClosed (twistedCentralizer (MonoidHom.id _) x : Set (LocalPoints σ (rationalPrimePlace p))) := by
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have : (twistedCentralizer (MonoidHom.id _) x : Set (LocalPoints σ (rationalPrimePlace p))) =
      {g | g * x = x * g} := by
    ext g
    exact mem_twistedCentralizer_id_iff x g
  rw [this]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

end Topology

section Haar

open MeasureTheory

variable [Module.Finite ℚ A]

attribute [local instance] baseField_properSpace

local instance subgroupBorelSpace' {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

instance chartCentralizerAlgebra_isTopologicalRing (x : LocalPoints σ (rationalPrimePlace p)) :
    IsTopologicalRing (chartCentralizerAlgebra c h x) :=
  inferInstanceAs (IsTopologicalRing (chartCentralizerAlgebra c h x).toSubring)

instance chartCentralizerAlgebra_locallyCompactSpace (x : LocalPoints σ (rationalPrimePlace p)) :
    LocallyCompactSpace (chartCentralizerAlgebra c h x) :=
  have := isModuleTopology_chartCentralizerAlgebra c h x
  have := baseField_locallyCompactSpace p
  (locallyCompact_t2_of_isModuleTopology (BaseField p) (chartCentralizerAlgebra c h x)).1

/-- **Haar measures on a centralizer of a split chart.** Let `b` be a tangent basis of the
centralizer of `x` and `μ` an additive Haar measure on the centralizer algebra. For all
sufficiently high levels `m`, every Haar measure `mH` on the centralizer is carried by
`chartCentralizerEquiv` to `mH(cayleyBox m) / μ(X_m)` times `unitHaarOfAdditive`, where `X_m` is
the coordinate box of radius `‖p‖^m` for the basis `chartCentralizerBasis`. -/
theorem exists_map_chartCentralizerEquiv_eq_smul (x : LocalPoints σ (rationalPrimePlace p))
    {d : ℕ} (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p)
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b)
    [MeasurableSpace (chartCentralizerAlgebra c h x)] [BorelSpace (chartCentralizerAlgebra c h x)]
    [MeasurableSpace (chartCentralizerAlgebra c h x)ˣ]
    [BorelSpace (chartCentralizerAlgebra c h x)ˣ]
    (μ : Measure (chartCentralizerAlgebra c h x)) [μ.IsAddHaarMeasure] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (mH : Measure (twistedCentralizer (MonoidHom.id _) x)) [mH.IsHaarMeasure],
        mH.map (chartCentralizerEquiv c h x) =
          (mH (cayleyBox (p := p) (MonoidHom.id _) x b m) /
            μ {v | ‖(chartCentralizerBasis c h x b hb).equivFun v‖ ≤
              ‖(p : BaseField p)‖ ^ m}) •
            Langlands.HarmonicAnalysis.UnitConjugation.unitHaarOfAdditive
              (chartCentralizerAlgebra c h x) μ := by
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution (BaseField p)
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id _) x) :=
    (isClosed_twistedCentralizer_id x).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer (MonoidHom.id _) x) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace (twistedCentralizer (MonoidHom.id _) x) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have hmt := isModuleTopology_chartCentralizerAlgebra c h x
  have : T2Space (chartCentralizerAlgebra c h x) :=
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (chartCentralizerAlgebra c h x)).2
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := BaseField p)
    (A := chartCentralizerAlgebra c h x)
  have : LocallyCompactSpace (chartCentralizerAlgebra c h x)ˣ := hval.locallyCompactSpace
  have : T2Space (chartCentralizerAlgebra c h x)ˣ := hval.isEmbedding.t2Space
  let Θ := continuousMulEquivOfContinuous (chartCentralizerEquiv c h x)
    (continuous_chartCentralizerEquiv c h x)
  obtain ⟨r₀, hr₀, hmain⟩ :=
    Langlands.HarmonicAnalysis.UnitConjugation.exists_map_eq_smul_unitHaarOfAdditive
      (chartCentralizerBasis c h x b hb) μ (chartCentralizerCayley_zero c h x)
      (hasChartDerivative_chartCentralizerCayley c h x _) Θ
  have hΘ : (⇑Θ : twistedCentralizer (MonoidHom.id _) x → (chartCentralizerAlgebra c h x)ˣ) =
      ⇑(chartCentralizerEquiv c h x) :=
    funext fun g => continuousMulEquivOfContinuous_apply _ _ g
  obtain ⟨r₁, hr₁, hpre⟩ := chartCentralizerEquiv_preimage_eq c h x b hb
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (lt_min hr₀ hr₁) (baseField_norm_natCast_lt_one p)
  refine ⟨m₀, fun m hm mH _ => ?_⟩
  have hρpos : 0 < ‖(p : BaseField p)‖ ^ m := pow_pos (baseField_norm_natCast_pos p) m
  have hρle : ‖(p : BaseField p)‖ ^ m ≤ min r₀ r₁ :=
    (pow_le_pow_of_le_one (norm_nonneg _) (baseField_norm_natCast_lt_one p).le hm).trans
      hm₀.le
  have h1 := hmain _ hρpos (hρle.trans (min_le_left _ _)) mH
  have hbox : Θ ⁻¹' {u : (chartCentralizerAlgebra c h x)ˣ | ∃ v : chartCentralizerAlgebra c h x,
        ‖(chartCentralizerBasis c h x b hb).equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m ∧
          chartCentralizerCayley c h x v = u} = cayleyBox (p := p) (MonoidHom.id _) x b m := by
    rw [hΘ, hpre _ (hρle.trans (min_le_right _ _)), cayleyBox_eq_chartImage]
    ext g
    simp [HarmonicAnalysis.chartImage]
  rw [hbox, hΘ] at h1
  exact h1

end Haar

end Langlands.Shimura.KottwitzLocal
