import Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenStatement
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Units

/-! # The chart level is a compact open subgroup: proof

This file proves `KottwitzUnramified.ChartLevelCompactOpenStatement`. See
`KottwitzChartLevelCompactOpenProof.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura

section General

/-- A ring isomorphism `e : B ≃+* M` from a finite-dimensional algebra `B` over a complete
nontrivially normed field `𝕜`, carrying the module topology, onto a Hausdorff topological ring
`M` is a homeomorphism as soon as `r ↦ e (algebraMap 𝕜 B r)` is continuous. -/
def ringEquivHomeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {B : Type*} [Ring B] [Algebra 𝕜 B] [TopologicalSpace B] [IsModuleTopology 𝕜 B]
    [FiniteDimensional 𝕜 B]
    {M : Type*} [Ring M] [TopologicalSpace M] [IsTopologicalRing M] [T2Space M]
    (e : B ≃+* M) (he : Continuous fun r : 𝕜 => e (algebraMap 𝕜 B r)) : B ≃ₜ M where
  toEquiv := e.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_ringHom (R := 𝕜) e.toRingHom he
  continuous_invFun := by
    let _ : Module 𝕜 M := Module.compHom M (e.toRingHom.comp (algebraMap 𝕜 B))
    let e' : B ≃ₗ[𝕜] M :=
      { e.toAddEquiv with
        map_smul' := fun r b => by
          change e (r • b) = e (algebraMap 𝕜 B r) * e b
          rw [Algebra.smul_def, map_mul] }
    have : ContinuousSMul 𝕜 M := ⟨(he.comp continuous_fst).mul continuous_snd⟩
    have : FiniteDimensional 𝕜 M := e'.finiteDimensional
    have : IsModuleTopology 𝕜 M := isModuleTopologyOfFiniteDimensional
    have : ContinuousAdd B := IsModuleTopology.toContinuousAdd 𝕜 B
    exact IsModuleTopology.continuous_of_linearMap e'.symm.toLinearMap

@[simp] theorem ringEquivHomeomorph_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜]
    {B : Type*} [Ring B] [Algebra 𝕜 B] [TopologicalSpace B] [IsModuleTopology 𝕜 B]
    [FiniteDimensional 𝕜 B]
    {M : Type*} [Ring M] [TopologicalSpace M] [IsTopologicalRing M] [T2Space M]
    (e : B ≃+* M) (he : Continuous fun r : 𝕜 => e (algebraMap 𝕜 B r)) (b : B) :
    ringEquivHomeomorph e he b = e b :=
  rfl

/-- The similitude group of an involution of a Hausdorff topological ring is closed in
`Aˣ × Rˣ`, when the involution and the scalar map are continuous. -/
theorem isClosed_similitudes {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace R] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (σ : AlgebraInvolution R A) (hσ : Continuous σ) (hR : Continuous (algebraMap R A)) :
    IsClosed (σ.similitudes : Set (Aˣ × Rˣ)) := by
  have h : (σ.similitudes : Set (Aˣ × Rˣ)) =
      {x | (x.1 : A) * σ x.1 = algebraMap R A x.2} := by
    ext x
    exact σ.mem_similitudes_iff x
  rw [h]
  exact isClosed_eq
    ((Units.continuous_val.comp continuous_fst).mul
      (hσ.comp (Units.continuous_val.comp continuous_fst)))
    (hR.comp (Units.continuous_val.comp continuous_snd))

end General

namespace KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

section Integral

variable (K : Type v) [Field K] [NumberField K]
variable (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)

/-- The integral matrices `∏_{w ∣ p} M_n(O_w)` are open in `∏_{w ∣ p} M_n(K_w)`. -/
theorem isOpen_integralMatrices :
    IsOpen (integralMatrices K p n : Set (MatrixProduct K p n)) := by
  have h : (integralMatrices K p n : Set (MatrixProduct K p n)) =
      ⋂ w, ⋂ k, ⋂ l, (fun x : MatrixProduct K p n => x w k l) ⁻¹'
        (w.1.adicCompletionIntegers K : Set (w.1.adicCompletion K)) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    exact Iff.rfl
  rw [h]
  exact isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun l =>
      (Valued.isOpen_valuationSubring (w.1.adicCompletion K)).preimage
        ((continuous_apply w).matrix_elem k l)

/-- The integral matrices `∏_{w ∣ p} M_n(O_w)` are compact. -/
theorem isCompact_integralMatrices :
    IsCompact (integralMatrices K p n : Set (MatrixProduct K p n)) := by
  have h : (integralMatrices K p n : Set (MatrixProduct K p n)) =
      Set.pi Set.univ fun (w : FinitePlacesAbove K p) => Set.pi Set.univ fun _ =>
        Set.pi Set.univ fun _ => (w.1.adicCompletionIntegers K : Set (w.1.adicCompletion K)) := by
    ext x
    exact ⟨fun h w _ k _ l _ => h w k l, fun h w k l => h w trivial k trivial l trivial⟩
  rw [h]
  exact isCompact_univ_pi fun (w : FinitePlacesAbove K p) => isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => Langlands.Global.isCompact_adicCompletionIntegers K w.1

end Integral

section Chart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable (σ : SecondKindInvolution E K A) {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- A chart at a place above `p` makes the scalar extension of `A` a finite-dimensional
matrix algebra. Finiteness descends to `K` and hence to `ℚ`. -/
private theorem finite_over_rat_of_placeCharts (φ : PlaceCharts K A p n) :
    Module.Finite ℚ A := by
  let w := placeAbove K p
  let F := w.1.adicCompletion K
  have : Module.Finite F (F ⊗[K] A) := Module.Finite.equiv (φ w).symm.toLinearEquiv
  have : Module.Finite K A := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat F
  exact Module.Finite.trans K A

/-- The chart isomorphism is continuous on scalars from `ℚ_p`. At each place `w` above `p`,
the scalar map sends `r` to the scalar matrix of its image in `K_w`. -/
theorem continuous_chartEquiv_algebraMap (φ : PlaceCharts K A p n) :
    Continuous fun r : p.adicCompletion ℚ =>
      chartEquiv φ (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) r) := by
  refine continuous_pi fun w => ?_
  simp only [chartEquiv_algebraMap]
  exact (continuous_algebraMap (w.1.adicCompletion K) _).comp
    (FiniteExtension.continuous_completionMap p w.1)

/-- The module topology of `ℚ_p ⊗[ℚ] A` over `ℚ_p`, the topology underlying `LocalPoints`. -/
local instance tensorTopology : TopologicalSpace (p.adicCompletion ℚ ⊗[ℚ] A) :=
  moduleTopology (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)

/-- The topology `tensorTopology` is the module topology of `ℚ_p ⊗[ℚ] A` over `ℚ_p`. -/
local instance tensorIsModuleTopology :
    IsModuleTopology (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) :=
  ⟨rfl⟩

/-- The chart isomorphism `ℚ_p ⊗[ℚ] A ≃ ∏_{w ∣ p} M_n(K_w)` is a homeomorphism for the module
topology on the source and the product topology on the target. -/
def chartHomeomorph (φ : PlaceCharts K A p n) :
    p.adicCompletion ℚ ⊗[ℚ] A ≃ₜ MatrixProduct K p n :=
  letI : Module.Finite ℚ A := finite_over_rat_of_placeCharts φ
  letI : NontriviallyNormedField (p.adicCompletion ℚ) :=
    Valued.toNontriviallyNormedField (p.adicCompletion ℚ) (WithZero (Multiplicative ℤ))
  ringEquivHomeomorph (chartEquiv φ) (continuous_chartEquiv_algebraMap φ)

theorem chartHomeomorph_apply (φ : PlaceCharts K A p n) (x : p.adicCompletion ℚ ⊗[ℚ] A) :
    chartHomeomorph φ x = chartEquiv φ x :=
  rfl

/-- The point map `g ↦ Ψ(g)` from `G(ℚ_p)` to the units of `∏_{w ∣ p} M_n(K_w)` is
continuous. -/
theorem continuous_pointUnit (φ : PlaceCharts K A p n) :
    Continuous (pointUnit (σ := σ) φ) :=
  (Continuous.units_map (chartEquiv φ).toMonoidHom (chartHomeomorph φ).continuous).comp
    (continuous_fst.comp continuous_subtype_val)

/-- If the matrix coordinates of a point `g` of `G(ℚ_p)` are integral, then its multiplier
lies in `ℤ_p`. -/
theorem multiplier_mem_integers (c : UnramifiedChart σ p n) (hn : 0 < n)
    (g : LocalPoints σ p)
    (hg : (pointUnit c.charts g : MatrixProduct K p n) ∈ integralMatrices K p n) :
    ((g.1.2 : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) ∈ p.adicCompletionIntegers ℚ := by
  obtain ⟨w⟩ := finitePlacesAbove_nonempty (L := K) p
  let τ := σ.rationalInvolution.baseChange (p.adicCompletion ℚ)
  let x : p.adicCompletion ℚ ⊗[ℚ] A := g.1.1
  change chartEquiv c.charts x ∈ integralMatrices K p n at hg
  have hsim : x * τ x = algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)
      ((g.1.2 : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ) :=
    (τ.mem_similitudes_iff g.1).mp g.2
  have hθ : chartEquiv c.charts (τ x) =
      transportedInvolution σ c.charts (chartEquiv c.charts x) := by
    rw [transportedInvolution, RingEquiv.symm_apply_apply]
  have hθint : transportedInvolution σ c.charts (chartEquiv c.charts x) ∈
      integralMatrices K p n := by
    intro w k l
    rw [c.involution_eq]
    exact c.conj_integer w _ (hg _ _ _)
  have hprod : chartEquiv c.charts (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)
      ((g.1.2 : (p.adicCompletion ℚ)ˣ) : p.adicCompletion ℚ)) ∈ integralMatrices K p n := by
    rw [← hsim, map_mul, hθ]
    exact mul_mem hg hθint
  have h := hprod w ⟨0, hn⟩ ⟨0, hn⟩
  rw [chartEquiv_algebraMap, Matrix.algebraMap_matrix_apply,
    ite_eq_left_of_eq_true _ _ (eq_self _), Algebra.algebraMap_self, RingHom.id_apply] at h
  exact (FiniteExtension.completionMap_mem_integers_iff p w.1 _).mp h

variable (n) in
/-- **The chart level is compact open.** For `0 < n`, every finite place `p` of `ℚ` and every
unramified chart `c` at `p`, the chart level `c.level` is open and compact in
`G(ℚ_p) = LocalPoints σ p`. -/
theorem chartLevelCompactOpen : ChartLevelCompactOpenStatement σ n := by
  intro hn p c
  let B := p.adicCompletion ℚ ⊗[ℚ] A
  let O := (integralMatrices K p n).toSubmonoid
  let Z := (p.adicCompletionIntegers ℚ).toSubring.toSubmonoid
  have hlevel : (c.level : Set (LocalPoints σ p)) = pointUnit c.charts ⁻¹' (O.units : Set _) :=
    rfl
  constructor
  · rw [hlevel]
    exact (Submonoid.isOpen_units (U := O) (isOpen_integralMatrices K p n)).preimage
      (continuous_pointUnit σ c.charts)
  · let τ := σ.rationalInvolution.baseChange (p.adicCompletion ℚ)
    let F : (MatrixProduct K p n)ˣ →* Bˣ := Units.map (chartEquiv c.charts).symm.toMonoidHom
    have hF : Continuous F :=
      Continuous.units_map _ (chartHomeomorph c.charts).symm.continuous
    have hO : IsCompact (O.units : Set (MatrixProduct K p n)ˣ) :=
      Submonoid.units_isCompact (S := O) (isCompact_integralMatrices K p n)
    have hZ : IsCompact (Z.units : Set (p.adicCompletion ℚ)ˣ) :=
      Submonoid.units_isCompact (S := Z) (Langlands.Global.isCompact_adicCompletionIntegers ℚ p)
    have hset : (c.level : Set (LocalPoints σ p)) =
        (fun g : LocalPoints σ p => g.1) ⁻¹' ((F '' O.units) ×ˢ (Z.units : Set _)) := by
      ext g
      constructor
      · intro hg
        have hg' := (Submonoid.mem_units_iff O (pointUnit c.charts g)).mp hg
        have hginv : (pointUnit c.charts g⁻¹ : MatrixProduct K p n) ∈ integralMatrices K p n := by
          rw [map_inv]
          exact hg'.2
        refine ⟨⟨pointUnit c.charts g, hg, ?_⟩, ?_⟩
        · apply Units.ext
          exact (chartEquiv c.charts).symm_apply_apply _
        · exact ⟨multiplier_mem_integers σ c hn g hg'.1,
            multiplier_mem_integers σ c hn g⁻¹ hginv⟩
      · rintro ⟨⟨u, hu, hgu⟩, -⟩
        have hgu' : pointUnit c.charts g = u := by
          apply Units.ext
          change chartEquiv c.charts (g.1.1 : B) = (u : MatrixProduct K p n)
          rw [← hgu]
          exact (chartEquiv c.charts).apply_symm_apply _
        change pointUnit c.charts g ∈ O.units
        rw [hgu']
        exact hu
    have : Module.Finite ℚ A := finite_over_rat_of_placeCharts c.charts
    have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing (p.adicCompletion ℚ) B
    have : T2Space B := (chartHomeomorph c.charts).isEmbedding.t2Space
    have hτ : Continuous τ := IsModuleTopology.continuous_of_linearMap τ.linear
    have hR : Continuous (algebraMap (p.adicCompletion ℚ) B) :=
      continuous_algebraMap (p.adicCompletion ℚ) B
    rw [hset]
    exact (isClosed_similitudes τ hτ hR).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hO.image hF).prod hZ)

end Chart

end KottwitzUnramified

end Langlands.Shimura
