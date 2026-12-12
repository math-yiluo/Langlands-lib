import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.RealReductive.RightRegularHilbertRepresentation
import Langlands.Representation.RealReductive.SmoothCentralBitranslation

/-! # Closed right regular subspaces with central and left compact equations -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory
open Langlands.Analysis Langlands.Archimedean
open scoped BigOperators

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local instance centralRegularNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance centralRegularNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance centralRegularExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "S" => R.smoothScalarFunctions
local notation "D" => R.smoothScalarRightEnveloping
local notation "K" => R.maximalCompact
local notation "T" => R.smoothScalarBiTranslate

variable [MeasurableSpace G] (μ : Measure G)

/-- The submodule of smooth square-integrable scalar functions. -/
def smoothScalarL2 : Submodule ℂ S where
  carrier := {f | MemLp (f : G → ℂ) 2 μ}
  zero_mem' := by simp
  add_mem' := fun hf hg => MemLp.add hf hg
  smul_mem' := fun c _ hf => MemLp.const_smul hf c

/-- Send an actual smooth \(L^2\) function to its equivalence class. -/
def smoothScalarToLp : (R.smoothScalarL2 μ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (show MemLp ((f : S) : G → ℂ) 2 μ from f.property).toLp _
  map_add' f g := MemLp.toLp_add f.property g.property
  map_smul' c f := MemLp.toLp_const_smul c f.property

variable (A : Ideal R.envelopingCenter) {n : ℕ}

/-- Smooth square-integrable functions satisfying central equations and a fixed
finite prescription for left compact translation. -/
def centralRegularSmoothSpace (k : Fin n → K) (c : K → Fin n → ℂ) : Submodule ℂ S where
  carrier := {f | MemLp (f : G → ℂ) 2 μ ∧ (∀ z ∈ A, D z.val f = 0) ∧
    ∀ l : K, T (l : G) 1 f = ∑ i, c l i • T (k i : G) 1 f}
  zero_mem' := by simp
  add_mem' := by
    intro f q hf hq
    obtain ⟨hfLp, hfC, hfK⟩ := hf
    obtain ⟨hqLp, hqC, hqK⟩ := hq
    refine ⟨hfLp.add hqLp, fun z hz => ?_, fun l => ?_⟩
    · rw [map_add, hfC z hz, hqC z hz, add_zero]
    · simp only [map_add, hfK l, hqK l, smul_add, Finset.sum_add_distrib]
  smul_mem' := by
    intro b f hf
    obtain ⟨hfLp, hfC, hfK⟩ := hf
    refine ⟨hfLp.const_smul b, fun z hz => ?_, fun l => ?_⟩
    · rw [map_smul, hfC z hz, smul_zero]
    · simp only [map_smul, hfK l, Finset.smul_sum, smul_comm b]

theorem mem_centralRegularSmoothSpace (k : Fin n → K) (c : K → Fin n → ℂ) (f : S) :
    f ∈ centralRegularSmoothSpace R μ A k c ↔
      MemLp (f : G → ℂ) 2 μ ∧ (∀ z ∈ A, D z.val f = 0) ∧
        ∀ l : K, T (l : G) 1 f = ∑ i, c l i • T (k i : G) 1 f :=
  Iff.rfl

/-- The map from the prescribed smooth function space into the right regular Hilbert space. -/
def centralRegularSmoothToLp (k : Fin n → K) (c : K → Fin n → ℂ) :
    centralRegularSmoothSpace R μ A k c →ₗ[ℂ] Lp ℂ 2 μ := by
  have h : centralRegularSmoothSpace R μ A k c ≤ R.smoothScalarL2 μ :=
    fun _ hf => ((R.mem_centralRegularSmoothSpace μ A k c _).mp hf).1
  exact (R.smoothScalarToLp μ).comp (Submodule.inclusion h)

variable [BorelSpace G] [μ.IsMulRightInvariant]

theorem toLp_smoothScalarRightTranslate (f : S) (hf : MemLp (f : G → ℂ) 2 μ) (g : G) :
    ∃ hp : MemLp (T 1 g f : G → ℂ) 2 μ,
      hp.toLp _ = compactRightRegular μ g (hf.toLp f) := by
  let e := measurePreserving_mul_right μ g
  let hp : MemLp (T 1 g f : G → ℂ) 2 μ := by
    rw [show (T 1 g f : G → ℂ) = (f : G → ℂ) ∘ (· * g) from
      funext fun x => by simp]
    exact hf.comp_measurePreserving e
  refine ⟨hp, Lp.ext ?_⟩
  have hr := e.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  have ht := Lp.coeFn_compMeasurePreserving (hf.toLp (f : G → ℂ)) e
  filter_upwards [hp.coeFn_toLp, hr, ht] with x hx hr ht
  change hp.toLp _ x = Lp.compMeasurePreserving (· * g) e (hf.toLp f) x
  rw [hx, ht, smoothScalarBiTranslate_apply, one_mul]
  exact hr.symm

private theorem mem_centralRegularSmoothSpace_rightTranslate
    (k : Fin n → K) (c : K → Fin n → ℂ) (hR : R.IsInnerType) (g : G)
    {f : S} (hf : f ∈ centralRegularSmoothSpace R μ A k c) :
    T 1 g f ∈ centralRegularSmoothSpace R μ A k c := by
  obtain ⟨hLp, hD, hK⟩ := (R.mem_centralRegularSmoothSpace μ A k c f).mp hf
  obtain ⟨hmem, -⟩ := R.toLp_smoothScalarRightTranslate μ f hLp g
  refine (R.mem_centralRegularSmoothSpace μ A k c _).mpr ⟨hmem, ?_, ?_⟩
  · intro z hz
    rw [R.smoothCentralBitranslation hR, hD z hz, map_zero]
  · intro l
    have hcomm (b : K) : T (b : G) 1 (T 1 g f) = T 1 g (T (b : G) 1 f) := by
      apply Subtype.ext
      funext x
      simp [mul_assoc]
    simp_rw [hcomm]
    rw [hK, map_sum]
    simp only [map_smul]

/-- The closure in \(L^2\) of the smooth functions satisfying the prescribed equations. -/
def centralRegularSubspace (k : Fin n → K) (c : K → Fin n → ℂ) : Submodule ℂ (Lp ℂ 2 μ) :=
  (R.centralRegularSmoothToLp μ A k c).range.topologicalClosure

theorem rightRegular_mem_centralRegularSubspace
    (k : Fin n → K) (c : K → Fin n → ℂ) (hR : R.IsInnerType) (g : G)
    (y : R.centralRegularSubspace μ A k c) :
    compactRightRegular μ g y ∈ R.centralRegularSubspace μ A k c := by
  let L := (compactRightTranslateL2 μ g).toContinuousLinearMap
  have hclosed : IsClosed ((R.centralRegularSubspace μ A k c : Set (Lp ℂ 2 μ))) :=
    Submodule.isClosed_topologicalClosure _
  have hpre : IsClosed (L ⁻¹' (R.centralRegularSubspace μ A k c : Set (Lp ℂ 2 μ))) :=
    hclosed.preimage L.continuous
  apply closure_minimal _ hpre y.property
  rintro _ ⟨f, rfl⟩
  let q : centralRegularSmoothSpace R μ A k c :=
    ⟨T 1 g (f : S), R.mem_centralRegularSmoothSpace_rightTranslate μ A k c hR g f.property⟩
  have hLp := ((R.mem_centralRegularSmoothSpace μ A k c (f : S)).mp f.property).1
  obtain ⟨hLp', hq⟩ := R.toLp_smoothScalarRightTranslate μ (f : S) hLp g
  exact Submodule.le_topologicalClosure _ ⟨q, hq⟩

variable [R1Space G] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- The closed regular model for the prescribed central and left compact equations. -/
def centralRegularRepresentation (k : Fin n → K) (c : K → Fin n → ℂ)
    (hR : R.IsInnerType) : HilbertRepresentation.{v, v} G :=
  let V := R.centralRegularSubspace μ A k c
  let hV := R.rightRegular_mem_centralRegularSubspace μ A k c hR
  { Space := V
    completeSpace := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    action := invariantSubmoduleRepresentation (rightRegularL2Action μ) V hV
    continuous_action := isContinuousRepresentation_invariantSubmodule _ V hV
      (isContinuousRepresentation_rightRegularL2Action μ) }

/-- The closed regular model inherits the regular \(L^2\) action isometrically. -/
def CentralRegularSubspaceStatement (k : Fin n → K) (c : K → Fin n → ℂ) : Prop :=
  ∀ hR : R.IsInnerType,
    let σ := R.centralRegularRepresentation μ A k c hR
    σ.IsUnitary ∧
      ∃ J : σ.Space →ₗᵢ[ℂ] Lp ℂ 2 μ,
        (∀ g x, J (σ.action g x) = compactRightRegular μ g (J x)) ∧
          LinearMap.range J.toLinearMap = R.centralRegularSubspace μ A k c

theorem centralRegularSubspace_isUnitary (k : Fin n → K) (c : K → Fin n → ℂ) :
    CentralRegularSubspaceStatement R μ A k c := by
  intro hR σ
  let V := R.centralRegularSubspace μ A k c
  refine ⟨?_, V.subtypeₗᵢ, fun _ _ => rfl, Submodule.range_subtype _⟩
  intro g x y
  let x' : V := x
  let y' : V := y
  exact inner_compactRightRegular μ g (x' : Lp ℂ 2 μ) (y' : Lp ℂ 2 μ)

end Langlands.RealReductive.RealReductiveGroup
