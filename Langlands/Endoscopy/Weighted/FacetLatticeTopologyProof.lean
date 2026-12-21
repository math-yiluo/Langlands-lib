import Langlands.Endoscopy.Weighted.FacetLatticeTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Compact openness of the two facet lattices and reduction fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme Nonstandard
open scoped GroupScheme.Lie.FieldLie

attribute [local instance] lieSpaceTop

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- It suffices to bound the larger subgroup in a finite family of separating
coordinates and describe the smaller one by strict norm inequalities. -/
private theorem compactOpen_of_coordinates
    {F E K I : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F] [CompleteSpace F]
    [AddCommGroup E] [Module F E] [TopologicalSpace E] [IsModuleTopology F E]
    [FiniteDimensional F E] [NormedAddCommGroup K] [NormedSpace F K] [Fintype I]
    (T : E →ₗ[F] (I → K)) (hinj : Function.Injective T) (radius : I → ℝ)
    (U V : AddSubgroup E) (hVU : V ≤ U)
    (hU : ∀ x ∈ U, ∀ j, ‖T x j‖ ≤ radius j)
    (hV : ∀ x, x ∈ V ↔ ∀ j, ‖T x j‖ < radius j) :
    IsOpen (U : Set E) ∧ IsCompact (U : Set E) ∧
    IsOpen (V : Set E) ∧ IsCompact (V : Set E) := by
  have := IsModuleTopology.isTopologicalAddGroup F E
  have hT := IsModuleTopology.continuous_of_linearMap T
  have hv : IsOpen (V : Set E) := by
    have he : (V : Set E) = ⋂ j, {x | ‖T x j‖ < radius j} := by
      ext x
      rw [Set.mem_iInter]
      exact hV x
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).comp hT).norm continuous_const
  have hu : IsOpen (U : Set E) :=
    U.isOpen_of_mem_nhds (Filter.mem_of_superset (hv.mem_nhds V.zero_mem) hVU)
  have hcu : IsCompact (U : Set E) := by
    let e : E ≃ₗ[F] LinearMap.range T := LinearEquiv.ofInjective T hinj
    have : ProperSpace (LinearMap.range T) := FiniteDimensional.proper F _
    obtain ⟨b, hb⟩ := (Set.finite_range radius).bddAbove
    have hc : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
    apply ((isCompact_closedBall (0 : LinearMap.range T) (max b 0)).image hc).of_isClosed_subset
      (U.isClosed_of_isOpen hu)
    intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖T x‖ ≤ max b 0
    exact (pi_norm_le_iff_of_nonneg (le_max_right b 0)).mpr fun j =>
      (hU x hx j).trans (le_max_of_le_left (hb (Set.mem_range_self j)))
  exact ⟨hu, hcu, hv, hcu.of_isClosed_subset (V.isClosed_of_isOpen hv) hVU⟩

/-- Ambient fibres of an additive reduction map with compact open kernel. -/
private theorem compactOpen_fibre {E W : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup W] (U V : AddSubgroup E) (hVU : V ≤ U)
    (g : U →+ W) (hg : ∀ x : U, g x = 0 ↔ x.val ∈ V)
    (ho : IsOpen (V : Set E)) (hc : IsCompact (V : Set E)) (z : W) :
    let fibre := {x : E | ∃ hx : x ∈ U, g ⟨x, hx⟩ = z}
    IsOpen fibre ∧ IsCompact fibre := by
  intro fibre
  rcases fibre.eq_empty_or_nonempty with he | ⟨x, hx, hxz⟩
  · rw [he]
    exact ⟨isOpen_empty, isCompact_empty⟩
  have he : fibre = (Homeomorph.addRight x) '' (V : Set E) := by
    ext y
    constructor
    · rintro ⟨hy, hyz⟩
      refine ⟨y - x, (hg (⟨y, hy⟩ - ⟨x, hx⟩)).mp ?_, sub_add_cancel y x⟩
      rw [map_sub, hyz, hxz, sub_self]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨U.add_mem (hVU hw) hx, ?_⟩
      change g (⟨w, hVU hw⟩ + ⟨x, hx⟩) = z
      rw [map_add, (hg ⟨w, hVU hw⟩).mpr hw, zero_add, hxz]
  rw [he]
  exact ⟨(Homeomorph.addRight x).isOpenMap _ ho, hc.image (Homeomorph.addRight x).continuous⟩

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {ι : Type*}

local notation "K" => SeparableClosure F

/-- Read toral evaluations on an integral basis, followed by the root entries. -/
private def readBasis (L : Type*) [Field L] (b : Module.Basis ι ℤ D.X) :
    (ToralPoint D L × (R → L)) →ₗ[L] (ι ⊕ R → L) where
  toFun z := Sum.elim (fun j => z.1 (b j)) z.2
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

private theorem readBasis_injective (L : Type*) [Field L] (b : Module.Basis ι ℤ D.X) :
    Function.Injective (readBasis (R := R) L b) := by
  intro z w h
  exact Prod.ext (b.ext fun j => congrFun h (.inl j)) (funext fun a => congrFun h (.inr a))

/-- Extend scalars, invert the geometric expansion and read the chosen coordinates. -/
private def Chart.projection (C : Chart R P) (b : Module.Basis ι ℤ D.X) :
    RationalLie.Space C.G →ₗ[F] (ι ⊕ R → K) where
  toFun X := readBasis K b (C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) X))
  map_add' X Y := by rw [map_add, map_add, map_add]
  map_smul' c X := by
    rw [map_smulₛₗ, map_smul, map_smul]
    exact algebraMap_smul K c _

private theorem Chart.projection_injective (C : Chart R P) (b : Module.Basis ι ℤ D.X) :
    Function.Injective (C.projection b) := by
  intro X Y h
  exact Lie.lieKernelMapLinear_base_injective F K C.G
    (C.expand.symm.injective (readBasis_injective K b h))

private theorem Chart.Coordinates.projection_eq (f : C.Coordinates) (b : Module.Basis ι ℤ D.X)
    (X : RationalLie.Space C.G) : C.projection b X =
      Sum.elim (fun j => ((f.coords X).1 (b j)).val) (fun a => ((f.coords X).2 a).val) := by
  change readBasis K b (C.expand.symm (GeometricLie.extend K C.G X).val) = _
  rw [← f.spec, LinearEquiv.symm_apply_apply]
  rfl

/-- A strict valuation bound on an integral basis extends to all characters. -/
private theorem strict_on_basis (b : Module.Basis ι ℤ D.X) (P : TameGrading B)
    (d : ℚ) (H : ToralPoint D B.tameField)
    (h : ∀ j, (d : WithTop ℚ) < P.graded.val (H (b j))) (χ : D.X) :
    (d : WithTop ℚ) < P.graded.val (H χ) := by
  let S : AddSubgroup D.X := {
    carrier := {a | (d : WithTop ℚ) < P.graded.val (H a)}
    zero_mem' := by simp
    add_mem' := by
      intro a c ha hc
      simp only [Set.mem_ofPred_eq, map_add]
      exact lt_of_lt_of_le (lt_min ha hc) (P.graded.val.map_add _ _)
    neg_mem' := by intro a ha; simpa using ha }
  have hs : Submodule.span ℤ (Set.range b) ≤ S.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  rw [b.span_eq] at hs
  exact hs (Submodule.mem_top (R := ℤ) (x := χ))

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

/-- The same spectral radius works for the weak and the strict cut, even at
zero and at depths not attained by the tame valuation. -/
private theorem norm_cuts (P : TameGrading B) (d : ℚ) (z : B.tameField) :
    ((d : WithTop ℚ) ≤ P.graded.val z ↔ ‖z.val‖ ≤ Real.exp (-(d * LocalField.localLogScale F))) ∧
    ((d : WithTop ℚ) < P.graded.val z ↔ ‖z.val‖ < Real.exp (-(d * LocalField.localLogScale F))) := by
  by_cases hz : z.val = 0
  · have hz' : z = 0 := Subtype.ext hz
    simp [hz', Real.exp_pos, (Real.exp_pos _).le]
  have hm : StrictMono (WithTop.map (fun t : ℚ => (t : ℝ))) := Rat.cast_strictMono.withTop_map
  have hv := P.val_eq z
  rw [LocalField.algebraicExtensionAddValuation,
    LocalField.logAdditiveValuation_of_ne_zero _ _ _ hz] at hv
  change WithTop.map _ (P.graded.val z) =
    ((-Real.log ‖z.val‖ / LocalField.localLogScale F : ℝ) : WithTop ℝ) at hv
  have hc := LocalField.localLogScale_pos F
  have hp := norm_pos_iff.mpr hz
  constructor
  · rw [← hm.le_iff_le, WithTop.map_coe, hv, WithTop.coe_le_coe, le_div_iff₀ hc, le_neg,
      Real.log_le_iff_le_exp hp]
  · rw [← hm.lt_iff_lt, WithTop.map_coe, hv, WithTop.coe_lt_coe, lt_div_iff₀ hc, lt_neg,
      Real.log_lt_iff_lt_exp hp]

private theorem compactOpen_lattices (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ) :
    IsOpen (f.lattice v d : Set (RationalLie.Space C.G)) ∧
    IsCompact (f.lattice v d : Set (RationalLie.Space C.G)) ∧
    IsOpen (f.strict v d : Set (RationalLie.Space C.G)) ∧
    IsCompact (f.strict v d : Set (RationalLie.Space C.G)) := by
  let : Fintype R := Fintype.ofFinite R
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have : FiniteDimensional F (RationalLie.Space C.G) := Lie.finite_lieKernel_of_smooth C.G
  let b := Module.finBasis ℤ D.X
  let cut : Fin (Module.finrank ℤ D.X) ⊕ R → ℚ := Sum.elim (fun _ => d) (rootDepth v d)
  let radius := fun j => Real.exp (-(cut j * LocalField.localLogScale F))
  apply compactOpen_of_coordinates (C.projection b) (C.projection_injective b) radius
    (f.lattice v d) (f.strict v d) (f.strict_le v d)
  · intro X hX
    rw [f.projection_eq b X]
    obtain ⟨ht, hr⟩ := (f.mem_lattice v d X).mp hX
    rintro (j | a)
    · exact (norm_cuts P d _).1.mp (ht (b j))
    · exact (norm_cuts P (rootDepth v d a) _).1.mp (hr a)
  · intro X
    rw [f.projection_eq b X, f.mem_strict]
    constructor
    · rintro ⟨ht, hr⟩ (j | a)
      · exact (norm_cuts P d _).2.mp (ht (b j))
      · exact (norm_cuts P (rootDepth v d a) _).2.mp (hr a)
    · intro h
      refine ⟨strict_on_basis b P d (f.coords X).1 ?_, ?_⟩
      · exact fun j => (norm_cuts P d _).2.mpr (h (.inl j))
      · exact fun a => (norm_cuts P (rootDepth v d a) _).2.mpr (h (.inr a))

/-- Both depth lattices and all ambient fibres of leading reduction are compact open. -/
theorem latticeTopology : LatticeTopologyStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C f v d
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  obtain ⟨ho, hc, ho', hc'⟩ := compactOpen_lattices f v d
  exact ⟨ho, hc, ho', hc', compactOpen_fibre (f.lattice v d) (f.strict v d)
    (f.strict_le v d) (f.leading v d) (f.leading_zero_iff v d) ho' hc'⟩

end Langlands.Endoscopy.Weighted.Facet
