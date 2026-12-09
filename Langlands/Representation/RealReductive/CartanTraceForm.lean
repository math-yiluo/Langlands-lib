import Langlands.Representation.RealReductive.Cartan
import Langlands.Representation.RealReductive.PolarFactors
import Mathlib.Algebra.Lie.TraceForm

/-! # The trace form on Cartan subalgebras -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 100] LieRing.ofAssociativeRing

private def leftRegularRepresentation : R.lieAlgebra →ₗ⁅ℝ⁆ Module.End ℝ A :=
  (Algebra.lmul ℝ A).toLieHom.comp R.lieAlgebra.incl

/-- The trace form of the Lie algebra acting on the ambient algebra by left multiplication. -/
def lieAlgebraTraceForm : LinearMap.BilinForm ℝ R.lieAlgebra :=
  let f := R.leftRegularRepresentation
  let : LieRingModule R.lieAlgebra A := LieRingModule.compLieHom A f
  let : LieModule ℝ R.lieAlgebra A := LieModule.compLieHom A f
  LieModule.traceForm ℝ R.lieAlgebra A

theorem lieAlgebraTraceForm_apply (X Y : R.lieAlgebra) :
    R.lieAlgebraTraceForm X Y = regularTrace A ((X : A) * (Y : A)) := by
  unfold lieAlgebraTraceForm
  rw [LieModule.traceForm_apply_apply, regularTrace_apply]
  congr 1
  ext z
  exact (mul_assoc (X : A) (Y : A) z).symm

private theorem lieAlgebraTraceForm_skew (X Y Z : R.lieAlgebra) :
    R.lieAlgebraTraceForm ⁅X, Y⁆ Z = -R.lieAlgebraTraceForm Y ⁅X, Z⁆ := by
  let f := R.leftRegularRepresentation
  let : LieRingModule R.lieAlgebra A := LieRingModule.compLieHom A f
  let : LieModule ℝ R.lieAlgebra A := LieModule.compLieHom A f
  unfold lieAlgebraTraceForm
  exact LieModule.traceForm_apply_lie_apply' ℝ R.lieAlgebra A X Y Z

private theorem eq_zero_of_lieAlgebraTraceForm_eq_zero {X : R.lieAlgebra}
    (hX : ∀ Y : R.lieAlgebra, R.lieAlgebraTraceForm X Y = 0) : X = 0 := by
  apply Subtype.ext
  by_contra hn
  have hz := hX (R.daggerLie X)
  rw [R.lieAlgebraTraceForm_apply] at hz
  change regularTrace A ((X : A) * R.dagger (X : A)) = 0 at hz
  have hpos := R.dagger_isPositive (R.dagger (X : A)) (by
    intro he
    apply hn
    change (X : A) = 0
    rw [← R.dagger.apply_apply (X : A), he, R.dagger.apply_zero])
  rw [R.dagger.apply_apply, ← regularTrace_apply, hz] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- The trace form separates vectors on every Cartan subalgebra. -/
theorem eq_zero_of_cartanTraceForm_eq_zero {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra} (hX : X ∈ h)
    (hzero : ∀ Y ∈ h, R.lieAlgebraTraceForm X Y = 0) : X = 0 := by
  let : h.IsCartanSubalgebra := hh
  have hroot :
      LieModule.genWeightSpace R.lieAlgebra (0 : h → ℝ) = h.toLieSubmodule :=
    LieAlgebra.rootSpace_zero_eq ℝ R.lieAlgebra h
  have hfit := LieModule.isCompl_genWeightSpace_zero_posFittingComp ℝ h R.lieAlgebra
  rw [hroot, ← LieSubmodule.isCompl_toSubmodule] at hfit
  have hsup : h.toSubmodule ⊔
      (LieModule.posFittingComp ℝ h R.lieAlgebra).toSubmodule = ⊤ := hfit.sup_eq_top
  have horth (Y : R.lieAlgebra) (hY : Y ∈ LieModule.posFittingComp ℝ h R.lieAlgebra) :
      R.lieAlgebraTraceForm X Y = 0 :=
    LieModule.eq_zero_of_mem_genWeightSpace_mem_posFitting ℝ h R.lieAlgebra
      (fun Z U V => R.lieAlgebraTraceForm_skew Z U V)
      (by rw [hroot]; exact hX) hY
  apply R.eq_zero_of_lieAlgebraTraceForm_eq_zero
  intro Y
  have hY : Y ∈ h.toSubmodule ⊔ (LieModule.posFittingComp ℝ h R.lieAlgebra).toSubmodule := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp hY
  rw [map_add, hzero U hU, horth V hV, add_zero]

/-- Every Cartan subalgebra of a linear real reductive group is abelian. -/
theorem isLieAbelian_of_isCartanSubalgebra {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) : IsLieAbelian h := by
  let : h.IsCartanSubalgebra := hh
  let f := R.leftRegularRepresentation.comp h.incl
  let : LieRingModule h A := LieRingModule.compLieHom A f
  let : LieModule ℝ h A := LieModule.compLieHom A f
  apply LieModule.isLieAbelian_of_ker_traceForm_eq_bot ℝ h A
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply R.eq_zero_of_cartanTraceForm_eq_zero hh X.property
  intro Y hY
  have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hX) (⟨Y, hY⟩ : h)
  exact he

/-- The elements of a Cartan subalgebra commute in the ambient associative algebra. -/
theorem commute_of_mem_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X Y : R.lieAlgebra} (hX : X ∈ h) (hY : Y ∈ h) :
    Commute (X : A) (Y : A) := by
  let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh
  have hb : (X : A) * Y - (Y : A) * X = 0 :=
    congrArg (fun Z : h => ((Z : R.lieAlgebra) : A)) (trivial_lie_zero h h ⟨X, hX⟩ ⟨Y, hY⟩)
  exact sub_eq_zero.mp hb

/-- A Cartan subalgebra has no nonzero elements nilpotent in the ambient algebra. -/
theorem eq_zero_of_isNilpotent_mem_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra} (hX : X ∈ h)
    (hn : IsNilpotent (X : A)) : X = 0 := by
  apply R.eq_zero_of_cartanTraceForm_eq_zero hh hX
  intro Y hY
  have hnil := (R.commute_of_mem_cartan hh hX hY).isNilpotent_mul_right hn
  rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
    ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr hnil))

end Langlands.RealReductive.RealReductiveGroup
