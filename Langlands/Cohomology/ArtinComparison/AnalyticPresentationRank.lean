import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Langlands.Cohomology.ArtinComparison.PresentationPointwiseRank
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-! # Pointwise rank of presentations of free analytic sheaves of modules -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

variable (R : Over (Spec (.of ℂ)))

/-- The presheaf of all complex-valued functions on the complex points, with its pointwise ring
structures. -/
def complexFunctionPresheaf : (complexPoints R).Presheaf CommRingCat where
  obj W := CommRingCat.of (W.unop → ℂ)
  map i := CommRingCat.ofHom (RingHom.pi fun x => Pi.evalRingHom (fun _ => ℂ) (i.unop x))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of all complex-valued functions on the complex points. -/
def complexFunctionSheaf : (complexPoints R).Sheaf CommRingCat :=
  ⟨complexFunctionPresheaf R, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
    (TopCat.Presheaf.toTypes_isSheaf (complexPoints R) fun _ => ℂ)⟩

/-- The inclusion of the scalar holomorphic functions into all functions. -/
def complexHolomorphicToFunctions : complexHolomorphicSheaf R ⟶ complexFunctionSheaf R where
  hom :=
    { app := fun W => CommRingCat.ofHom (complexHolomorphicSections R W.unop).val.toRingHom
      naturality := fun _ _ _ => rfl }

/-- All complex-valued functions, as a sheaf of modules over the scalar holomorphic functions. -/
abbrev complexFunctionModule : SheafOfModules.{0} (complexHolomorphicRings R) :=
  analyticAlgebraModule (complexHolomorphicToFunctions R)

variable {R} (V : Opens (complexPoints R))

/-- Morphisms from the unit to the module of all functions on `V`, identified with the
functions on `V`. -/
def complexFunctionEval :
    (unit ((complexHolomorphicRings R).over V) ⟶ (complexFunctionModule R).over V) ≃+
      (V → ℂ) :=
  (unitHomAddEquiv (Over.mkIdTerminal (X := V)).op ((complexFunctionModule R).over V)).trans
    { toFun := fun f => f
      invFun := fun f => f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

/-- The holomorphic function on `V` by which an endomorphism of the unit module multiplies. -/
def holomorphicValue (e : End (unit ((complexHolomorphicRings R).over V))) : V → ℂ :=
  fun y => (show complexHolomorphicSections R V from
    e.asHom.val.app (op (Over.mk (𝟙 V))) (1 : ((complexHolomorphicRings R).over V).obj.obj
      (op (Over.mk (𝟙 V))))).1 y

theorem holomorphicValue_scalarEnd (a : complexHolomorphicSections R V) :
    holomorphicValue V (scalarEnd (Over.mkIdTerminal (X := V)).op a) = a.1 := by
  funext y
  change ((1 : complexHolomorphicSections R V) * a).1 y = a.1 y
  rw [one_mul]

theorem complexFunctionEval_comp (e : End (unit ((complexHolomorphicRings R).over V)))
    (s : unit ((complexHolomorphicRings R).over V) ⟶ (complexFunctionModule R).over V) :
    complexFunctionEval V (e.asHom ≫ s) = holomorphicValue V e * complexFunctionEval V s := by
  have h := unitHomAddEquiv_scalarEnd_comp (Over.mkIdTerminal (X := V)).op
    ((complexFunctionModule R).over V)
    (e.asHom.val.app (op (Over.mk (𝟙 V)))
      (1 : ((complexHolomorphicRings R).over V).obj.obj (op (Over.mk (𝟙 V))))) s
  rw [scalarEnd_app_one] at h
  change unitHomAddEquiv (Over.mkIdTerminal (X := V)).op ((complexFunctionModule R).over V)
    (e.asHom ≫ s) = _
  rw [h]
  rfl

/-- **Pointwise rank of a presentation of a free analytic module.** If the cokernel of the
morphism of free modules over the holomorphic functions on `V` with matrix `Φ` is free of rank
`d`, then at every point `y` of `V` the complex matrix of values of the entries of `Φ` has rank
`|I| - d`. -/
theorem rank_holomorphicValue_add_eq_card {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (Φ : Matrix I K (End (unit ((complexHolomorphicRings R).over V))))
    {M : SheafOfModules.{0} ((complexHolomorphicRings R).over V)} (q : free I ⟶ M)
    (hq : freeMat Φ ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hq)) {d : ℕ}
    (b : free (Fin d) ≅ M) (y : V) :
    (Matrix.of fun i k => holomorphicValue V (Φ i k) y).rank + d = Fintype.card I :=
  rank_add_eq_card_of_freeIso (complexFunctionEval V) (holomorphicValue V)
    (complexFunctionEval_comp V) Φ q hq hc b y

end Langlands.Cohomology.ArtinComparison
