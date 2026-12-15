import Langlands.Endoscopy.Nonstandard.LatticeCoefficient
import Mathlib.Tactic.NormNum

/-! # A split rank-one test of the nonstandard coefficient -/

noncomputable section

namespace Langlands.Endoscopy.Nonstandard

private theorem scalar_lines {V : Type*} [AddCommGroup V] [Module ℚ V] (q : ℚˣ) (s : Set V) :
    CarriesLines (LinearEquiv.smulOfUnit q) s s := by
  unfold CarriesLines
  apply Set.image_congr
  exact fun x _ => Submodule.span_singleton_smul_eq q.isUnit x

/-- The transpose of a scalar is the same scalar. -/
def Isogeny.homothety (D : BasedDatum) (q : ℚˣ) : Isogeny D D where
  pull := LinearEquiv.smulOfUnit q
  push := LinearEquiv.smulOfUnit q
  transpose x y := by
    change D.pairing ((q : ℚ) • x) y = D.pairing x ((q : ℚ) • y)
    rw [map_smul, LinearMap.smul_apply, map_smul]
  roots := scalar_lines q _
  simpleRoots := scalar_lines q _
  coroots := scalar_lines q _
  simpleCoroots := scalar_lines q _

namespace AOne

/-- The simply connected root datum of type A₁. -/
def datum : RootDatum Bool ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := by
    apply LinearMap.IsPerfPair.of_bijective
    convert (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm.bijective using 1
    funext x
    ext
    simp [mul_comm]
  root := ⟨fun i => if i then 2 else -2, by decide⟩
  coroot := ⟨fun i => if i then 1 else -1, by decide⟩
  root_coroot_two := by decide
  reflectionPerm := fun _ => Equiv.swap true false
  reflectionPerm_root := by decide
  reflectionPerm_coroot := by decide

private theorem in_base (f : Bool ↪ ℤ) (h : f false = -f true) (i : Bool) :
    f i ∈ AddSubmonoid.closure (f '' (↑({true} : Finset Bool) : Set Bool)) ∨
    -f i ∈ AddSubmonoid.closure (f '' (↑({true} : Finset Bool) : Set Bool)) := by
  have hm : f true ∈ AddSubmonoid.closure (f '' (↑({true} : Finset Bool) : Set Bool)) :=
    AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
  cases i
  · exact Or.inr (by rw [h, neg_neg]; exact hm)
  · exact Or.inl hm

def based : BasedDatum where
  I := Bool
  X := ℤ
  Y := ℤ
  datum := datum
  reduced := ⟨by intro i j _; cases i <;> cases j <;> decide⟩
  base := {
    support := {true}
    linearIndepOn_root := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; decide
    linearIndepOn_coroot := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; decide
    root_mem_or_neg_mem := in_base _ (by decide)
    coroot_mem_or_neg_mem := in_base _ (by decide) }

/-- The trivial monodromy action for any self-isogeny of these data. -/
def action (ψ : Isogeny based based) : CommonAction ψ Unit where
  first := 1
  second := 1
  compat _ := by
    change Isogeny.ActsTogether ψ 1 1
    unfold Isogeny.ActsTogether
    have hx : (1 : based.datum.Aut).weightEquiv = 1 := by ext; rfl
    have hy : (1 : based.datum.Aut).coweightEquiv = 1 := by ext; rfl
    rw [hx, hy, show (1 : based.Y ≃ₗ[ℤ] based.Y).symm = 1 from rfl]
    simp

private theorem empty_levi (ρ : Unit →* based.datum.Aut) : IsLevi based ρ ∅ := by
  refine ⟨⟨(1 : ℤ), ?_⟩, fun _ => Set.image_empty _⟩
  ext i
  change False ↔ datum.toLinearMap (datum.root i) 1 = 0
  cases i <;> decide

/-- The torus has no roots, so the denominator tests the zero lattice. -/
def torus (ψ : Isogeny based based) : LeviPair (action ψ) where
  first := ∅
  second := ∅
  levi₁ := empty_levi _
  levi₂ := empty_levi _
  roots := by simp [CarriesLines, BasedDatum.roots]
  coroots := by simp [CarriesLines, BasedDatum.coroots]

def value (ψ : Isogeny based based) : ℚ := (action ψ).coefficient (torus ψ)

/-- The last pair of lattices is not nested. -/
def CoefficientStatement : Prop :=
  value (Isogeny.refl based) = 1 ∧
  value (Isogeny.homothety based (Units.mk0 2 (by norm_num))) = 2 ∧
  value (Isogeny.homothety based (Units.mk0 (2 / 3) (by norm_num))) = 2 / 3

end AOne
end Langlands.Endoscopy.Nonstandard
