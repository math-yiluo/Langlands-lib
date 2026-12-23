import Langlands.Endoscopy.MW.CenterQuotient
import Langlands.Endoscopy.Weighted.PairedWeightSpaces

/-! # The determinant on the real split quotient of a standard Levi -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Weighted
open scoped TensorProduct

variable {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] (M : StandardLevi H Γ)

namespace StandardLevi

abbrev rootAction := (basedAutomorphisms H.datum H.base).subtype.comp M.ρ

/-- The real split component of the standard Levi in a real cocharacter frame. -/
abbrev realSpace := fixedFlat (realFrame H) M.rootAction M.J

/-- The ambient split center, viewed inside the Levi space. -/
def globalSpace : Submodule ℝ M.realSpace :=
  (fixedFlat (realFrame H) M.rootAction H.simple).comap M.realSpace.subtype

/-- Evaluate at the chosen representative of an omitted simple root orbit. -/
def realValues : M.realSpace →ₗ[ℝ] (M.Orbits → ℝ) where
  toFun v o := realFrame H v.val (ratMap H.X (H.datum.root o.out.val))
  map_add' x y := by funext o; simp
  map_smul' c x := by funext o; simp

end StandardLevi

namespace LeviTwist
variable {M} (t : LeviTwist M)

/-- Action on cocharacters by precomposition with the inverse action on characters. -/
def rotate : Module.End ℝ M.realSpace := by
  let e := (t.θ⁻¹).val.weightEquiv.baseChange ℤ ℚ _ _
  let r : Module.End ℝ (RealCocharacters H) :=
    { toFun := fun v => v.comp e.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ((realFrame H).symm.toLinearMap.comp (r.comp (realFrame H).toLinearMap)).restrict ?_
  intro v hv
  change (realFrame H).symm (r (realFrame H v)) ∈ M.realSpace
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    have hs : t.θ.val.indexEquiv.symm i ∈ M.J := by
      rw [t.stable, Equiv.apply_symm_apply]
      exact hi
    change realFrame H v ((1 : ℚ) ⊗ₜ[ℤ]
      ((t.θ⁻¹).val.weightEquiv (H.datum.root i))) = 0
    rw [RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply]
    exact hv.1 _ ⟨_, hs, rfl⟩
  · intro γ x
    rw [LinearEquiv.apply_symm_apply]
    have h := congrArg (fun a : basedAutomorphisms H.datum H.base =>
      a.val.weightEquiv.baseChange ℤ ℚ _ _) (t.commute γ).inv_left.eq
    have mul (a b : basedAutomorphisms H.datum H.base) :
        (a * b).val.weightEquiv.baseChange ℤ ℚ _ _ =
          a.val.weightEquiv.baseChange ℤ ℚ _ _ * b.val.weightEquiv.baseChange ℤ ℚ _ _ := by
      rw [← LinearEquiv.baseChange_mul, Subgroup.coe_mul, RootPairing.Equiv.mul_eq_comp,
        RootPairing.Equiv.weightEquiv_comp_toLin, RootPairing.Equiv.weightEquiv_mul]
    rw [mul, mul] at h
    change realFrame H v (((t.θ⁻¹).val.weightEquiv.baseChange ℤ ℚ _ _ *
      (M.ρ γ).val.weightEquiv.baseChange ℤ ℚ _ _) x) = realFrame H v (e x)
    rw [h]
    exact hv.2 γ (e x)

/-- Sum of the twisted Levi split component and the ambient split component. -/
def removed : Submodule ℝ M.realSpace :=
  LinearMap.ker (LinearMap.id - t.rotate) ⊔ M.globalSpace

end LeviTwist

/-- MW I.3.3 (2) on the real split spaces of the based root datum. -/
def SplitQuotientStatement : Prop :=
  ∀ (H : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (M : StandardLevi H Γ) (t : LeviTwist M),
    Function.Surjective M.realValues ∧ LinearMap.ker M.realValues = M.globalSpace ∧
    (∀ v o, M.realValues (t.rotate v) o = M.realValues v (t.perm.symm o)) ∧
    ∃ d : Module.End ℝ (M.realSpace ⧸ t.removed),
      (∀ v, d (t.removed.mkQ v) = t.removed.mkQ (v - t.rotate v)) ∧
      (∃ e : (M.realSpace ⧸ t.removed) ≃ₗ[ℝ] ℝ ⊗[ℤ] LinearMap.range t.delta,
        ∀ x, e (d x) = (TorusIndex.moving t.delta).baseChange ℝ (e x)) ∧
      Function.Surjective t.comparison ∧ Finite t.comparison.ker ∧
      (Nat.card t.comparison.ker : ℝ) = |LinearMap.det d|

end Langlands.Endoscopy.MW
