import Langlands.Endoscopy.Weighted.RootOrbitUnits
import Langlands.Endoscopy.Principal.TorusComplex
import Langlands.ClassFieldTheory.Local.Galois

/-! # Local reciprocity for an induced root torus -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open LocalClassField Principal RootOrbitUnits

variable {F Ω : Type} {W : Type*} [Field F] [Field Ω] [Algebra F Ω] [Group W]

/-- Complex dual of a restriction of scalars, with the permutation action
through `p`. -/
def RootParameter (_p : W →* Gal(Ω/F)) (L : Type) [Field L] [Algebra F L] := (L →ₐ[F] Ω) → ℂˣ

namespace RootParameter
variable {L : Type} [Field L] [Algebra F L] {p : W →* Gal(Ω/F)}

instance : CommGroup (RootParameter p L) := inferInstanceAs (CommGroup ((L →ₐ[F] Ω) → ℂˣ))
instance : TopologicalSpace (RootParameter p L) :=
  inferInstanceAs (TopologicalSpace ((L →ₐ[F] Ω) → ℂˣ))

def axis : RootParameter p L ≃* ((L →ₐ[F] Ω) → ℂˣ) := MulEquiv.refl _

@[ext] theorem ext {x y : RootParameter p L} (h : ∀ j, axis x j = axis y j) : x = y :=
  axis.injective (funext h)

variable (p)

def back (w : W) (j : L →ₐ[F] Ω) := (p w).symm.toAlgHom.comp j

@[simp] theorem back_one (j : L →ₐ[F] Ω) : back p 1 j = j := by rw [back, map_one]; rfl

theorem back_mul (v w : W) (j : L →ₐ[F] Ω) : back p (v * w) j = back p w (back p v j) := by
  rw [back, map_mul]; rfl

instance : MulDistribMulAction W (RootParameter p L) where
  smul w x := axis.symm fun j => axis x (back p w j)
  one_smul x := ext fun j => congrArg (axis x) (back_one p j)
  mul_smul v w x := ext fun j => congrArg (axis x) (back_mul p v w j)
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

variable {p}

theorem axis_smul (w : W) (x : RootParameter p L) (j : L →ₐ[F] Ω) :
    axis (w • x) j = axis x (back p w j) := rfl

theorem continuous_axis (j : L →ₐ[F] Ω) : Continuous (fun x : RootParameter p L => axis x j) :=
  continuous_apply j

variable (p) (j : L →ₐ[F] Ω)

/-- Weil subgroup belonging to the chosen embedding. -/
def stabilizer : Subgroup W where
  carrier := {w | back p w j = j}
  one_mem' := back_one p j
  mul_mem' {v w} hv hw := (back_mul p v w j).trans ((congrArg (back p w) hv).trans hw)
  inv_mem' {v} hv := by
    change back p v j = j at hv
    have he := back_mul p v v⁻¹ j
    rwa [mul_inv_cancel, back_one, hv, eq_comm] at he

variable [TopologicalSpace W] [IsTopologicalGroup W]

abbrev complexOf (L : Type) [Field L] [Algebra F L] :=
  TorusComplex.parameters (MulDistribMulAction.toMulAut W (RootParameter p L))

variable {p} {z : (W → RootParameter p L) × PUnit.{1}}

/-- Shapiro restriction on cocycles. -/
def restrict (hz : (complexOf p L).IsCycle z) : stabilizer p j →ₜ* ℂˣ where
  toFun v := axis (z.1 v.val) j
  map_one' := by
    have he := hz.2.1 1 1
    rw [one_mul, map_one, MulAut.one_apply, eq_comm, mul_eq_left] at he
    change axis (z.1 1) j = 1
    rw [he, map_one]; rfl
  map_mul' v w := by
    change axis (z.1 (v.val * w.val)) j = _
    rw [hz.2.1, map_mul, Pi.mul_apply]
    exact congrArg (axis (z.1 v.val) j * ·) (congrArg (axis (z.1 w.val)) v.property)
  continuous_toFun := (continuous_axis j).comp ((show Continuous z.1 from hz.1).comp continuous_subtype_val)

variable (ρ : Lˣ →* TopologicalAbelianization (stabilizer p j))

/-- Value on the Artin image in the abelianization of the stabilizer. -/
def value (a : Lˣ) (y : (W → RootParameter p L) × PUnit.{1}) : ℂˣ :=
  if h : (complexOf p L).IsCycle y then abelianizationLift (restrict j h) (ρ a) else 1

theorem value_eq (hz : (complexOf p L).IsCycle z) (a : Lˣ) (v : stabilizer p j)
    (hv : abelianizationProjection _ v = ρ a) :
    value j ρ a z = axis (z.1 v.val) j := by
  rw [value, dite_eq_left hz, ← hv]; rfl

theorem value_restrict (hz : (complexOf p L).IsCycle z) (a : Lˣ) :
    value j ρ a z = abelianizationLift (restrict j hz) (ρ a) := by
  rw [value, dite_eq_left hz]

theorem value_mul (hz : (complexOf p L).IsCycle z) (a b : Lˣ) :
    value j ρ (a * b) z = value j ρ a z * value j ρ b z := by
  simp only [value, dite_eq_left hz, map_mul]

theorem value_mul_right (a : Lˣ) {z' : (W → RootParameter p L) × PUnit.{1}}
    (hz : (complexOf p L).IsCycle z) (hz' : (complexOf p L).IsCycle z')
    (hm : (complexOf p L).IsCycle (z * z')) :
    value j ρ a (z * z') = value j ρ a z * value j ρ a z' := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective _ (ρ a)
  rw [value_eq j ρ hm a v hv, value_eq j ρ hz a v hv, value_eq j ρ hz' a v hv]
  rfl

theorem value_boundary (a : Lˣ) (b : RootParameter p L) (hz : (complexOf p L).IsCycle z)
    (hm : (complexOf p L).IsCycle (z * (complexOf p L).boundary b)) :
    value j ρ a (z * (complexOf p L).boundary b) = value j ρ a z := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective _ (ρ a)
  rw [value_eq j ρ hm a v hv, value_eq j ρ hz a v hv]
  change axis (z.1 v.val) j * ((axis b j)⁻¹ * axis b (back p v.val j)) = _
  rw [show back p v.val j = j from v.property, inv_mul_cancel, mul_one]

section Points
variable [Algebra L Ω] [IsScalarTower F L Ω] [Normal F Ω] [IsGalois L Ω]

abbrev pointsOf (F L Ω : Type) [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω] :=
  TorusComplex.points (MulDistribMulAction.toMulAut Gal(Ω/F) (RootOrbitUnits F L Ω))

def extract (x : RootOrbitUnits F L Ω) : Lˣ := Function.invFun (diagonal F Ω) x

omit [Normal F Ω] [IsGalois L Ω] in
theorem extract_diagonal (a : Lˣ) : extract (diagonal F Ω a) = a :=
  Function.leftInverse_invFun (diagonal_injective (L := L) (F := F) (Ω := Ω)) a

theorem fixed (x : (Gal(Ω/F) → PUnit.{1}) × RootOrbitUnits F L Ω)
    (hx : (pointsOf F L Ω).IsCycle x) : ∃ a, diagonal F Ω a = x.2 := by
  apply exists_diagonal
  intro σ
  exact (inv_mul_eq_one.mp (hx.2.2 σ).symm).symm

/-- Ordinary torus pairing on the induced row, relative to the given reciprocity map. -/
def pairing : TorusComplex.Pairing (pointsOf F L Ω) (complexOf p L) where
  pair x y := value j ρ (extract x.2) y
  mul_left x x' _ hx hx' _ hz := by
    obtain ⟨a, ha⟩ := fixed x hx
    obtain ⟨b, hb⟩ := fixed x' hx'
    rw [Prod.snd_mul, ← ha, ← hb, ← map_mul, extract_diagonal, extract_diagonal,
      extract_diagonal, value_mul j ρ hz]
  mul_right _ _ _ _ hy hy' hm := value_mul_right j ρ _ hy hy' hm
  change_left x _ u _ _ _ := by
    change value j ρ (extract (x.2 * 1)) _ = _
    rw [mul_one]
  change_right _ _ u _ hy hm := value_boundary j ρ _ u hy hm

theorem pair_diagonal (a : Lˣ) :
    (pairing j ρ).pair (1, diagonal F Ω a) z = value j ρ a z := by
  change value j ρ (extract (diagonal F Ω a)) z = _
  rw [extract_diagonal]

end Points
end RootParameter
end Langlands.Endoscopy.Weighted
