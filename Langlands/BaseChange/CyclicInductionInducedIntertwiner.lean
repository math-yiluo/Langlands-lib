import Langlands.BaseChange.KappaLift
import Langlands.Representation.Classification.CuspidalProductContragredient
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.AllField.Representation.Induction.BlockFactors
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.LocallyProfiniteProof

/-!
# The induced `κ`-intertwiner of a normalized product induction

For a character `κ` of `Fˣ` and representations `π₁, …, π_r` of the diagonal blocks
`GL_{n_i}(F)` with operators `A_i` satisfying `π_i(g) A_i = κ(det g) A_i π_i(g)`
(`IsKappaIntertwiner`), the operator

`A(f)(g) = κ(det g) · (A₁ ⊗ ⋯ ⊗ A_r)(f(g))`

on the normalized product induction `i(π₁, …, π_r)` satisfies the same relation for the induced
representation (Henniart–Lemaire 2010, 3.4–3.5). The module also defines the block shape
`scaledBlockShape B d` of `GL_{md}` with the block sizes of `B` multiplied by `d`. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear

universe u uV

section Shape

/-- The block shape of `GL_{md}` whose blocks have the sizes `d · m_i` of the blocks of a shape
`B` of `GL_m`, in the same order. -/
abbrev scaledBlockShape {m : ℕ} (B : BlockShape m) (d : ℕ) (hd : 0 < d) : BlockShape (m * d) where
  length := B.length
  size i := B.size i * d
  positive i := Nat.mul_pos (B.positive i) hd
  sum_eq := by rw [← Finset.sum_mul, B.sum_eq]

end Shape

section Determinant

end Determinant

section Tensor

variable {F : Type u} [Field F] {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The tensor product `A₁ ⊗ ⋯ ⊗ A_r` of operators on the block spaces. -/
def leviTensorOperator (A : ∀ i, Module.End ℂ (V i)) : Module.End ℂ (PiTensorProduct ℂ V) :=
  PiTensorProduct.map A

@[simp]
theorem leviTensorOperator_tprod (A : ∀ i, Module.End ℂ (V i)) (v : ∀ i, V i) :
    leviTensorOperator B A (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => A i (v i)) :=
  PiTensorProduct.map_tprod _ _

/-- For `κ`-intertwiners `A_i`, the tensor product intertwines the Levi representation with
its twist by `κ(det l₁) ⋯ κ(det l_r)`. -/
theorem blockTensor_leviTensorOperator (κ : Fˣ →* Circle)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i)) (l : B.Levi F)
    (w : PiTensorProduct ℂ V) :
    B.blockTensor π l (leviTensorOperator B A w) =
      (∏ i, ((Circle.toUnits (κ (determinant (l i))) : ℂˣ) : ℂ)) •
        leviTensorOperator B A (B.blockTensor π l w) := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul, leviTensorOperator_tprod, BlockShape.blockTensor_tprod]
    have hv : (fun i => π i (l i) (A i (v i))) =
        fun i => ((Circle.toUnits (κ (determinant (l i))) : ℂˣ) : ℂ) • A i (π i (l i) (v i)) := by
      funext i
      exact LinearMap.congr_fun ((hA i).2 (l i)) (v i)
    rw [hv, MultilinearMap.map_smul_univ, smul_comm]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]

end Tensor

section Induced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- `κ ∘ det` on `GL_n(F)` with values in `ℂˣ`. -/
def kappaDeterminantCharacter (κ : Fˣ →* Circle) (n : ℕ) : GeneralLinear n F →* ℂˣ :=
  (Circle.toUnits.comp κ).comp determinant

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem coe_kappaDeterminantCharacter (κ : Fˣ →* Circle) {n : ℕ} (g : GeneralLinear n F) :
    ((kappaDeterminantCharacter κ n g : ℂˣ) : ℂ) = ((κ (determinant g) : Circle) : ℂ) :=
  rfl

/-- A continuous `Circle`-valued character of the units of a nonarchimedean local field is
locally constant. -/
theorem isLocallyConstant_circleCharacter (κ : Fˣ →* Circle) (hκ : Continuous κ) :
    IsLocallyConstant (fun z : Fˣ => ((Circle.toUnits.comp κ z : ℂˣ) : ℂ)) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  have hχ : Continuous (fun z : Fˣ => ((Circle.toUnits.comp κ z : ℂˣ) : ℂ)) :=
    continuous_subtype_val.comp hκ
  exact RankinSelberg.isLocallyConstant_of_continuous_complex_character (Circle.toUnits.comp κ)
    (Units.isEmbedding_val₀.continuous_iff.mpr hχ)

/-- The kernel of `κ ∘ det` on `GL_n(F)`, open for a continuous `κ`. -/
def kappaDeterminantKernel (κ : Fˣ →* Circle) (hκ : Continuous κ) (n : ℕ) :
    OpenSubgroup (GeneralLinear n F) where
  toSubgroup := (kappaDeterminantCharacter κ n).ker
  isOpen' := by
    have hlc := (isLocallyConstant_circleCharacter κ hκ).comp_continuous
      (Matrix.GeneralLinearGroup.continuous_det (n := Fin n) (R := F))
    have h := hlc.isOpen_fiber (1 : ℂ)
    convert h using 1
    ext g
    change kappaDeterminantCharacter κ n g = 1 ↔
      ((kappaDeterminantCharacter κ n g : ℂˣ) : ℂ) = 1
    exact Units.val_eq_one.symm

variable {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The function `g ↦ κ(det g) · (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` of a smooth induced function `f`, as a
smooth induced function. -/
def inducedKappaFunction (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))
    (f : Induction.SmoothFunctions (B.parabolic F)
      (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
        ((B.blockTensor π).comp (B.leviProjection F)))) :
    Induction.SmoothFunctions (B.parabolic F)
      (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
        ((B.blockTensor π).comp (B.leviProjection F))) :=
  Induction.smoothFunctionOf (B.parabolic F) _
    (fun x => ((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
      leviTensorOperator B A (Induction.eval (B.parabolic F) _ f x))
    (fun p x => by
      have hcov : Induction.eval (B.parabolic F)
          (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
            ((B.blockTensor π).comp (B.leviProjection F))) f ((p : GeneralLinear n F) * x) =
          ((LocalFieldData.ofInstances F).parabolicHalfModulus B p : ℂ) •
            B.blockTensor π (B.leviProjection F p)
              (Induction.eval (B.parabolic F) _ f x) := f.1.2 p x
      have hdet : ∏ i, ((Circle.toUnits (κ (determinant (B.leviProjection F p i))) : ℂˣ) : ℂ) =
          ((kappaDeterminantCharacter κ n (p : GeneralLinear n F) : ℂˣ) : ℂ) := by
        rw [← Units.coe_prod, ← map_prod, ← map_prod, ← Langlands.Classification.CuspidalProductContragredient.determinant_parabolic B p]
        rfl
      change ((kappaDeterminantCharacter κ n ((p : GeneralLinear n F) * x) : ℂˣ) : ℂ) •
          leviTensorOperator B A
            (Induction.eval (B.parabolic F) _ f ((p : GeneralLinear n F) * x)) =
        ((LocalFieldData.ofInstances F).parabolicHalfModulus B p : ℂ) •
          B.blockTensor π (B.leviProjection F p)
            (((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
              leviTensorOperator B A (Induction.eval (B.parabolic F) _ f x))
      rw [hcov, LinearMap.map_smul, LinearMap.map_smul, blockTensor_leviTensorOperator B κ π A hA,
        hdet, map_mul, Units.val_mul]
      simp only [smul_smul]
      congr 1
      ring)
    ((Induction.exists_openSubgroup_eval_mul (B.parabolic F) _ f).choose ⊓
      kappaDeterminantKernel κ hκ n)
    (fun k x => by
      have hk1 : (k : GeneralLinear n F) ∈
          (Induction.exists_openSubgroup_eval_mul (B.parabolic F) _ f).choose :=
        (Subgroup.mem_inf.mp k.2).1
      have hk2 : kappaDeterminantCharacter κ n (k : GeneralLinear n F) = 1 :=
        (Subgroup.mem_inf.mp k.2).2
      change ((kappaDeterminantCharacter κ n (x * (k : GeneralLinear n F)) : ℂˣ) : ℂ) •
          leviTensorOperator B A
            (Induction.eval (B.parabolic F) _ f (x * (k : GeneralLinear n F))) =
        ((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
          leviTensorOperator B A (Induction.eval (B.parabolic F) _ f x)
      rw [(Induction.exists_openSubgroup_eval_mul (B.parabolic F) _ f).choose_spec ⟨_, hk1⟩ x,
        map_mul, hk2, mul_one])

/-- Henniart–Lemaire's operator on the normalized product induction `i(π₁, …, π_r)` attached to
`κ`-intertwiners `A_i` of the blocks: `A(f)(g) = κ(det g) · (A₁ ⊗ ⋯ ⊗ A_r)(f(g))`. -/
def inducedKappaIntertwiner (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i)) :
    Module.End ℂ (Induction.SmoothFunctions (B.parabolic F)
      (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
        ((B.blockTensor π).comp (B.leviProjection F)))) where
  toFun := inducedKappaFunction B κ hκ π A hA
  map_add' f g := Subtype.ext (Subtype.ext (funext fun x => by
    change ((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
        leviTensorOperator B A (Induction.eval (B.parabolic F) _ (f + g) x) =
      ((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
          leviTensorOperator B A (Induction.eval (B.parabolic F) _ f x) +
        ((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
          leviTensorOperator B A (Induction.eval (B.parabolic F) _ g x)
    rw [← smul_add, ← map_add]
    rfl))
  map_smul' c f := Subtype.ext (Subtype.ext (funext fun x => by
    change ((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
        leviTensorOperator B A (c • Induction.eval (B.parabolic F) _ f x) =
      c • (((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
        leviTensorOperator B A (Induction.eval (B.parabolic F) _ f x))
    rw [LinearMap.map_smul, smul_comm]))

/-- The defining formula `A(f)(g) = κ(det g) · (A₁ ⊗ ⋯ ⊗ A_r)(f(g))`. -/
theorem eval_inducedKappaIntertwiner (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))
    (f : Induction.SmoothFunctions (B.parabolic F)
      (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
        ((B.blockTensor π).comp (B.leviProjection F)))) (x : GeneralLinear n F) :
    Induction.eval (B.parabolic F) _ (inducedKappaIntertwiner B κ hκ π A hA f) x =
      ((κ (determinant x) : Circle) : ℂ) •
        leviTensorOperator B A (Induction.eval (B.parabolic F) _ f x) :=
  rfl

/-- The induced operator satisfies `i(π)(g) A = κ(det g) A i(π)(g)`, the intertwining relation
of `IsKappaIntertwiner`. -/
theorem inducedKappaIntertwiner_comp (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))
    (g : GeneralLinear n F) :
    (LocalFieldData.ofInstances F).normalizedProductInduced B π g ∘ₗ
        inducedKappaIntertwiner B κ hκ π A hA =
      ((κ (determinant g) : Circle) : ℂ) •
        (inducedKappaIntertwiner B κ hκ π A hA ∘ₗ
          (LocalFieldData.ofInstances F).normalizedProductInduced B π g) := by
  ext f x
  change ((kappaDeterminantCharacter κ n (x * g) : ℂˣ) : ℂ) •
      leviTensorOperator B A (Induction.eval (B.parabolic F) _ f (x * g)) =
    ((kappaDeterminantCharacter κ n g : ℂˣ) : ℂ) • (((kappaDeterminantCharacter κ n x : ℂˣ) : ℂ) •
      leviTensorOperator B A (Induction.eval (B.parabolic F) _ f (x * g)))
  rw [smul_smul, map_mul, Units.val_mul, mul_comm]

end Induced

end Langlands.BaseChange
