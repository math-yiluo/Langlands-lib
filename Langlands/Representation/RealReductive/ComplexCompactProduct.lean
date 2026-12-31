import Langlands.Representation.RealReductive.CompatibleComplexStructure
import Langlands.Representation.RealReductive.CompactLieTraceCasimir
import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer

/-! # The compact product decomposition of the complexified real Lie algebra -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup.CompatibleComplexStructure
open scoped TensorProduct
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (C : R.CompatibleComplexStructure)

local notation "L" => R.complexLieAlgebra
local notation "Q" => R.kAlgebra

/-- The complex-linear involution `iJ` interchanging the two Cartan eigenspaces. -/
def swap : Module.End ℂ L := Complex.I • C.J.baseChange ℂ

theorem swap_tmul (a : ℂ) (X : R.lieAlgebra) :
    C.swap (a ⊗ₜ[ℝ] X) = Complex.I • (a ⊗ₜ[ℝ] C.J X) := rfl

theorem swap_swap (X : L) : C.swap (C.swap X) = X := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    rw [C.swap_tmul, map_smul, C.swap_tmul, C.sq, TensorProduct.tmul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  | add X Y hX hY => rw [map_add, map_add, hX, hY]

theorem swap_lie (X Y : L) : ⁅C.swap X,Y⁆ = C.swap ⁅X,Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    induction Y using TensorProduct.inductionOn with
    | tmul b Y =>
      rw [C.swap_tmul, smul_lie (R := ℂ) Complex.I (a ⊗ₜ[ℝ] C.J X : L) (b ⊗ₜ[ℝ] Y : L),
        LieAlgebra.ExtendScalars.bracket_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, C.swap_tmul, C.bracket]
    | add Y Z hY hZ =>
      rw [lie_add (C.swap (a ⊗ₜ[ℝ] X)) (Y : L) Z, lie_add (a ⊗ₜ[ℝ] X : L) (Y : L) Z,
        map_add, hY, hZ]
  | add X Z hX hZ => rw [map_add, add_lie, add_lie, map_add, hX, hZ]

theorem lie_swap (X Y : L) : ⁅X,C.swap Y⁆ = C.swap ⁅X,Y⁆ := by
  rw [← lie_skew, C.swap_lie, ← lie_skew X, map_neg]

theorem cartan_swap (X : L) :
    R.complexLieCartan (C.swap X) = -C.swap (R.complexLieCartan X) := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    have he : R.lieCartan (C.J X) = -C.J (R.lieCartan X) := by
      simp [lieCartan, C.dagger]
    rw [C.swap_tmul, map_smul, complexLieCartan_tmul, he, TensorProduct.tmul_neg,
      smul_neg, complexLieCartan_tmul, C.swap_tmul]
  | add X Y hX hY => rw [map_add, map_add, hX, hY, map_add, map_add, neg_add]

theorem conj_swap (X : L) :
    R.complexLieConj (C.swap X) = -C.swap (R.complexLieConj X) := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    rw [C.swap_tmul, complexLieConj_smul, Complex.conj_I, neg_smul,
      complexLieConj_tmul, complexLieConj_tmul, C.swap_tmul]
  | add X Y hX hY => rw [map_add, map_add, hX, hY, map_add, map_add, neg_add]

private theorem join_lie {V : Type*} [LieRing V] [LieAlgebra ℂ V] (s : Module.End ℂ V)
    (hl : ∀ x y : V, ⁅s x,y⁆ = s ⁅x,y⁆) (hr : ∀ x y : V, ⁅x,s y⁆ = s ⁅x,y⁆)
    (hs : ∀ x, s (s x) = x) (x y z t : V) :
    (2 : ℂ)⁻¹ • (⁅x,z⁆ + ⁅y,t⁆ + s (⁅x,z⁆ - ⁅y,t⁆)) =
      ⁅(2 : ℂ)⁻¹ • (x + y + s (x - y)), (2 : ℂ)⁻¹ • (z + t + s (z - t))⁆ := by
  rw [smul_lie, lie_smul]
  simp only [add_lie, lie_add, sub_lie, lie_sub, map_sub]
  simp only [hl, hr, hs]
  module

private def join : (Q × Q) →ₗ⁅ℂ⁆ L where
  toFun p := (2 : ℂ)⁻¹ • (p.1.val + p.2.val + C.swap (p.1.val - p.2.val))
  map_add' p q := by
    change (2 : ℂ)⁻¹ • (p.1.val + q.1.val + (p.2.val + q.2.val) +
      C.swap (p.1.val + q.1.val - (p.2.val + q.2.val))) = _
    simp only [map_sub, map_add]
    module
  map_smul' t p := by
    change (2 : ℂ)⁻¹ • (t • p.1.val + t • p.2.val + C.swap (t • p.1.val - t • p.2.val)) =
      t • ((2 : ℂ)⁻¹ • (p.1.val + p.2.val + C.swap (p.1.val - p.2.val)))
    simp only [map_sub, map_smul]
    module
  map_lie' := fun {p q} => join_lie C.swap C.swap_lie C.lie_swap C.swap_swap
    p.1.val p.2.val q.1.val q.2.val

private theorem join_diag (x : Q) : C.join (x,x) = x.val := by
  change (2 : ℂ)⁻¹ • (x.val + x.val + C.swap (x.val - x.val)) = _
  rw [sub_self, map_zero]
  module

private theorem join_anti (x : Q) : C.join (x,-x) = C.swap x.val := by
  change (2 : ℂ)⁻¹ • (x.val + -x.val + C.swap (x.val - -x.val)) = _
  rw [sub_neg_eq_add, map_add]
  module

private theorem join_bijective : Function.Bijective C.join := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    change (2 : ℂ)⁻¹ • (x.val + y.val + C.swap (x.val - y.val)) = 0 at h
    have he := (smul_eq_zero.mp h).resolve_left (by norm_num)
    have ht := congrArg R.complexLieCartan he
    rw [map_add, map_add, C.cartan_swap, map_sub, R.mem_kAlgebra_iff_complexLieCartan.mp x.2,
      R.mem_kAlgebra_iff_complexLieCartan.mp y.2, map_zero] at ht
    have hz : C.swap (x.val - y.val) = 0 := by
      linear_combination (norm := module) (1/2 : ℂ) • he - (1/2 : ℂ) • ht
    rw [hz,add_zero] at he
    have hz' : x.val - y.val = 0 := by rw [← C.swap_swap (x.val - y.val), hz, map_zero]
    apply Prod.ext
    · apply Subtype.ext
      change x.val = 0
      linear_combination (norm := module) (1/2 : ℂ) • he + (1/2 : ℂ) • hz'
    · apply Subtype.ext
      change y.val = 0
      linear_combination (norm := module) (1/2 : ℂ) • he - (1/2 : ℂ) • hz'
  · intro X
    let x : Q := ⟨X + R.complexLieCartan X, R.mem_kAlgebra_iff_complexLieCartan.mpr (by
      rw [map_add, R.complexLieCartan_involutive, add_comm])⟩
    let y : Q := ⟨C.swap (X - R.complexLieCartan X), R.mem_kAlgebra_iff_complexLieCartan.mpr (by
      rw [C.cartan_swap, map_sub, R.complexLieCartan_involutive, ← map_neg, neg_sub])⟩
    refine ⟨(2 : ℂ)⁻¹ • ((x,x) + (y,-y)), ?_⟩
    rw [map_smul, map_add, C.join_diag, C.join_anti]
    change (2 : ℂ)⁻¹ • (X + R.complexLieCartan X + C.swap (C.swap (X - R.complexLieCartan X))) = _
    rw [C.swap_swap]
    module

/-- Splitting the complexified real algebra as two copies of the complexified
compact algebra, with diagonal compact inclusion. -/
def productEquiv : L ≃ₗ⁅ℂ⁆ (Q × Q) := (LieEquiv.ofBijective C.join C.join_bijective).symm

theorem productEquiv_diag (x : Q) : C.productEquiv x.val = (x,x) :=
  C.productEquiv.symm.injective ((C.productEquiv.symm_apply_apply _).trans (C.join_diag x).symm)

theorem productEquiv_anti (x : Q) : C.productEquiv (C.swap x.val) = (x,-x) :=
  C.productEquiv.symm.injective ((C.productEquiv.symm_apply_apply _).trans (C.join_anti x).symm)

end Langlands.RealReductive.RealReductiveGroup.CompatibleComplexStructure
