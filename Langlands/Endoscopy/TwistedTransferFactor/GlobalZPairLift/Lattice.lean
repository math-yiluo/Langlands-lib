import Langlands.Endoscopy.TwistedTransferFactor.ZCentreExactProof
import Langlands.Endoscopy.TwistedTransferFactor.ZPairInduction
import Langlands.Cohomology.Tate.PGroupTateVanishingProof

/-! # The integral evaluation lattice of the normalized quotient -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

open CentreLattice InducedCentre Multiplicative Tate

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module
attribute [local instance] evaluationTopology points_group
local notation "R₀" => (IntegralScalar : Type)
local notation "Z" => Additive ℂˣ

variable (Γ M : Type) [Group Γ] [AddCommGroup M]
local notation "C" => Points M
local notation "Q" => normalized (Points M) Γ
local notation "H" => Additive Q →+ Z

local instance charMonoid : AddCommMonoid (H) := (inferInstance : AddCommGroup (H)).toAddCommMonoid
local instance charModule : Module ℤ (H) := AddCommGroup.toIntModule _

theorem points_t2 : T2Space (Points M) := by
  have e : Topology.IsEmbedding (fun (x : Points M) m => x (ofAdd m)) :=
    ⟨⟨rfl⟩, fun x y he => MonoidHom.ext fun m => congrFun he m.toAdd⟩
  exact e.t2Space

/-- Evaluate the coordinate indexed by `a` at the lattice point `m`. -/
def value (a : Γ) : M →+ (H) where
  toFun m := ((MonoidHom.eval (ofAdd m)).comp
    ((Pi.evalMonoidHom (fun _ : Γ => C) a).comp (Q).subtype)).toAdditive
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul.val a (ofAdd (0 : M))) = 0
    rw [ofAdd_zero, map_one]
    rfl
  map_add' := by
    intro m n
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul.val a (ofAdd (m + n))) = _
    rw [ofAdd_add, map_mul]
    rfl

variable [Fintype Γ]

private def combination : (Γ → M) →ₗ[ℤ] (H) :=
  (∑ a : Γ, (value Γ M a).comp (Pi.evalAddMonoidHom _ a)).toIntLinearMap

private theorem combination_apply (v : Γ → M) :
    combination Γ M v = ∑ a, value Γ M a (v a) := by
  simp [combination, AddMonoidHom.finsetSum_apply]

/-- All integral sums of coordinate evaluations. -/
def lattice : Submodule ℤ (H) := (combination Γ M).range

/-- Evaluation as a point of the character lattice. -/
def ev (a : Γ) : M →+ lattice Γ M :=
  (value Γ M a).codRestrict (lattice Γ M).toAddSubgroup (by
    classical
    intro m
    refine ⟨Pi.single a m, ?_⟩
    rw [combination_apply, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero]
    · simp)

theorem ev_apply (a : Γ) (m : M) (x : Q) :
    (ev Γ M a m).val (Additive.ofMul x) = Additive.ofMul (x.val a (ofAdd m)) := rfl

theorem continuous_lattice (d : lattice Γ M) : Continuous d.val := by
  obtain ⟨v, hv⟩ := d.property
  rw [← hv, combination_apply]
  change Continuous (fun x : Additive Q => (∑ a, value Γ M a (v a)) x)
  simp only [AddMonoidHom.finsetSum_apply]
  apply continuous_finsetSum
  intro a _
  have he : Continuous (fun x : C => x (ofAdd (v a))) :=
    (continuous_apply (v a)).comp (show Continuous (fun (χ : C) y => χ (ofAdd y)) from
      continuous_induced_dom)
  exact he.comp ((continuous_apply a).comp continuous_subtype_val)

private theorem point_root [Module.Free ℤ M] (n : ℤ) (hn : n ≠ 0) (x : C) :
    ∃ y : C, y ^ n = x := by
  let : DivisibleBy Z ℕ := Langlands.Topology.complexUnitsDivisibleByNat
  let : DivisibleBy Z ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let p := n • LinearMap.id (R := ℤ) (M := Z)
  have hs : Function.Surjective p := DivisibleBy.surjective_smul _ _ hn
  obtain ⟨y, hy⟩ := Module.projective_lifting_property p x.toAdditiveRight.toIntLinearMap hs
  refine ⟨y.toAddMonoidHom.toMultiplicativeLeft, MonoidHom.ext fun m => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hy m.toAdd)

omit [Fintype Γ] in
private theorem quotient_root [Module.Free ℤ M] (n : ℤ) (hn : n ≠ 0) (x : Additive Q) :
    ∃ y : Additive Q, n • y = x := by
  classical
  choose y hy using fun a => point_root M n hn (x.toMul.val a)
  let v : Γ → C := fun a => if a = 1 then 1 else y a
  have hv : v ∈ Q := show v 1 = 1 by simp [v]
  refine ⟨Additive.ofMul ⟨v, hv⟩, ?_⟩
  change (⟨v, hv⟩ : Q) ^ n = x.toMul
  apply Subtype.ext
  funext a
  change (v a) ^ n = x.toMul.val a
  by_cases ha : a = 1
  · subst a
    simp [v, show x.toMul.val 1 = 1 from x.toMul.property]
    exact one_zpow (α := C) n
  · simpa [v, ha] using hy a

/-- The quotient is divisible, so its additive character group is torsion free. -/
private theorem lattice_free [Module.Finite ℤ M] [Module.Free ℤ M] :
    Module.Free ℤ (lattice Γ M) := by
  have : Module.Finite ℤ (lattice Γ M) := Module.Finite.range (combination Γ M)
  have : Module.IsTorsionFree ℤ (lattice Γ M) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro n d hd
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := quotient_root Γ M n hn x
    change d.val (n • y) = 0
    rw [map_zsmul]
    exact DFunLike.congr_fun (congrArg (fun t : lattice Γ M => t.val) hd) y
  exact Module.free_of_finite_type_torsion_free'

local instance latticeModule : Module R₀ (lattice Γ M) := ULift.module

private theorem lift_basis (N : Type) [AddCommGroup N] [Module R₀ N]
    [Module.Finite ℤ N] [Module.Free ℤ N] : Module.Finite R₀ N ∧ Module.Free R₀ N := by
  classical
  let J := Module.Free.ChooseBasisIndex ℤ N
  let e := (Module.Free.chooseBasis ℤ N).equivFun
  let l : N →+ (J → R₀) :=
    { toFun := fun x j => ULift.up (e x j)
      map_zero' := by funext j; rw [map_zero]; rfl
      map_add' := by intro x y; funext j; rw [map_add, Pi.add_apply]; rfl }
  have hl : Function.Bijective l := by
    constructor
    · exact fun a b h => e.injective (funext fun j => congrArg ULift.down (congrFun h j))
    · intro x
      obtain ⟨a, ha⟩ := e.surjective (fun j => (x j).down)
      exact ⟨a, funext fun j => ULift.ext (congrFun ha j)⟩
  let u := LinearEquiv.ofBijective (PGroupVanishing.integralLinear
    (M := N) (N := J → R₀) l) (by exact hl)
  exact ⟨Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective,
    Module.Free.of_equiv u.symm⟩

/-- The scalar ring used for Tate cohomology is a lift of the integers. -/
theorem lattice_finite_free [Module.Finite ℤ M] [Module.Free ℤ M] :
    Module.Finite R₀ (lattice Γ M) ∧ Module.Free R₀ (lattice Γ M) := by
  classical
  have : Module.Finite ℤ (lattice Γ M) := Module.Finite.range (combination Γ M)
  have := lattice_free Γ M
  exact lift_basis _

variable {Γ M} {G : Type} [Group G] (q : G →* Γ) [MulDistribMulAction Γ (Points M)]
  (ha : ∀ γ : Γ, ∃ a : M ≃+ M, ∀ x : Points M,
    γ • x = x.comp a.toAddMonoidHom.toMultiplicative)

private def pre (g : G) : (H) →+ (H) :=
  letI := quotientAction q C
  { toFun := fun d => d.comp (MulDistribMulAction.toMonoidHom Q (g⁻¹)).toAdditive
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

include ha in
private theorem stable (g : G) (d : lattice Γ M) : pre (M := M) q g d.val ∈ lattice Γ M := by
  obtain ⟨v, hv⟩ := d.property
  rw [← hv, combination_apply, map_sum]
  apply Submodule.sum_mem
  intro b _
  obtain ⟨a, he⟩ := ha b
  have eq : pre q g (value Γ M b (v b)) =
      value Γ M (b * q g⁻¹) (v b) - value Γ M (1 * q g⁻¹) (a (v b)) := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul ((x.toMul.val (b * q g⁻¹) / (b • x.toMul.val (1 * q g⁻¹))) (ofAdd (v b))) = _
    rw [he]
    rfl
  rw [eq]
  apply Submodule.sub_mem
  · exact (ev Γ M (b * q g⁻¹) (v b)).property
  · exact (ev Γ M (1 * q g⁻¹) (a (v b))).property

/-- The contragredient of translation followed by normalization. -/
def evaluationRep : Rep R₀ G := by
  let := quotientAction q C
  let l (g : G) : lattice Γ M →+ lattice Γ M :=
    { toFun := fun d => ⟨pre q g d.val, stable q ha g d⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  refine Rep.of (X := lattice Γ M)
    { toFun := fun g => PGroupVanishing.integralLinear (M := lattice Γ M) (N := lattice Γ M) (l g)
      map_one' := ?_
      map_mul' := ?_ }
  · apply LinearMap.ext
    intro d
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change d.val (Additive.ofMul ((1 : G)⁻¹ • x.toMul)) = d.val x
    rw [inv_one, one_smul]
    rfl
  · intro g h
    apply LinearMap.ext
    intro d
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change d.val (Additive.ofMul ((g * h)⁻¹ • x.toMul)) =
      d.val (Additive.ofMul (h⁻¹ • g⁻¹ • x.toMul))
    rw [mul_inv_rev, mul_smul]

theorem evaluation_action (g : G) (d : lattice Γ M) (x : Q) :
    letI := quotientAction q C
    (show lattice Γ M from (evaluationRep q ha).ρ g d).val (Additive.ofMul x) =
      d.val (Additive.ofMul (g⁻¹ • x)) := rfl

end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
