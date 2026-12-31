import Langlands.Stabilization.Coefficient.Ordinary
import Langlands.Stabilization.Coefficient.ArthurDeterminantProof
import Langlands.Stabilization.Coefficient.AutomorphismsProof
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Endoscopy.Data.KottwitzAutProof
import Langlands.Endoscopy.Data.StandardOutKernelProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Langlands.Stabilization.Coefficient
open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic Multiplicative Representation
universe u

private theorem separate {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    (x y : X) (eq : ∀ f : Multiplicative X →* ℂˣ, f (ofAdd x) = f (ofAdd y)) : x = y := by
  let b := Module.Free.chooseBasis ℤ X
  apply b.ext_elem
  intro i
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  let f : Multiplicative X →* ℂˣ := {
    toFun a := z ^ (b.repr (toAdd a) i)
    map_one' := by simp
    map_mul' a c := by simp [zpow_add] }
  have h : (2 : ℂ) ^ (b.repr x i) = 2 ^ (b.repr y i) := by
    simpa [f, z] using congrArg Units.val (eq f)
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  exact Complex.ofReal_injective (by simpa using h)

private theorem neutral_order {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) : componentOrder (neutral U) = 1 := by
  have ht : IsPreconnected (neutral U : Set G) :=
    (isPreconnected_connectedComponent (x := (1 : U))).image U.subtype continuous_subtype_val.continuousOn
  have : PreconnectedSpace (neutral U) := isPreconnected_iff_preconnectedSpace.mp ht
  apply Subgroup.index_eq_one.mpr
  ext x
  change x ∈ connectedComponent (1 : neutral U) ↔ True
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact iff_of_true (Set.mem_univ _) trivial

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : MatrixLGroup W} {D : StandardEndoscopicDatum L}

private theorem ordinary_twist (A : GlobalData F D) : A.θ = 1 := by
  apply LinearEquiv.ext
  intro x
  have hs : Function.Surjective A.G.splitMap :=
    (Submodule.mkQ_surjective _).comp (Coinvariants.mk_surjective A.G.ρ)
  obtain ⟨m, rfl⟩ := hs x
  rw [A.descends]
  have : Module.Finite ℤ (Coinvariants A.G.ρ) := Coinvariants.instFinite A.G.ρ
  apply separate
  intro f
  obtain ⟨z, hz⟩ := A.G.eval.surjective (f.comp A.G.splitMap.toAddMonoidHom.toMultiplicative)
  obtain ⟨y, hy, h⟩ := A.twist z
  change y.val = 1 * z.val * 1⁻¹ at hy
  have hyz : y = z := Subtype.ext (by simpa using hy)
  specialize h m
  rw [hyz, hz] at h
  exact h.symm

theorem kottwitzLambda
    (A : GlobalData F D) (hL : L.IsReductiveModel) (hf : L.HasFiniteAction) :
    (∀ g, D.IsKottwitzAut g ↔ g ∈ D.aut) ∧ Nat.card D.Out = Nat.card D.AutModDual ∧
      kottwitzCoefficient A = A.G.tau * A.H.tau⁻¹ * (Nat.card D.AutModDual : ℚ)⁻¹ := by
  have hc := D.card_out_eq_of_outKernel_eq (standardOutKernel L D hL)
  refine ⟨kottwitzAut L D hL hf A.elliptic, hc, ?_⟩
  change A.G.tau * A.H.tau⁻¹ * (Nat.card D.Out : ℚ)⁻¹ = _
  rw [hc]

set_option maxHeartbeats 1600000 in
theorem arthurKottwitzCoefficient : ArthurKottwitzCoefficientStatement.{u} := by
  intro W _ _ F _ _ L D A hL hD
  have hθ := ordinary_twist A
  have hk : kappaG L.untwisted = neutral (fixedG L.untwisted) := by
    apply inf_eq_left.mpr
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    rintro y (rfl : y = L.untwisted.twist)
    exact (one_mul x).trans (mul_one x).symm
  have hc : componentOrder (kappaG L.untwisted) = 1 := hk ▸ neutral_order _
  obtain ⟨_, _, _, _, _, iff, hs⟩ := arthurDeterminant A
  have hj : j A = 1 := by rw [iff.mpr (hs (Or.inl hθ)).1, hc, Nat.cast_one]
  have ho := standardOutKernel L D hL
  obtain ⟨ht, _, _, hu, _⟩ := deltaFacts A
  rw [ho] at hu
  have huv : fixedG L.untwisted ≤ fixedH D := fun x hx =>
    ⟨hu hx, fun y hy => hx.2 y (D.le hy)⟩
  have hu0 : neutral (fixedG L.untwisted) ≤ fixedG L.untwisted := by
    rintro x ⟨z, _, rfl⟩
    exact z.property
  rw [inf_eq_left.mpr (hu0.trans huv)] at ht
  have hq : centralDefect D = 1 := Subgroup.relIndex_eq_one.mpr (ho.le.trans le_sup_left)
  obtain ⟨_, _, _, hz, _, _, hb, _⟩ := automorphismIndices A hL hD
  rw [hq, one_mul] at hb
  have hz1 : componentOrder (centralQuotient D) = 1 :=
    hz.trans (Subgroup.relIndex_eq_one.mpr (ho.le.trans le_sup_left))
  have ha : ksAmbient A = A.G.tau := by
    change A.G.tau * (componentOrder (centralQuotient D) : ℚ)⁻¹ * componentOrder (overlap D) = _
    rw [hz1, ht, neutral_order]
    simp
  obtain ⟨_, _, _, hpos, _, hks, _, _, he, _⟩ := mwArthurCoefficient A hL hD
  have hm := he.mpr ⟨(hs (Or.inl hθ)).1, hq⟩
  rw [hj, one_mul, hm] at hks
  have hko : ksCoefficient A = kottwitzCoefficient A := by
    change ksAmbient A * (Nat.card D.Out : ℚ)⁻¹ * A.H.tau⁻¹ =
      A.G.tau * A.H.tau⁻¹ * (Nat.card D.Out : ℚ)⁻¹
    rw [ha, mul_right_comm]
  exact ⟨hθ, hj, hc, hq, hb, ha, hm, hks.symm.trans hko, hko, hko ▸ hpos⟩
end Langlands.Stabilization.Coefficient
