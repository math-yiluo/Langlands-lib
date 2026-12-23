import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviExchange

/-! Transport of the constituent and its exponent to the target enlarged Levi. -/
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.WeylReflection
open Langlands.RealReductive
universe u v z d
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}
  {P Q : ParabolicPair S} {w : WeylLift P Q}
  (t : WeylReflection c w) (r : c.Realized S R)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (hq : c.ε ∈ (r.inclusion.ambient Q).parabolicSubgroup)
  (hw : P.splitPart.map (S.ad w.rep) = Q.splitPart)
  (π : HilbertRepresentation.{z,d} (r.fullLevi P hp))
  {V : Submodule ℂ π.Space} (hV : (r.leviCharts P hp).Constituent π V)
  (hex : V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ)
  {ξ : P.ComplexDual} (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ)
local notation "C" => r.leviCharts P hp
local notation "D" => r.leviCharts Q hq
local notation "π'" => pullCoefficient t r hp hq hw π

/-- Conjugation on the special Levi, before restricting the coefficient. -/
def pullSpecial (b : Bool) : Q.leviSubgroup ≃* P.leviSubgroup :=
  if b then (WeylLift.fullLevi _ hw).toMulEquiv.trans (C).τ
  else (WeylLift.fullLevi _ hw).toMulEquiv

theorem pull_inc (b : Bool) (y : Q.leviSubgroup) :
    t.pullLevi r hp hq hw b ((D).inc y) = (C).inc (pullSpecial r hp hw b y) := by
  apply Subtype.ext
  cases b
  · change (c.inc w.rep)⁻¹ * c.inc y * c.inc w.rep = c.inc (w.rep⁻¹ * (y : H) * w.rep)
    rw [map_mul, map_mul, map_inv]
  · change (c.inc w.rep * c.ε)⁻¹ * c.inc y * (c.inc w.rep * c.ε) =
      c.inc (c.τ (w.rep⁻¹ * (y : H) * w.rep))
    rw [c.conj, map_mul, map_mul, map_inv, mul_inv_rev, c.inv_ε]
    simp only [mul_assoc]

include hV in
theorem pull_constituent (b : Bool) : (D).Constituent ((π') b) V := by
  refine ⟨hV.1,hV.2.1,?_,?_⟩
  · rintro ⟨_,y,rfl⟩ x hx
    change π.action (t.pullLevi r hp hq hw b ((D).inc y)) x ∈ V
    rw [t.pull_inc]
    exact hV.2.2.1 ⟨_,_,rfl⟩ x hx
  · intro W hW hc hi
    apply hV.2.2.2 W hW hc
    rintro ⟨_,y,rfl⟩ x hx
    obtain ⟨z,rfl⟩ := (pullSpecial r hp hw b).surjective y
    change π.action ((C).inc (pullSpecial r hp hw b z)) x ∈ W
    rw [← t.pull_inc r hp hq hw]
    exact hi ⟨_,z,rfl⟩ x hx

include hV hex in
theorem pull_exchange (b : Bool) : V.map (((π') b).action (D).ε).toLinearMap = Vᗮ := by
  have hm : t.pullLevi r hp hq hw b (D).ε ∈ Set.range (fun y => (C).ε * (C).inc y) := by
    cases b
    · exact ⟨⟨t.m⁻¹,(t.m⁻¹).property.1⟩,Subtype.ext t.pull_epsilon.symm⟩
    · refine ⟨(C).τ ⟨t.m⁻¹,(t.m⁻¹).property.1⟩,Subtype.ext ?_⟩
      change c.ε * c.inc (c.τ (t.m⁻¹ : P.zeroLeviSubgroup)) =
        (c.inc w.rep * c.ε)⁻¹ * c.ε * (c.inc w.rep * c.ε)
      rw [mul_inv_rev, c.inv_ε, ← mul_assoc _ (c.inc w.rep) c.ε, mul_assoc c.ε _ c.ε,
        mul_assoc c.ε _ (c.inc w.rep), t.pull_epsilon, ← c.mul_ε, ← mul_assoc c.ε c.ε, c.square, one_mul]
  obtain ⟨y,hy⟩ := hm
  have he : V.map (π.action ((C).inc y)).toLinearMap = V := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hV.2.2.1 ⟨_,y,rfl⟩ x hx
    · intro x hx
      refine ⟨π.action ((C).inc y⁻¹) x,hV.2.2.1 ⟨_,y⁻¹,rfl⟩ x hx,?_⟩
      change (π.action ((C).inc y) * π.action ((C).inc y⁻¹)) x = x
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      rfl
  change V.map (π.action (t.pullLevi r hp hq hw b (D).ε)).toLinearMap = Vᗮ
  rw [← hy, map_mul]
  change V.map ((π.action (C).ε).toLinearMap.comp (π.action ((C).inc y)).toLinearMap) = Vᗮ
  rw [Submodule.map_comp, he, hex]

/-- The exponent is pulled back by the inverse representative, including
reflection on the source split part for the negative sign. -/
def pullParameter (b : Bool) (ν : P.ComplexDual) : Q.ComplexDual :=
  if b then w.parameter (t.source.parameter ν) else w.parameter ν

theorem pull_exp (b : Bool) (X : Q.splitPart) :
    pullSpecial r hp hw b (Q.splitPartExp X) =
      P.splitPartExp (if b then t.source.split (w.split X) else w.split X) := by
  apply Subtype.ext
  cases b
  · change w.rep⁻¹ * (Q.splitPartExp X : H) * w.rep = (P.splitPartExp (w.split X) : H)
    rw [P.coe_splitPartExp, Q.coe_splitPartExp, ← P.coverA_id, ← Q.coverA_id, w.conjA]
  · change c.τ (w.rep⁻¹ * (Q.splitPartExp X : H) * w.rep) =
      (P.splitPartExp (t.source.split (w.split X)) : H)
    rw [P.coe_splitPartExp, Q.coe_splitPartExp, ← P.coverA_id, ← Q.coverA_id, t.source.conjA, w.conjA]

include hξ in
theorem pull_split (b : Bool) :
    SplitAction ((D).part ((π') b) (t.pull_constituent r hp hq hw π hV b)) (t.pullParameter b ξ) := by
  intro X x
  apply Subtype.ext
  change π.action (t.pullLevi r hp hq hw b ((D).inc (Q.splitPartExp X))) x.val =
    Complex.exp (t.pullParameter b ξ X) • x.val
  rw [t.pull_inc, pull_exp]
  cases b
  · exact congrArg Subtype.val (hξ (w.split X) x)
  · exact congrArg Subtype.val (hξ (t.source.split (w.split X)) x)

omit [IsTopologicalGroup G] in
theorem parameter_unique (e e' : c.Outer P P) (ν : P.ComplexDual) :
    e.parameter ν = e'.parameter ν := by
  refine LinearMap.ext fun X => congrArg ν ?_
  apply (Function.LeftInverse.injective (show Function.LeftInverse P.splitCoord P.splitPartExp from
    P.splitCoord_splitPartExp))
  apply Subtype.ext
  rw [P.coe_splitPartExp, P.coe_splitPartExp, ← P.coverA_id, ← P.coverA_id]
  exact (e.conjA X).trans (e'.conjA X).symm

theorem pull_invariant {ν : P.ComplexDual} (hν : (r.selfOuter P hp).parameter ν = ν)
    (b : Bool) : (r.selfOuter Q hq).parameter (t.pullParameter b ν) = t.pullParameter b ν := by
  have hi : t.source.parameter ν = ν := (parameter_unique t.source (r.selfOuter P hp) ν).trans hν
  rw [parameter_unique _ t.target, pullParameter, hi, ite_self]
  exact t.parameter ν hi

local notation "U" => part (C) π hV
local notation "U'" => fun b => part (D) ((π') b) (pull_constituent t r hp hq hw π hV b)

theorem part_zero (x : Q.zeroLeviSubgroup) :
    (onZero ((U') false)).action x = (w.act (onZero (U))).action x := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun (t.pull_zero r hp hq hw π x) v.val

theorem part_zero_outer (x : Q.zeroLeviSubgroup) :
    (onZero ((U') true)).action x = (w.act (t.source.act (onZero (U)))).action x := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun (t.pull_zero_outer r hp hq hw π x) v.val

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.WeylReflection
