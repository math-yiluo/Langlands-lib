import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.ParabolicLeviTrace
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-!
# A Cartan of the ambient group from a Cartan of the zero Levi
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (comparison : ZeroLeviLieAlgebraStatement.{u, v})

/-- The inclusion of the realized zero Levi Lie algebra in the ambient Lie algebra. -/
def zeroLeviInclusion : P.zeroLevi.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion fun X hX => ((comparison 𝔸 G R P X).mp hX).choose

@[simp] theorem coe_zeroLeviInclusion (X : P.zeroLevi.lieAlgebra) :
    ((P.zeroLeviInclusion comparison X : R.lieAlgebra) : 𝔸) = X :=
  rfl

include comparison in
private theorem zeroLevi_commute_split (X : P.zeroLevi.lieAlgebra) (a : P.splitPart) :
    Commute (X : 𝔸) (a : 𝔸) :=
  (((comparison 𝔸 G R P X).mp X.property).choose_spec a a.property).1

include comparison in
private theorem eq_zero_of_mem_splitPart_of_mem_zeroLevi {X : 𝔸}
    (ha : X ∈ P.splitPart) (hm : X ∈ P.zeroLevi.lieAlgebra) : X = 0 := by
  have htrace := (((comparison 𝔸 G R P X).mp hm).choose_spec X ha).2
  apply eq_zero_of_involutionTraceForm_self R
  rw [P.involutionTraceForm_of_split X ha, htrace, mul_zero]

variable (T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra)

private def cartanSumLinear : (P.splitPart × T) →ₗ[ℝ] R.lieAlgebra :=
  (Submodule.inclusion P.splitPart_le).coprod
    ((P.zeroLeviInclusion comparison).toLinearMap.comp T.incl.toLinearMap)

private theorem coe_cartanSumLinear (a : P.splitPart) (t : T) :
    ((P.cartanSumLinear comparison T (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸) :=
  rfl

private theorem cartanSumLinear_injective : Function.Injective (P.cartanSumLinear comparison T) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a, t⟩ h
  have hsum : (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸) = 0 :=
    congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) h
  have hM : (a : 𝔸) ∈ P.zeroLevi.lieAlgebra := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact P.zeroLevi.lieAlgebra.neg_mem (t : P.zeroLevi.lieAlgebra).property
  have ha := P.eq_zero_of_mem_splitPart_of_mem_zeroLevi comparison a.property hM
  refine Prod.ext (Subtype.ext ha) (Subtype.ext (Subtype.ext ?_))
  change ((t : P.zeroLevi.lieAlgebra) : 𝔸) = 0
  simpa only [ha, zero_add] using hsum

private theorem cartanSumLinear_commute (hT : P.zeroLevi.IsCartanSubalgebra T)
    (a b : P.splitPart) (t s : T) :
    Commute ((P.cartanSumLinear comparison T (a, t) : R.lieAlgebra) : 𝔸)
      ((P.cartanSumLinear comparison T (b, s) : R.lieAlgebra) : 𝔸) := by
  rw [P.coe_cartanSumLinear, P.coe_cartanSumLinear]
  have hab : Commute (a : 𝔸) (b : 𝔸) := P.commute a a.property b b.property
  exact (hab.add_right (P.zeroLevi_commute_split comparison s a).symm).add_left
    ((P.zeroLevi_commute_split comparison t b).add_right
      (P.zeroLevi.commute_of_mem_cartan hT t.property s.property))

private def cartanSum (hT : P.zeroLevi.IsCartanSubalgebra T) : LieSubalgebra ℝ R.lieAlgebra where
  toSubmodule := (P.cartanSumLinear comparison T).range
  lie_mem' := by
    rintro _ _ ⟨⟨a, t⟩, rfl⟩ ⟨⟨b, s⟩, rfl⟩
    have h := (P.cartanSumLinear_commute comparison T hT a b t s).eq
    have hb : ⁅P.cartanSumLinear comparison T (a, t), P.cartanSumLinear comparison T (b, s)⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr h)
    rw [hb]
    exact Submodule.zero_mem _

include comparison in
/-- Adjoining the split part to a theta-stable Cartan of the zero Levi
gives a Cartan of the ambient Lie algebra. -/
theorem exists_cartan_sum (hT : P.zeroLevi.IsThetaStableCartan T) :
    ∃ (H : LieSubalgebra ℝ R.lieAlgebra) (e : (P.splitPart × T) ≃ₗ[ℝ] H),
      R.IsCartanSubalgebra H ∧
      ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
        (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸) := by
  let H := P.cartanSum comparison T hT.1
  let e : (P.splitPart × T) ≃ₗ[ℝ] H :=
    LinearEquiv.ofInjective _ (P.cartanSumLinear_injective comparison T)
  refine ⟨H, e, ?_, P.coe_cartanSumLinear comparison T⟩
  have hcomm : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0 := by
    rintro _ ⟨⟨a, t⟩, rfl⟩ _ ⟨⟨b, s⟩, rfl⟩
    exact Subtype.ext (sub_eq_zero.mpr (P.cartanSumLinear_commute comparison T hT.1 a b t s).eq)
  have hdagger : ∀ X ∈ H, R.daggerLie X ∈ H := by
    rintro _ ⟨⟨a, t⟩, rfl⟩
    have hct : P.zeroLevi.lieCartan (t : P.zeroLevi.lieAlgebra) ∈ T := by
      change P.zeroLevi.lieCartan (t : P.zeroLevi.lieAlgebra) ∈ T.toSubmodule
      rw [← hT.2]
      exact Submodule.mem_map_of_mem t.property
    have hdt : P.zeroLevi.daggerLie (t : P.zeroLevi.lieAlgebra) =
        -P.zeroLevi.lieCartan (t : P.zeroLevi.lieAlgebra) := Subtype.ext (by simp)
    let t' : T := ⟨_, hdt.symm ▸ T.neg_mem hct⟩
    refine ⟨(a, t'), Subtype.ext ?_⟩
    simp only [P.coe_cartanSumLinear, R.coe_daggerLie, R.dagger.apply_add, P.dagger_eq _ a.property]
    change (a : 𝔸) + P.zeroLevi.dagger ((t : P.zeroLevi.lieAlgebra) : 𝔸) = _
    rw [P.zeroLevi_dagger]
  obtain ⟨C, hC, hHC⟩ := R.exists_cartan_of_abelian_of_dagger_stable hcomm hdagger
  suffices hCH : C ≤ H by
    rw [show H = C from le_antisymm hHC hCH]
    exact hC
  intro X hX
  have hxlevi : (X : 𝔸) ∈ P.leviLie := by
    refine P.mem_leviLie.mpr ⟨X.property, fun a ha => ?_⟩
    have hA : P.cartanSumLinear comparison T (⟨a, ha⟩, 0) ∈ C := hHC ⟨_, rfl⟩
    simpa only [P.coe_cartanSumLinear, ZeroMemClass.coe_zero, add_zero] using
      R.commute_of_mem_cartan hC hX hA
  obtain ⟨hr, hm⟩ := P.sub_splitProj_mem_zeroLeviLieAlgebra hxlevi
  let m : P.zeroLevi.lieAlgebra := ⟨(X : 𝔸) - P.splitProj X, (comparison 𝔸 G R P _).mpr ⟨hr, hm⟩⟩
  have hmT : m ∈ T := by
    have htCartan : T.IsCartanSubalgebra := hT.1
    rw [← htCartan.self_normalizing]
    apply (T.mem_normalizer_iff m).mpr
    intro t ht
    have htC : P.cartanSumLinear comparison T (0, ⟨t, ht⟩) ∈ C := hHC ⟨_, rfl⟩
    have hXt : Commute (X : 𝔸) (t : 𝔸) := by
      simpa only [P.coe_cartanSumLinear, ZeroMemClass.coe_zero, zero_add] using
        R.commute_of_mem_cartan hC hX htC
    have hmt : Commute (m : 𝔸) (t : 𝔸) :=
      hXt.sub_left (P.zeroLevi_commute_split comparison t ⟨_, P.splitProj_mem X⟩).symm
    have hz : ⁅m, t⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hmt.eq)
    rw [hz]
    exact T.zero_mem
  refine ⟨(⟨_, P.splitProj_mem X⟩, ⟨m, hmT⟩), Subtype.ext ?_⟩
  change P.splitProj X + ((X : 𝔸) - P.splitProj X) = X
  abel

end Langlands.RealReductive.ParabolicPair
