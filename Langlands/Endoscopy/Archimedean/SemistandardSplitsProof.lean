import Langlands.Endoscopy.Archimedean.SemistandardSplits
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.LeviInnerType
import Mathlib.Data.Set.Finite.Powerset

noncomputable section

open Langlands.RealReductive Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

universe u v

namespace SemistandardSplits

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {P₀ P : ParabolicPair R}

private theorem le_iff (hmin : P₀.IsMinimal) (P : ParabolicPair R) :
    P₀.leviSubgroup ≤ P.leviSubgroup ↔ P.splitPart ≤ P₀.splitPart := by
  constructor
  · intro h X hX
    refine hmin _ (P.splitPart_le hX) (P.dagger_eq X hX) fun Y hY => ?_
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    have := moduleNormedRing_completeSpace A
    apply commute_of_forall_exp_smul
    intro t
    have he : R.exp (t • (⟨Y, P₀.splitPart_le hY⟩ : R.lieAlgebra)) ∈ P₀.leviSubgroup :=
      (P₀.leviExp ⟨t • Y,P₀.leviLie.smul_mem t (P₀.splitPart_le_leviLie hY)⟩).property
    have hc := (P.toUnits_mem_leviUnits_iff.mpr (h he)).2 X hX
    rw [R.coe_toUnits_exp] at hc
    exact hc
  · exact fun h _ hg X hX => hg X (h hX)

private theorem root_kernel (hmin : P₀.IsMinimal) (hle : P.splitPart ≤ P₀.splitPart)
    (T : P₀.splitPart) : (T : A) ∈ P.splitPart ↔
      ∀ α ∈ P₀.positiveRoots, α ⟨P.regular,hle P.regular_mem⟩ = 0 → α T = 0 := by
  let H : P₀.splitPart := ⟨P.regular,hle P.regular_mem⟩
  rw [← ParabolicPair.chamberPointRootKernel P₀ hmin H T,
    P₀.mem_chamberPointParabolic_splitPart hmin H]
  constructor
  · exact fun hT => ⟨T.property, fun Y hY hc => P.regular_spec Y hY hc _ hT⟩
  · exact fun h => P.mem_splitPart T (P₀.splitPart_le T.property) (P₀.dagger_eq T T.property)
      fun Y hY hc => h.2 Y hY (hc _ P.regular_mem)

end SemistandardSplits

/-- Finiteness by the vanishing pattern on the minimal positive roots. -/
theorem semistandardSplits : SemistandardSplitsStatement.{u,v} := by
  classical
  intro A _ _ _ _ _ G _ _ _ R P₀ hmin
  have he := SemistandardSplits.le_iff hmin
  let V := {V | ∃ P : ParabolicPair R, P₀.leviSubgroup ≤ P.leviSubgroup ∧ P.splitPart = V}
  let ker (s : Set (Module.Dual ℝ P₀.splitPart)) : Set A :=
    {x | ∃ T : P₀.splitPart, (T : A) = x ∧ ∀ α ∈ s, α T = 0}
  have hv : V.Finite := by
    apply Set.Finite.of_finite_image (f := fun U : Submodule ℝ A => (U : Set A)) _
      (fun U _ W _ h => SetLike.coe_injective h)
    apply (P₀.positiveRoots_finite.powerset.image ker).subset
    rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
    have hl := (he P).mp hP
    let H : P₀.splitPart := ⟨P.regular,hl P.regular_mem⟩
    refine ⟨{α ∈ P₀.positiveRoots | α H = 0}, fun _ h => h.1, ?_⟩
    ext x
    constructor
    · rintro ⟨T,rfl,h⟩
      exact (SemistandardSplits.root_kernel hmin hl T).mpr fun α ha hz => h α ⟨ha,hz⟩
    · intro hx
      let T : P₀.splitPart := ⟨x,hl hx⟩
      exact ⟨T,rfl,fun α ha => (SemistandardSplits.root_kernel hmin hl T).mp hx α ha.1 ha.2⟩
  refine ⟨he,hv,?_⟩
  apply Set.Finite.of_finite_image (f := fun L : Subgroup G => (L : Set G)) _
    (fun L _ M _ h => SetLike.coe_injective h)
  apply (hv.image fun U => {g : G | ∀ X ∈ U, R.ad g X = X}).subset
  rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  exact ⟨P.splitPart,⟨P,hP,rfl⟩,rfl⟩

end Langlands.Endoscopy.Archimedean
