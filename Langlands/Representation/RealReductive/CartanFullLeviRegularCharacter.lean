import Langlands.Representation.RealReductive.CartanFullLeviDiscreteSeries
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.ReductiveRealizationEquiv
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-! # Transport of regular characters to the zero Levi -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory
open scoped ContDiff Manifold Langlands.RealReductive

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "L" => P.leviGroup
local notation "M" => P.zeroLevi

/-- Every action of `M` has the trivial split character. -/
theorem hasSplitCharacter_zeroLevi (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    HasSplitCharacter M δ 1 := by
  intro a x
  obtain ⟨X, hX, he⟩ := (M).mem_splitComponent.mp a.property
  have hzero : X = 0 := (Submodule.mem_bot ℝ).mp (P.zeroLevi_lieSplitComponent_eq_bot ▸ hX)
  have ha : (a : P.zeroLeviSubgroup) = 1 := by simpa [hzero] using he.symm
  simp [ha]

/-- The two Levi realizations have the same regular elements on the identified zero slice. -/
theorem leviZeroGroupEquiv_isRegular_iff (z : (L).zeroGroup) :
    (M).IsRegular (P.leviZeroGroupEquiv z) ↔ (L).IsRegular (z : P.leviSubgroup) := by
  have h := P.zeroLeviPart_of_mem (P.leviZeroGroupEquiv z)
  have he : P.zeroLeviPart (z : P.leviSubgroup) = P.leviZeroGroupEquiv z := h
  rw [P.leviGroup_isRegular_iff, he]

private theorem mem_testFunction_leviZeroGroupEquiv (hL : P.leviGroup.IsInnerType)
    {f : P.zeroLeviSubgroup → ℂ} (hf : f ∈ TestFunction M 1) :
    f ∘ P.leviZeroGroupEquiv ∈ TestFunction ((L).zeroReductive hL) 1 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := ((L).zeroReductive hL).expChartedSpace
  let := (M).expChartedSpace
  have h := ((M).mem_testFunction_of_fullSlice P.zeroLevi_zeroGroup_eq_top
    P.zeroLevi_lieSplitComponent_eq_bot).mp hf
  have hs := ((L).zeroReductive hL).contMDiff_toUnitsEquiv M P.leviZeroGroupEquiv (fun _ => rfl)
  exact (((L).zeroReductive hL).mem_testFunction_of_fullSlice ((L).zeroGroup_zeroReductive hL)
    ((L).zeroReductive_lieSplitComponent hL)).mpr
      ⟨h.1.comp hs, h.2.comp_homeomorph P.leviZeroGroupEquiv.toHomeomorph⟩

/-- The regular character on the full Levi's zero slice represents the trace of the restricted
action on `M` under `leviZeroSliceEquiv`. The Haar measure is transported by the same map. -/
theorem isRegularCharacterFunction_restrictToZeroLevi (hL : P.leviGroup.IsInnerType)
    (π : HilbertRepresentation.{v, w} P.leviSubgroup) {χ : (L).splitComponent →* ℂˣ}
    (hχ : Continuous χ) {μ : Measure (L).zeroGroup} {Θ : (L).zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsRegularCharacterFunction (π.restrictToZeroLevi P) 1 (μ.map P.leviZeroSliceEquiv)
      (Θ ∘ P.leviZeroSliceEquiv.symm) := by
  let e := P.leviZeroSliceEquiv
  let em := e.toHomeomorph.toMeasurableEquiv
  have hreg : ContinuousOn (Θ ∘ e.symm) {m : (M).zeroGroup | (M).IsRegular m} :=
    hΘ.1.comp e.symm.continuous.continuousOn (fun m hm => by
      apply (P.leviZeroGroupEquiv_isRegular_iff (e.symm m)).mp
      have he : P.leviZeroGroupEquiv (e.symm m) = m.val :=
        congrArg Subtype.val (e.apply_symm_apply m)
      rwa [he])
  have htest (f : P.zeroLeviSubgroup → ℂ) (hf : f ∈ TestFunction M 1) :
      Integrable (fun m : (M).zeroGroup => f m * Θ (e.symm m)) (μ.map e) ∧
      HasTraceOn (π.restrictToZeroLevi P).action (M).zeroGroup (μ.map e) f
        (∫ m : (M).zeroGroup, f m * Θ (e.symm m) ∂(μ.map e)) := by
    let F := (L).extendTestFunction hL χ (f ∘ P.leviZeroGroupEquiv)
    have hF := (L).extendTestFunction_mem_testFunction hL χ (Units.continuous_val.comp hχ)
      (P.mem_testFunction_leviZeroGroupEquiv hL hf)
    have heF (z : (L).zeroGroup) : F z = f (e z).val :=
      congrFun ((L).extendTestFunction_restrict hL χ (f ∘ P.leviZeroGroupEquiv)) z
    let s : (M).zeroGroup → ℂ := fun m => f m * Θ (e.symm m)
    have hs : s ∘ em = fun z : (L).zeroGroup => F z * Θ z := by
      funext z
      change f (e z).val * Θ (e.symm (e z)) = F z * Θ z
      rw [e.symm_apply_apply, heF]
    refine ⟨(integrable_map_equiv em s).mpr (hs.symm ▸ hΘ.2.1 F hF), ?_⟩
    obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 F hF
    refine ⟨T, hT, ht.trans ?_, fun x => ?_⟩
    · exact ((integral_map_equiv em s).trans (congrArg (fun q => ∫ z, q z ∂μ) hs)).symm
    · let q : (M).zeroGroup → π.Space := fun m => f m • (π.restrictToZeroLevi P).action m x
      have hq : q ∘ em = fun z : (L).zeroGroup => F z • π.action z x := by
        funext z
        change f (e z).val • π.action z.val x = F z • π.action z.val x
        rw [heF]
      refine ⟨(integrable_map_equiv em q).mpr (hq.symm ▸ (hI x).1), (hI x).2.trans ?_⟩
      exact ((integral_map_equiv em q).trans (congrArg (fun p => ∫ z, p z ∂μ) hq)).symm
  exact ⟨hreg, fun f hf => (htest f hf).1, fun f hf => (htest f hf).2⟩

end Langlands.RealReductive.ParabolicPair
