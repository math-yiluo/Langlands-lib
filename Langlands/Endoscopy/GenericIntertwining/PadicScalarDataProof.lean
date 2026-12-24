import Langlands.Endoscopy.GenericIntertwining.PadicScalarData
import Langlands.Endoscopy.Parameter.NormalizedGamma
import Langlands.LocalFactor.NonabelianDeterminantTransfer
import Langlands.LocalFactor.NonabelianDualityAssembly
import Mathlib.GroupTheory.IndexNormal

/-! # Coherent arithmetic choices and the quadratic sign for p-adic lifts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem
open scoped Classical

universe u v

namespace PadicClassical

private theorem quadratic_sign {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (ho : IsOpen (H : Set G)) (hi : H.index = 2) :
    ∃ η : G →ₜ* ℂˣ, η ≠ 1 ∧ η ^ 2 = 1 ∧ ∀ g, η g = 1 ↔ g ∈ H := by
  let χ : G →* ℂˣ := {
    toFun g := if g ∈ H then 1 else -1
    map_one' := ite_eq_left H.one_mem
    map_mul' := by
      intro g h
      by_cases hg : g ∈ H <;> by_cases hh : h ∈ H <;>
        simp [Subgroup.mul_mem_iff_of_index_two hi, hg, hh] }
  have hc : Continuous χ := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : ℂˣ))).congr
    filter_upwards [ho.mem_nhds H.one_mem] with g hg
    exact (ite_eq_left (show g ∈ H from hg)).symm
  let η : G →ₜ* ℂˣ := ⟨χ, hc⟩
  have hk (g : G) : η g = 1 ↔ g ∈ H := by
    change (if g ∈ H then (1 : ℂˣ) else -1) = 1 ↔ _
    split
    · exact iff_of_true rfl ‹g ∈ H›
    · refine iff_of_false (fun h => ?_) ‹g ∉ H›
      have h' : (-1 : ℂ) = 1 := congrArg Units.val h
      norm_num at h'
  refine ⟨η, ?_, ?_, hk⟩
  · intro he
    have ht : H = ⊤ := top_unique fun g _ => (hk g).mp (by rw [he]; rfl)
    rw [ht, Subgroup.index_top] at hi
    contradiction
  · ext g
    have h := (hk (g * g)).mpr (by rw [Subgroup.mul_mem_iff_of_index_two hi])
    rw [map_mul] at h
    simpa [pow_two] using congrArg Units.val h

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

private theorem measure (ψ : AdditiveCharacter F E) : Nonempty (SelfDualMeasure F E ψ) := by
  obtain ⟨μ, hμ⟩ := exists_fourierDualMeasures F E ψ
  exact ⟨μ, hμ⟩

theorem quadratic_splitting (ψ : AdditiveCharacter F E) (L : Extension F)
    (h : E.field ≤ L.field)
    (hd : Module.finrank F.Carrier L.field = 2 * Module.finrank F.Carrier E.field) :
    ∃ S : Splitting F E ψ, S.IsQuadraticOver L := by
  have hi : ((weilSubgroup F L).subgroupOf (weilSubgroup F E)).index = 2 := by
    have hh := Subgroup.relIndex_mul_index (weilSubgroup_antitone F E L h)
    rw [DeligneHenniart.weilSubgroup_index, DeligneHenniart.weilSubgroup_index, hd] at hh
    exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos) hh
  obtain ⟨η, hn, hs, hk⟩ := quadratic_sign _ (nestedWeil_open F E L) hi
  obtain ⟨μ⟩ := measure F L (traceCharacter F E L h ψ)
  exact ⟨.quadratic ⟨L, h, μ⟩ hi η hn hs hk, rfl⟩

end PadicClassical

open PadicClassical

theorem padicScalarData : PadicScalarDataStatement.{u,v} := by
  intro p _ F E ψ
  refine ⟨?_, quadratic_splitting F E ψ⟩
  let z := Parameter.normalizedSystem.{u,v} F
  obtain ⟨w, hw⟩ := exists_reciprocityUnits_eq F z.val.1 E (-1)
  obtain ⟨μ⟩ := PadicClassical.measure F E ψ
  refine ⟨⟨z.val.1, z.val.2, z.property, μ, Parameter.parameterFrobenius F E, w, hw⟩, ?_⟩
  intro e ε hε
  have he := Parameter.normalizedSystem_eq F e ε hε
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

end Langlands.Endoscopy.GenericIntertwining
