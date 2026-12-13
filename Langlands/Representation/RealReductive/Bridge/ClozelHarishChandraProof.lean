import Langlands.Representation.RealReductive.Bridge.ClozelHarishChandraStatement
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.CasimirMultiplierTrace

namespace Langlands.RealReductive.Bridge
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option maxHeartbeats 600000 in
theorem clozelHarishChandra : ClozelHarishChandraStatement := by
  intro n R σ hK V hV
  have hadm : IsAdmissibleLC V.action R.maximalCompact := by
    rcases hV with h | ⟨hirr, hu⟩
    · intro d τ _
      infer_instance
    · exact R.isAdmissible_of_isIrreducible_isUnitary V hirr hu
  refine ⟨hadm, ?_, ?_⟩
  · obtain ⟨ρ, d, h⟩ := harishChandraModuleExists _ _ R V.toFrechet
    refine ⟨ρ, d, h, fun hi => GKModule.hasFiniteLength_of_isIrreducible ?_⟩
    exact isIrreducibleGKModule_of_isHarishChandraModuleOf (H := V) hadm hi h
  · intro I hI
    let S := harishChandraSpace R V.toFrechet
    have hS (x : V.Space) (hx : x ∈ S) : I x ∈ S := by
      dsimp only [S] at hx ⊢
      rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm] at hx ⊢
      let W := Submodule.span ℂ (Set.range fun k : R.maximalCompact => V.action k x)
      have : FiniteDimensional ℂ W := hx
      change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact => V.action k (I x)))
      refine Submodule.finiteDimensional_of_le (S₂ := W.map I.toLinearMap) (Submodule.span_le.mpr ?_)
      rintro _ ⟨k, rfl⟩
      refine ⟨V.action (σ.inverseUnits k) x, Submodule.subset_span ⟨⟨_, hK k k.2⟩, rfl⟩, ?_⟩
      have he := DFunLike.congr_fun (hI (σ.inverseUnits k)) x
      rw [show σ.inverseUnits (σ.inverseUnits k) = k from σ.inverseUnits.symm_apply_apply k] at he
      exact he
    exact ⟨(I.toLinearMap.comp S.subtype).codRestrict S (fun x => hS x.val x.2), fun _ => rfl⟩

end Langlands.RealReductive.Bridge
