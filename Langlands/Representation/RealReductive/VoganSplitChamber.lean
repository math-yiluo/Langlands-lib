import Langlands.Representation.RealReductive.VoganSplitPair
import Langlands.Representation.RealReductive.MinimalParabolicRefinement
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual

/-! # A chamber compatible with the Vogan split exponent -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup
open private exists_signPreservingRegular from
  Langlands.Representation.RealReductive.MinimalParabolicRefinement
open private mem_ambientSplitWeightSpace commute_split_of_expUnit_of_weight_regular from
  Langlands.Representation.Archimedean.CoverOppositeAmbientRegular

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

section
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Change the chamber while retaining the same split part, so that the restriction of
an ambient linear form has nonpositive real part on positive root duals. -/
theorem ParabolicPair.exists_nonpositive_chamber (P : ParabolicPair R) (f : A →ₗ[ℝ] ℂ) :
    ∃ S : ParabolicPair R, S.splitPart = P.splitPart ∧
      ∀ α ∈ S.positiveRoots, ∀ T, S.IsTraceDual α T → (f T).re ≤ 0 := by
  obtain ⟨H₀,h₀⟩ := P.exists_isTraceDual_of_linearForm
    (Complex.reLm.comp (f.comp P.splitPart.subtype))
  obtain ⟨H, hH, hsign⟩ := exists_signPreservingRegular P H₀
  let S : ParabolicPair R :=
    { P with
      regular := -(H : A)
      regular_mem := P.splitPart.neg_mem H.property
      regular_spec := fun x _ hx Y hY => by
        let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
        have hc : Commute (H : A) x := by change (H : A) * x = x * (H : A); simpa only [neg_mul, mul_neg, neg_inj] using hx
        exact (commute_split_of_expUnit_of_weight_regular P H hH
          (by rw [coe_expUnit]; exact hc.exp_left) ⟨Y,hY⟩).eq }
  refine ⟨S,rfl,?_⟩
  intro α hα T hT
  have hw : P.ambientSplitWeightSpace α ≠ ⊥ := by
    apply ne_bot_of_le_ne_bot hα.1.2
    intro x hx
    exact (mem_ambientSplitWeightSpace P).mpr (S.mem_rootSpace.mp hx).2
  have hpos : 0 < α (-H) := hα.2
  rw [map_neg] at hpos
  have hle : α H₀ ≤ 0 := le_of_not_gt fun h => (neg_pos.mp hpos).not_ge (hsign α hw h).le
  change Complex.reLm.comp (f.comp P.splitPart.subtype) T ≤ 0
  rw [← h₀, traceForm_comm, hT]
  exact hle

end

namespace VoganCharacterData

variable (γ : VoganCharacterData R)
local notation "L" => γ.thetaParabolic.levi.group

/-- A minimal pair in the theta-stable Levi with the specified split exponent and sign. -/
theorem exists_splitChamber : ∃ (P : ParabolicPair (L)) (ν : P.splitPart →ₗ[ℝ] ℂ),
    γ.HasSplitExponent P.splitPart ν ∧
      ∀ α ∈ P.positiveRoots, (∃ T, P.IsTraceDual α T) ∧
        ∀ T, P.IsTraceDual α T → (ν T).re ≤ 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (p := γ.cartan.lie.toSubmodule)
    (γ.cartan.restrictWeight γ.weight)
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (p := R.lieAlgebra.toSubmodule) g
  obtain ⟨P,hP,hneg⟩ := γ.initialPair.exists_nonpositive_chamber f
  refine ⟨P, f.comp P.splitPart.subtype, ⟨hP.trans γ.initialPair_splitPart, ?_⟩, fun α hα =>
    ⟨P.exists_isTraceDual_of_linearForm α, hneg α hα⟩⟩
  intro X
  have he : f ((X : R.lieAlgebra) : A) = γ.weight (γ.cartan.ofReal ⟨X,X.2.1⟩) :=
    (LinearMap.congr_fun hf (X : R.lieAlgebra)).trans (LinearMap.congr_fun hg ⟨X,X.2.1⟩)
  refine ⟨he, fun s => ?_⟩
  rw [γ.character_splitExp, ← he]
  rfl

/-- A minimal pair with the split exponent of the Cartan and its chamber inequalities. -/
structure SplitChamber where
  pair : ParabolicPair (L)
  exponent : pair.splitPart →ₗ[ℝ] ℂ
  restriction : γ.HasSplitExponent pair.splitPart exponent
  nonpositive : ∀ α ∈ pair.positiveRoots, (∃ T, pair.IsTraceDual α T) ∧
    ∀ T, pair.IsTraceDual α T → (exponent T).re ≤ 0

/-- Choose the pair and exponent together to retain their compatibility. -/
def splitChamber : γ.SplitChamber :=
  let h := γ.exists_splitChamber
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩

end VoganCharacterData
end Langlands.RealReductive
