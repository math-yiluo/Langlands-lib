import Langlands.Representation.RealReductive.ParabolicSplitTranslation
import Langlands.Representation.RealReductive.InducingCartanCharacter
import Langlands.Representation.RealReductive.InnerCartanTransport
import Langlands.Representation.RealReductive.CompactCartanBottomFactor

/-! # Cartan weights of the split layers of a translation factor -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {P : ParabolicPair R}
  {H : LieSubalgebra ℝ R.lieAlgebra} {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H)

/-- The weight on the full Cartan with prescribed split and zero Levi restrictions. -/
def joinCartanWeight (μ : P.ComplexDual) (η : T →ₗ[ℝ] ℂ) : H →ₗ[ℝ] ℂ :=
  (μ.coprod η).comp e.symm.toLinearMap

theorem joinCartanWeight_apply (μ : P.ComplexDual) (η : T →ₗ[ℝ] ℂ) (a : P.splitPart) (t : T) :
    joinCartanWeight e μ η (e (a,t)) = η t + μ a := by
  simp [joinCartanWeight, add_comm]
  rfl

theorem joinCartanWeight_inj {μ ν : P.ComplexDual} {η ξ : T →ₗ[ℝ] ℂ}
    (h : joinCartanWeight e μ η = joinCartanWeight e ν ξ) : μ = ν ∧ η = ξ := by
  constructor
  · apply LinearMap.ext
    intro a
    simpa only [joinCartanWeight_apply, map_zero, zero_add] using! LinearMap.congr_fun h (e (a,0))
  · ext1 t
    simpa only [joinCartanWeight_apply, map_zero, add_zero] using! LinearMap.congr_fun h (e (0,t))

theorem joinCartanWeight_add (μ ν : P.ComplexDual) (η ξ : T →ₗ[ℝ] ℂ) :
    joinCartanWeight e (μ + ν) (η + ξ) = joinCartanWeight e μ η + joinCartanWeight e ν ξ := by
  ext1 x
  obtain ⟨⟨a,t⟩, rfl⟩ := e.surjective x
  simp only [LinearMap.add_apply, joinCartanWeight_apply]
  change η t + ξ t + (μ a + ν a) = _
  abel

variable {e} (he : P.IsCartanLeviSplitting e) (F : HilbertRepresentation.{v,max u v w} G)
local notation "E" => P.realParabolicTensorFactor (GKModule.toPairModule (hilbertGKModule R F))
local notation "actF" => GKModule.lieAction (hilbertGKModule R F)
local notation "zeroLie" => Langlands.RealReductive.zeroLeviLieAlgebra

include he in
theorem IsCartanLeviSplitting.mem_splitWeightFactor {μ : P.ComplexDual} {η : T →ₗ[ℝ] ℂ}
    {x : (hilbertGKModule R F).Space}
    (hx : x ∈ R.compactCartanWeightSpace actF (joinCartanWeight e μ η)) :
    ∃ hx' : x ∈ P.splitWeightSpace E μ,
      (⟨x,hx'⟩ : P.splitWeightSpace E μ) ∈
        P.zeroLevi.compactCartanWeightSpace (P.splitWeightFactor F μ).lieAction η := by
  have hx₁ (a : P.splitPart) : (e (a,0) : R.lieAlgebra) = P.splitLieMap a := by
    apply Subtype.ext
    exact (he a 0).trans (add_zero _)
  have hx₂ (t : T) : (e (0,t) : R.lieAlgebra) = P.zeroLeviLieMap zeroLie t := by
    apply Subtype.ext
    exact (he 0 t).trans (zero_add _)
  have h : x ∈ P.splitWeightSpace E μ := by
    apply (P.mem_splitWeightSpace E).mpr
    intro a
    have hs := R.mem_compactCartanWeightSpace.mp hx (e (a,0))
    rw [hx₁, joinCartanWeight_apply, map_zero, zero_add] at hs
    exact hs
  refine ⟨h, (P.zeroLevi.mem_compactCartanWeightSpace (d := (P.splitWeightFactor F μ).lieAction)).mpr (fun t => ?_)⟩
  apply Subtype.ext
  have hs := R.mem_compactCartanWeightSpace.mp hx (e (0,t))
  rw [hx₂, joinCartanWeight_apply, map_zero, add_zero] at hs
  exact hs

variable {C : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (C →ₗ[ℝ] ℂ)}
  {hc : R.IsCompactCartan C} {hΔ : R.IsPositiveSystem C Δ} {hh : R.IsCartanSubalgebra H}
  {f : (C →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℝ] ℂ)}

include he in
set_option maxHeartbeats 700000 in
/-- The transported weights with a fixed split part span the entire corresponding
layer as weight spaces for the zero Levi Cartan. -/
theorem IsCartanLeviSplitting.iSup_splitWeightFactor
    (hf : R.IsCartanWeightTransport hc hΔ hh actF f)
    (hs : (⨆ ω : C →ₗ[ℝ] ℂ, R.compactCartanWeightSpace actF ω) = ⊤) (μ : P.ComplexDual) :
    (⨆ η ∈ {η : T →ₗ[ℝ] ℂ | ∃ ω, R.compactCartanWeightSpace actF ω ≠ ⊥ ∧
        f ω = joinCartanWeight e μ η},
      P.zeroLevi.compactCartanWeightSpace (P.splitWeightFactor F μ).lieAction η) = ⊤ := by
  let W := P.splitWeightSpace E
  let S := {η : T →ₗ[ℝ] ℂ | ∃ ω, R.compactCartanWeightSpace actF ω ≠ ⊥ ∧
    f ω = joinCartanWeight e μ η}
  let B := ⨆ η ∈ S, P.zeroLevi.compactCartanWeightSpace (P.splitWeightFactor F μ).lieAction η
  let N := ⨆ ν ∈ {ν : P.ComplexDual | ν ≠ μ}, W ν
  have hd : Disjoint (W μ) N := (P.iSupIndep_splitWeightSpace E).disjoint_biSup
    (show μ ∉ {ν : P.ComplexDual | ν ≠ μ} from fun h => h rfl)
  obtain ⟨U,hU⟩ := hf.2
  have htop (x : (hilbertGKModule R F).Space) : U x ∈ B.map (W μ).subtype ⊔ N := by
    have hx : x ∈ ⨆ ω : C →ₗ[ℝ] ℂ, R.compactCartanWeightSpace actF ω := hs.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun y => U y ∈ B.map (W μ).subtype ⊔ N) _ hx ?_ ?_ ?_
    · intro ω y hy
      by_cases hy0 : y = 0
      · rw [hy0, map_zero]; exact Submodule.zero_mem _
      let ν : P.ComplexDual := (f ω).comp (e.toLinearMap.comp (LinearMap.inl ℝ P.splitPart T))
      let η := (f ω).comp (e.toLinearMap.comp (LinearMap.inr ℝ P.splitPart T))
      have hw : f ω = joinCartanWeight e ν η := by
        ext1 z
        obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective z
        rw [joinCartanWeight_apply]
        change f ω (e (a,t)) = f ω (e (0,t)) + f ω (e (a,0))
        rw [← map_add, ← map_add]
        simp
      have hu := hU ω y hy
      rw [hw] at hu
      obtain ⟨hν, hη⟩ := he.mem_splitWeightFactor F hu
      by_cases h : ν = μ
      · subst μ
        have hm : η ∈ S := ⟨ω, fun hbot => hy0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hy)), hw⟩
        exact Submodule.mem_sup_left (Submodule.mem_map.mpr
          ⟨⟨U y,hν⟩, (le_iSup₂_of_le η hm le_rfl : _ ≤ B) hη, rfl⟩)
      · exact Submodule.mem_sup_right ((le_iSup₂_of_le ν h le_rfl : W ν ≤ N) hν)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  apply top_unique
  intro y _
  change y ∈ B
  obtain ⟨x,hx⟩ := U.surjective y.val
  have hm := htop x
  rw [hx] at hm
  obtain ⟨z,hz,w,hw,heq⟩ := Submodule.mem_sup.mp hm
  obtain ⟨z',hz',rfl⟩ := Submodule.mem_map.mp hz
  have hw' : w ∈ W μ := by
    rw [eq_sub_of_add_eq' heq]
    exact (W μ).sub_mem y.prop z'.prop
  rw [Submodule.disjoint_def.mp hd w hw' hw, add_zero] at heq
  exact (show z' = y from Subtype.ext heq) ▸ hz'

include he in
/-- A zero Levi weight occurs on a split layer exactly when the joined
weight comes from the original compact Cartan. -/
theorem IsCartanLeviSplitting.splitWeightFactor_ne_bot_iff
    (ht : P.zeroLevi.IsCartanSubalgebra T) (hf : R.IsCartanWeightTransport hc hΔ hh actF f)
    (hs : (⨆ ω : C →ₗ[ℝ] ℂ, R.compactCartanWeightSpace actF ω) = ⊤)
    (μ : P.ComplexDual) (η : T →ₗ[ℝ] ℂ) :
    P.zeroLevi.compactCartanWeightSpace (P.splitWeightFactor F μ).lieAction η ≠ ⊥ ↔
      ∃ ω, R.compactCartanWeightSpace actF ω ≠ ⊥ ∧ f ω = joinCartanWeight e μ η := by
  constructor
  · intro h
    let S := {ξ : T →ₗ[ℝ] ℂ | ∃ ω, R.compactCartanWeightSpace actF ω ≠ ⊥ ∧
      f ω = joinCartanWeight e μ ξ}
    change η ∈ S
    by_contra hn
    have hd := (P.zeroLevi.iSupIndep_compactCartanWeightSpace ht
      (P.splitWeightFactor F μ).lieAction).disjoint_biSup hn
    rw [show (⨆ ξ ∈ S, P.zeroLevi.compactCartanWeightSpace
      (P.splitWeightFactor F μ).lieAction ξ) = ⊤ from he.iSup_splitWeightFactor F hf hs μ] at hd
    exact h (by simpa using hd)
  · rintro ⟨ω,hω,hw⟩
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω
    obtain ⟨U,hU⟩ := hf.2
    have hu := hU ω x hx
    rw [hw] at hu
    obtain ⟨hμ,hη⟩ := he.mem_splitWeightFactor F hu
    intro hb
    have hzero : (⟨U x,hμ⟩ : P.splitWeightSpace E μ) = 0 := (Submodule.mem_bot ℂ).mp (hb ▸ hη)
    exact hx0 (U.injective ((congrArg Subtype.val hzero).trans (map_zero U).symm))

end Langlands.RealReductive.ParabolicPair
