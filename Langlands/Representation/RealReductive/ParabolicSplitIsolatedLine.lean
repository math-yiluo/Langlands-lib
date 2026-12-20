import Langlands.Representation.RealReductive.TranslationIsolatedLine

/-! # The isolated weight line in a split layer -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w s
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {H C : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (C →ₗ[ℝ] ℂ)}
  {hc : R.IsCompactCartan C} {hΔ : R.IsPositiveSystem C Δ} {hh : R.IsCartanSubalgebra H}
  {f : (C →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℝ] ℂ)}

namespace RealReductiveGroup

/-- An injective transport from a spanning family of weights preserves
multiplicity one on each transported weight line. -/
theorem IsCartanWeightTransport.line {V : Type s} [AddCommGroup V] [Module ℂ V]
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} (hf : R.IsCartanWeightTransport hc hΔ hh d f)
    (hi : Function.Injective f) (hs : (⨆ ω : C →ₗ[ℝ] ℂ, R.compactCartanWeightSpace d ω) = ⊤)
    {ω : C →ₗ[ℝ] ℂ} {x : V} (hx : x ≠ 0) (hl : R.compactCartanWeightSpace d ω = ℂ ∙ x) :
    ∃ y : V, y ≠ 0 ∧ R.compactCartanWeightSpace d (f ω) = ℂ ∙ y := by
  obtain ⟨U,hU⟩ := hf.2
  let B := R.compactCartanWeightSpace d (f ω)
  let N := ⨆ γ ∈ {γ : H →ₗ[ℝ] ℂ | γ ≠ f ω}, R.compactCartanWeightSpace d γ
  have hd : Disjoint B N := (R.iSupIndep_compactCartanWeightSpace hh d).disjoint_biSup
    (show f ω ∉ {γ : H →ₗ[ℝ] ℂ | γ ≠ f ω} from fun h => h rfl)
  have hle : ℂ ∙ U x ≤ B := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (hU _ _ (hl.symm ▸ Submodule.mem_span_singleton_self x))
  have htop (v : V) : U v ∈ (ℂ ∙ U x) ⊔ N := by
    have hv : v ∈ ⨆ γ : C →ₗ[ℝ] ℂ, R.compactCartanWeightSpace d γ := hs.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun y => U y ∈ (ℂ ∙ U x) ⊔ N) _ hv ?_ ?_ ?_
    · intro γ y hy
      by_cases h : γ = ω
      · subst γ
        rw [hl] at hy
        obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
      · exact Submodule.mem_sup_right ((le_iSup₂_of_le (f γ) (mt (@hi γ ω) h)
          le_rfl : R.compactCartanWeightSpace d (f γ) ≤ N) (hU γ y hy))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  refine ⟨U x, fun h => hx (U.injective (h.trans (map_zero U).symm)), le_antisymm ?_ hle⟩
  intro z hz
  obtain ⟨v,rfl⟩ := U.surjective z
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (htop v)
  have hb' : b ∈ B := (eq_sub_of_add_eq' he).symm ▸ B.sub_mem hz (hle ha)
  rw [Submodule.disjoint_def.mp hd b hb' hb, add_zero] at he
  exact he ▸ ha

end RealReductiveGroup

namespace ParabolicPair
variable {P : ParabolicPair R} {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
  {e : (P.splitPart × T) ≃ₗ[ℝ] H} (he : P.IsCartanLeviSplitting e)
  {D : Set (T →ₗ[ℝ] ℂ)} {lam μ : C →ₗ[ℝ] ℂ} {ν ξ : P.ComplexDual} {seed η : T →ₗ[ℝ] ℂ}
  {F : HilbertRepresentation.{v,max u v w} G}
local notation "E" => P.realParabolicTensorFactor (GKModule.toPairModule (hilbertGKModule R F))
local notation "actF" => GKModule.lieAction (hilbertGKModule R F)

/-- Positive roots on the zero Levi lift to positive roots with zero split part. -/
def IsSplitPositiveLift (e : (P.splitPart × T) ≃ₗ[ℝ] H)
    (f : (C →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℝ] ℂ)) (Δ : Set (C →ₗ[ℝ] ℂ)) (D : Set (T →ₗ[ℝ] ℂ)) : Prop :=
  ∀ α ∈ D, ∃ δ ∈ Δ, f δ = joinCartanWeight e 0 α

include he in
theorem IsCartanLeviSplitting.mem_joinCartanWeight {x : (P.splitWeightFactor F ξ).Space}
    (hx : x ∈ P.zeroLevi.compactCartanWeightSpace (P.splitWeightFactor F ξ).lieAction η) :
    (P.splitWeightSpace E ξ).subtype x ∈ R.compactCartanWeightSpace actF (joinCartanWeight e ξ η) := by
  let y : P.splitWeightSpace E ξ := x
  apply R.mem_compactCartanWeightSpace.mpr
  intro z
  obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective z
  have hz : (e (a,t) : R.lieAlgebra) = P.splitLieMap a + P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra t :=
    Subtype.ext (he a t)
  have hs : actF ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap a) y.val = ξ a • y.val :=
    (P.mem_splitWeightSpace E).mp y.property a
  have ht : actF ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra t) y.val = η t • y.val :=
    congrArg (P.splitWeightSpace E ξ).subtype (P.zeroLevi.mem_compactCartanWeightSpace.mp hx t)
  rw [hz, TensorProduct.tmul_add, map_add, LinearMap.add_apply, joinCartanWeight_apply, add_smul, add_comm]
  exact congrArg₂ (· + ·) ht hs

include he in
theorem IsCartanLeviSplitting.splitWeight_line
    (hf : R.IsCartanWeightTransport hc hΔ hh actF f) (hi : Function.Injective f)
    (hm : IsSplitCartanShift e f lam μ ν ξ seed η) (hF : R.IsHilbertBottomFactor Δ (-μ) F) :
    ∃ y : (P.splitWeightFactor F ξ).Space, y ≠ 0 ∧
      P.zeroLevi.compactCartanWeightSpace (P.splitWeightFactor F ξ).lieAction η = ℂ ∙ y := by
  obtain ⟨_,_,x,hx,hs,hl⟩ := hF
  obtain ⟨y,hy,hy'⟩ := hf.line hi hs.1 hx hl
  rw [hm.2] at hy'
  obtain ⟨hξ,hη⟩ := he.mem_splitWeightFactor F (hy'.symm ▸ Submodule.mem_span_singleton_self y)
  let z : P.splitWeightSpace E ξ := ⟨y,hξ⟩
  refine ⟨z, fun h => hy (congrArg Subtype.val h), le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hη)⟩
  intro v hv
  have hw := he.mem_joinCartanWeight (F := F) hv
  rw [hy'] at hw
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
  exact Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext ha⟩

include he in
set_option maxHeartbeats 1400000 in
/-- The layer containing the transported bottom weight has an isolated
lowest line for translation on the zero Levi. -/
theorem IsCartanLeviSplitting.isIsolatedBottomLine_splitWeightFactor [ConnectedSpace G]
    (ht : P.zeroLevi.IsCompactCartan T) (hD : P.zeroLevi.IsPositiveSystem T D)
    (hf : R.IsCartanWeightTransport hc hΔ hh actF f) (hi : Function.Injective f)
    (hp : IsSplitPositiveLift e f Δ D) (hm : IsSplitCartanShift e f lam μ ν ξ seed η)
    (him : ∀ X, (lam X).re = 0) (hd : R.IsDominant C Δ lam)
    (hF : R.IsHilbertBottomFactor Δ (-μ) F) :
    (P.splitWeightFactor F ξ).IsIsolatedBottomLine ht hD seed η := by
  have hl := he.splitWeight_line hf hi hm hF
  let : FiniteDimensional ℂ F.Space := hF.1
  obtain ⟨x,hx,hw,hlx⟩ := hF.2.2
  refine ⟨?_, hl, ?_, ?_⟩
  · apply top_unique
    rw [← he.iSup_splitWeightFactor F hf hw.1 ξ]
    exact iSup₂_le fun γ _ => le_iSup _ γ
  · intro α hα
    obtain ⟨δ,hδ,heq⟩ := hp α hα
    by_contra hn
    obtain ⟨ω,hω,hγω⟩ := (he.splitWeightFactor_ne_bot_iff F ht.1 hf hw.1 ξ _).mp hn
    have hsum : ω + δ = -μ := by
      apply hi
      rw [map_add, hγω, heq, ← joinCartanWeight_add, add_zero, add_assoc, neg_add_cancel,
        add_zero, hm.2]
    obtain ⟨roots,hr,hwt⟩ := hw.2 ω hω
    have hz : (δ :: roots).sum = 0 := by
      rw [List.sum_cons, add_comm]
      apply add_left_cancel (a := -μ)
      rw [← add_assoc, ← hwt, hsum, add_zero]
    have hnil := R.eq_nil_of_positive_root_sum_eq_zero hΔ (roots := δ :: roots) (by
      intro α hα
      rcases List.mem_cons.mp hα with rfl | h
      · exact hδ
      · exact hr _ h) hz
    contradiction
  · intro γ hγ hχ
    obtain ⟨ω,hω,hγω⟩ := (he.splitWeightFactor_ne_bot_iff F ht.1 hf hw.1 ξ γ).mp hγ
    have hshift : f (lam + μ + ω) = joinCartanWeight e (ν + ξ) (seed + γ) := by
      rw [map_add, hm.1, hγω, joinCartanWeight_add]
    obtain ⟨p, -, hp'⟩ := P.realParabolicCenterProjectionFinite
    have hchar := (he.inducedBlockCharacter_eq ht hD p hp' hf hshift).symm
    rw [hχ, he.inducedBlockCharacter_eq ht hD p hp' hf hm.target] at hchar
    obtain ⟨roots, hroots, hwt⟩ := hw.2 ω hω
    have hsum : lam + μ + ω = lam + roots.sum := by rw [hwt]; abel
    rw [hsum] at hchar
    have hnil := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive hc hΔ him hd hroots
      (DFunLike.congr_fun hchar R.traceCasimir)
    rw [hnil, List.sum_nil, add_zero] at hwt
    rw [hwt, hm.2] at hγω
    exact (joinCartanWeight_inj e hγω).2.symm

end ParabolicPair
end Langlands.RealReductive
