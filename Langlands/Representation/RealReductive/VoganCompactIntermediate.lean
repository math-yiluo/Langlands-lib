import Langlands.Representation.RealReductive.VoganMixedParabolic
import Langlands.Representation.RealReductive.VoganCompactTransferFrame
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # The compact algebra paired with the compact Levi group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

theorem RealReductiveGroup.compactTangent_span (R : RealReductiveGroup A G) :
    Submodule.span ℂ {X : R.kAlgebra | ∃ γ, R.compactPair.IsTangent γ X} = ⊤ := by
  apply top_unique
  intro X _
  have hm := R.harishChandraPair_isCompatible.kAlgebra_le_span_tangent _ X.property
  let U := {X : R.kAlgebra | ∃ γ, R.compactPair.IsTangent γ X}
  have hle : X.val ∈ (Submodule.span ℂ U).map R.kAlgebra.toSubmodule.subtype := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ hm
    rintro Y ⟨γ,hγ⟩
    exact ⟨⟨Y,R.harishChandraPair_isCompatible.tangent_mem_kAlgebra γ Y hγ⟩,⟨γ,hγ⟩,rfl⟩
  obtain ⟨Y,hY,he⟩ := hle
  exact (show Y = X from Subtype.ext he) ▸ hY

namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R)
local notation "L" => Q.levi.group
local notation "B" => Q.levi.group.maximalCompact
local notation "j" => Q.levi.compactInclusion
local notation "ι" => Q.compactLieInclusion

theorem compactLieInclusion_ad (k : B) (X : (L).kAlgebra) :
    ι ((L).compactPair.ad k X) = R.compactPair.ad (j k) (ι X) :=
  Subtype.ext (Q.levi.map_pairAdjoint k X.val)

/-- The pair $(\mathfrak k,L\cap K)$, with tangent curves from the Levi. -/
def compactIntermediatePair : HarishChandraPair (B) R.kAlgebra where
  kAlgebra := Q.compactLieInclusion.range
  realForm := R.compactPair.realForm
  ad := R.compactPair.ad.comp (j)
  ad_lie k := R.compactPair.ad_lie (j k)
  ad_mem_kAlgebra k := by
    rintro _ ⟨X,rfl⟩
    exact ⟨_,Q.compactLieInclusion_ad k X⟩
  IsTangent γ X := ∃ Y, ι Y = X ∧ (L).compactPair.IsTangent γ Y

local notation "D" => Q.compactIntermediatePair

theorem compactIntermediate_tangent {γ : ℝ → B} {X : R.kAlgebra} (h : (D).IsTangent γ X) :
    R.IsPairTangent (fun t => j (γ t)) X.val := by
  obtain ⟨Y,rfl,hY⟩ := h
  exact Q.leviSection_isGeometric.2 γ Y.val hY

theorem compactIntermediate_compatible : (D).IsCompatible := by
  have h := R.harishChandraPair_isCompatible
  have hl := (L).harishChandraPair_isCompatible
  refine ⟨h.zero_mem_realForm,fun X hx Y hy => h.add_mem_realForm X.val hx Y.val hy,
    fun r X hx => h.smul_mem_realForm r X.val hx,fun X hx Y hy => h.lie_mem_realForm X.val hx Y.val hy,
    ?_,fun X hx hi => Subtype.ext (h.eq_zero_of_I_smul_mem_realForm X.val hx hi),
    fun k X hx => h.ad_mem_realForm (j k) X.val hx,?_,?_,?_,?_,?_,?_⟩
  · apply top_unique
    rw [← R.compactTangent_span]
    refine Submodule.span_mono ?_
    rintro X ⟨γ,hγ⟩
    exact h.tangent_mem_realForm γ X.val hγ
  · rintro γ _ ⟨Y,rfl,hY⟩
    exact hl.tangent_zero γ Y.val hY
  · rintro γ _ ⟨Y,rfl,_⟩
    exact ⟨Y,rfl⟩
  · intro γ X hX
    exact h.tangent_mem_realForm (fun t => j (γ t)) X.val (Q.compactIntermediate_tangent hX)
  · rintro _ ⟨X,rfl⟩
    have hu : X ∈ Submodule.span ℂ {Y : (L).kAlgebra | ∃ γ, (L).compactPair.IsTangent γ Y} := by
      rw [(L).compactTangent_span]; trivial
    induction hu using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨γ,hγ⟩ := hy
      exact Submodule.subset_span ⟨γ,Y,rfl,hγ⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ hh => rw [map_smul]; exact Submodule.smul_mem _ a hh
  · rintro γ _ ⟨X,rfl,hX⟩ k
    exact ⟨_,Q.compactLieInclusion_ad k X,hl.tangent_conj γ X.val hX k⟩
  · intro γ X hX Y l
    obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (p := R.kAlgebra.toSubmodule) l
    rw [← hφ]
    exact h.hasDerivAt_ad (fun t => j (γ t)) X.val (Q.compactIntermediate_tangent hX) Y.val φ

/-- The inclusion of the compact algebra at fixed compact Levi group. -/
def compactIntermediateInclusion : (D).RelativePairHom Q.intermediatePair where
  groupHom := MonoidHom.id _
  lieHom := R.kAlgebra.incl
  map_kAlgebra := by rintro _ ⟨X,rfl⟩; exact ⟨X.val,X.property,rfl⟩
  map_ad _ _ := rfl

theorem compactIntermediateInclusion_isGeometric : Q.compactIntermediateInclusion.IsGeometric :=
  ⟨continuous_id,fun _ _ h => Q.compactIntermediate_tangent h⟩

/-- Restriction of the compact group to the Levi, keeping the compact algebra. -/
def compactZuckermanMap : (D).RelativePairHom R.compactPair where
  groupHom := j
  lieHom := LieHom.id
  map_kAlgebra _ _ := LieSubalgebra.mem_top _
  map_ad _ _ := rfl

theorem compactZuckermanMap_isGeometric : Q.compactZuckermanMap.IsGeometric :=
  ⟨Q.levi.continuous_compactInclusion,fun _ _ h => Q.compactIntermediate_tangent h⟩

end VoganThetaParabolic
end Langlands.RealReductive
