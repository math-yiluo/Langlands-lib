import Langlands.Representation.Archimedean.CoverMinimalSchwartzPreimages
import Langlands.Representation.Archimedean.CoverOppositeChamberComparison

/-! # Holomorphic Schwartz preimages for a minimal pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive MeasureTheory Set
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

local notation "Pᵣ" => P.ambientRegularPair
local notation "K" => R.coverMaximalCompact p

/-- The inducing representation on the same lifted Levi for the ambient-regular pair. -/
def ambientRegularPairRepresentation : (Pᵣ).coverM p →* (V →L[ℂ] V) := σ

local notation "σᵣ" => ambientRegularPairRepresentation p P σ

private def restrictToCompact (S : Submodule ℂ (E → V)) : S →ₗ[ℂ] (K → V) where
  toFun F k := F.val (k : E)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev sectionTopology (S : Submodule ℂ (E → V)) : TopologicalSpace S :=
  ⨅ w : List R.lieAlgebra, TopologicalSpace.induced
    (fun F : S => UniformFun.ofFun (fun k : K =>
      iteratedRightDerivative (R.coverOneParameter p) w F.val (k : E)))
    inferInstance

private abbrev restrictionTopology (S : Submodule ℂ (E → V)) :
    TopologicalSpace (restrictToCompact (R := R) p S).range :=
  TopologicalSpace.coinduced (restrictToCompact (R := R) p S).rangeRestrict
    (sectionTopology (R := R) p S)

private def restrictionCongr {S T : Submodule ℂ (E → V)} (h : S = T) :
    (restrictToCompact (R := R) p S).range ≃ₗ[ℂ] (restrictToCompact (R := R) p T).range :=
  LinearEquiv.ofEq _ _ (congrArg (fun A => (restrictToCompact (R := R) p A).range) h)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem restrictionCongr_apply {S T : Submodule ℂ (E → V)} (h : S = T)
    (v : (restrictToCompact (R := R) p S).range) (k : K) :
    (restrictionCongr (R := R) p h v).val k = v.val k :=
  congrFun (LinearEquiv.coe_ofEq_apply (congrArg (fun A => (restrictToCompact (R := R) p A).range) h) v) k

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem restrictionCongr_symm_apply {S T : Submodule ℂ (E → V)} (h : S = T)
    (v : (restrictToCompact (R := R) p T).range) (k : K) :
    ((restrictionCongr (R := R) p h).symm v).val k = v.val k :=
  restrictionCongr_apply (R := R) p h.symm v k

omit [IsTopologicalGroup E] in
private theorem continuous_restrictionCongr {S T : Submodule ℂ (E → V)} (h : S = T) :
    Continuous[restrictionTopology (R := R) p S, restrictionTopology (R := R) p T]
      (restrictionCongr (R := R) p h) := by
  subst T
  exact @continuous_id _ (restrictionTopology (R := R) p S)

omit [IsTopologicalGroup E] in
private theorem ambientRegularPair_inducedSmooth_eq (ν : P.ComplexDual) :
    (Pᵣ).inducedSmooth p σᵣ ν = P.inducedSmooth p σ ν :=
  P.ambientRegularPair_inducedSmooth p σ ν

private def ambientRegularPair_compactLinearEquiv :
    InducedFamilyCompactPicture p P σ ≃ₗ[ℂ] InducedFamilyCompactPicture p Pᵣ σᵣ :=
  restrictionCongr (R := R) p (ambientRegularPair_inducedSmooth_eq p P σ 0).symm

/-- View a compact restriction as a compact restriction for the ambient-regular pair.
Changing the regular element within the chamber preserves the sections and all their
compact derivative coordinates. -/
def ambientRegularPairCompactPicture :
    InducedFamilyCompactPicture p P σ →L[ℂ] InducedFamilyCompactPicture p Pᵣ σᵣ where
  toLinearMap := (ambientRegularPair_compactLinearEquiv p P σ).toLinearMap
  cont := continuous_restrictionCongr (R := R) p (ambientRegularPair_inducedSmooth_eq p P σ 0).symm

omit [IsTopologicalGroup E] in
private theorem ambientRegularPairCompactPicture_apply
    (v : InducedFamilyCompactPicture p P σ) (k : K) :
    ambientRegularPairCompactPicture p P σ v k = v k :=
  restrictionCongr_apply (R := R) p (ambientRegularPair_inducedSmooth_eq p P σ 0).symm v k

omit [IsTopologicalGroup E] in
private theorem ambientRegularPair_compactLinearEquiv_symm_apply
    (v : InducedFamilyCompactPicture p Pᵣ σᵣ) (k : K) :
    (ambientRegularPair_compactLinearEquiv p P σ).symm v k = v k :=
  restrictionCongr_symm_apply (R := R) p (ambientRegularPair_inducedSmooth_eq p P σ 0).symm v k

set_option maxHeartbeats 1400000 in
private def ambientRegularPair_compactIntertwiner :
    (inducedFamilyCompactAction p Pᵣ σᵣ).IntertwiningMap
      (inducedFamilyCompactAction p P σ) where
  toLinearMap := (ambientRegularPair_compactLinearEquiv p P σ).symm.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext k
    let e := (ambientRegularPair_compactLinearEquiv p P σ).symm
    change e (inducedFamilyCompactAction p Pᵣ σᵣ g v) k = e v (g⁻¹ * k)
    rw [ambientRegularPair_compactLinearEquiv_symm_apply, ambientRegularPair_compactLinearEquiv_symm_apply]
    rfl

private def originalInducedSection (ν : P.ComplexDual) :
    (Pᵣ).inducedSmooth p σᵣ ν ≃ₗ[ℂ] P.inducedSmooth p σ ν :=
  LinearEquiv.ofEq _ _ (ambientRegularPair_inducedSmooth_eq p P σ ν)

omit [IsTopologicalGroup E] in
private theorem originalInducedSection_apply {ν : P.ComplexDual}
    (ξν : (Pᵣ).inducedSmooth p σᵣ ν) (g : E) :
    (originalInducedSection p P σ ν ξν).val g = ξν.val g := rfl

set_option maxHeartbeats 1400000 in
private theorem realizes_originalInducedSection {ν : P.ComplexDual}
    (ξ : inducedFamilyKFinite p Pᵣ σᵣ) (ξν : (Pᵣ).inducedSmooth p σᵣ ν)
    (hξν : RealizesInducedFamilyVector p Pᵣ σᵣ ξν ξ.val) :
    RealizesInducedFamilyVector p P σ (originalInducedSection p P σ ν ξν)
      (FiniteVectors.map (ambientRegularPair_compactIntertwiner p P σ) ξ).val := by
  funext k
  change (originalInducedSection p P σ ν ξν).val k =
    (ambientRegularPair_compactLinearEquiv p P σ).symm ξ.val k
  rw [originalInducedSection_apply, ambientRegularPair_compactLinearEquiv_symm_apply]
  exact congrFun hξν k

omit [IsTopologicalGroup E] in
private theorem integrated_originalInducedSection [MeasurableSpace E] (μ : Measure E)
    {ν : P.ComplexDual} (ξν : (Pᵣ).inducedSmooth p σᵣ ν)
    (f : CoverSchwartzSpace R p μ) (v : InducedFamilyCompactPicture p P σ)
    (h : IsIntegratedInducedFamilyAction p Pᵣ σᵣ μ f ξν
      (ambientRegularPairCompactPicture p P σ v)) :
    IsIntegratedInducedFamilyAction p P σ μ f (originalInducedSection p P σ ν ξν) v := by
  intro k
  have hintegrand :
      (fun g : E => f.val g • (originalInducedSection p P σ ν ξν).val (g⁻¹ * k)) =
        fun g => f.val g • ξν.val (g⁻¹ * k) :=
    funext fun g => congrArg (fun a => f.val g • a) (originalInducedSection_apply p P σ ξν (g⁻¹ * k))
  change Integrable _ μ ∧ (∫ g, f.val g • (originalInducedSection p P σ ν ξν).val (g⁻¹ * k) ∂μ) = v k
  rw [hintegrand]
  obtain ⟨hint, hval⟩ := h k
  exact ⟨hint, hval.trans (ambientRegularPairCompactPicture_apply p P σ v k)⟩

private theorem continuousOn_precompose_compactInput
    {Λ X Y S : Type*} [TopologicalSpace Λ] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] {U : Set Λ}
    (F : Λ → Y → S) (e : X → Y) (he : Continuous e)
    (hF : ContinuousOn (fun x : Λ × Y => F x.1 x.2) (U ×ˢ univ)) :
    ContinuousOn (fun x : Λ × X => F x.1 (e x.2)) (U ×ˢ univ) :=
  hF.comp' (continuous_fst.prodMk (he.comp continuous_snd)).continuousOn
    (fun _ hx => ⟨hx.1, mem_univ _⟩)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Changing the ambient regular element within the chamber preserves the holomorphic
Schwartz preimage conclusion, including its compact-finite generator. -/
theorem hasHolomorphicSchwartzPreimages_of_ambientRegularPair
    (h : HasHolomorphicSchwartzPreimages p Pᵣ σᵣ) : HasHolomorphicSchwartzPreimages p P σ := by
  let : MeasurableSpace E := borel E
  intro μ hμ Q hQ
  obtain ⟨ξ, U, F, hU, hQU, hcont, hhol, hI⟩ := h μ hμ Q hQ
  let e := ambientRegularPairCompactPicture p P σ
  let T := ambientRegularPair_compactIntertwiner p P σ
  refine ⟨FiniteVectors.map T ξ, U, fun ν => (F ν).comp e, hU, hQU, ?_, fun v => hhol (e v), ?_⟩
  · exact continuousOn_precompose_compactInput (fun ν y => F ν y) e e.continuous hcont
  · intro ν hν
    obtain ⟨ξν, hξν, haction⟩ := hI ν hν
    exact ⟨originalInducedSection p P σ ν ξν, realizes_originalInducedSection p P σ ξ ξν hξν,
      fun v => integrated_originalInducedSection p P σ μ ξν _ v (haction (e v))⟩

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Holomorphic Schwartz preimages exist for the normalized induction from any
minimal pair on a finite central cover. -/
theorem hasHolomorphicSchwartzPreimages_of_minimal
    (τ : P.coverM p →* (W →L[ℂ] W)) (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (hτ : IsAdmissibleUnitaryInducingData p P τ) :
    HasHolomorphicSchwartzPreimages p P τ :=
  hasHolomorphicSchwartzPreimages_of_ambientRegularPair p P τ
    (hasHolomorphicSchwartzPreimages_of_minimal_ambientRegular p Pᵣ
      (ambientRegularPairRepresentation p P τ) hp
      (P.isMinimalParabolicPair_ambientRegularPair hP) P.isAmbientRegular_ambientRegularPair hτ)

end Langlands.Archimedean
