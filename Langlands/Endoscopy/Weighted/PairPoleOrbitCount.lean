import Langlands.Endoscopy.Weighted.PairPoleNormalization

/-! # Counting the distinguished class by simple-pole residues -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000


namespace LocalLieFamily.PairPositions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
open scoped Classical ENNReal
namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates) {X : Type*} (res : PoleParameter F → X)
    (he : ∀ s t, res s = res t ↔ 0 ≤ LocalField.algebraicExtensionAddValuation F
      (SeparableClosure F) ((t.unit.val - s.unit.val : inertiaFixedField F) : SeparableClosure F))
    (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hv : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root i)) = 1)
    (R : U.StabilizerTorus b (U.distinguished b))
local notation "o" => U.distinguished b

/-- Values of the residue coordinate on simple poles fixed modulo integral points. -/
def poleResidues : Set X := res '' D₀.fixedPoles

local notation "Node" => PLift ((o) ∈ P.torusSupport)

include he hu hv in
theorem residue_representatives :
    ∃ x : (Node) ⊕ (D₀.poleResidues res) → G₀,
      CosetRepresentatives (P.translation R) (K₀) (P.positions (o)) x := by
  have hp (j : D₀.poleResidues res) : ∃ s ∈ D₀.fixedPoles, res s = j.val := j.property
  choose s hs hr using hp
  have hn (j : Node) : ∃ a ∈ T₀, a ∈ P.positions (o) := j.down
  choose a ha hm using hn
  refine ⟨Sum.elim a (fun j => D₀.lower (s j)), ?_, ?_, ?_⟩
  · rintro (j|j)
    · exact hm j
    · exact hs j
  · intro w hw
    obtain ⟨z, hz, h⟩ := D₀.cases_of_mem (o) hw
    rcases h with ⟨ht, hk⟩ | ⟨u, ht, hk⟩
    · let j : Node := ⟨⟨z, hz, ht⟩⟩
      obtain ⟨l, hl⟩ := D₀.torus_cover R hu hz (ha j) ht (hm j)
      exact ⟨Sum.inl j, l, _, coset_trans hl hk, (mul_inv_cancel_left _ _).symm⟩
    · obtain ⟨t, ht', l, hl⟩ := D₀.normalize_lower hu hv R hz u ht
      let j : D₀.poleResidues res := ⟨res t, t, ht', rfl⟩
      have hk' : (D₀.lower (s j))⁻¹ * D₀.lower t ∈ K₀ := by
        have hst := (D₀.lower_fibre 1 (s j) t).mpr ((he (s j) t).mp (hr j))
        simpa only [one_mul] using hst
      have hkj := coset_trans (coset_mul_left (P.translation R l) hk') (coset_trans hl hk)
      exact ⟨Sum.inr j, l, _, hkj, (mul_inv_cancel_left _ _).symm⟩
  · intro j j' l k hk h
    have heq {v w : G₀} (hw : w = P.translation R l * v * k) :
        (P.translation R l * v)⁻¹ * w ∈ K₀ := by
      rwa [hw, inv_mul_cancel_left]
    have hh := heq h
    have ht : P.translation R l ∈ T₀ := P.translation_mem R l
    rcases j with j|j <;> rcases j' with j'|j'
    · exact congrArg Sum.inl (Subsingleton.elim j j')
    · exact (D₀.lower_disjoint ((T₀).mul_mem ht (ha j)) (T₀).one_mem (s j')
        (by rw [one_mul]; exact hh)).elim
    · exact (D₀.lower_disjoint (ha j') ht (s j) (coset_symm hh)).elim
    · have hs' := (D₀.lower_separate R (s j) (s j') l hh).2
      exact congrArg Sum.inr (Subtype.ext ((hr j).symm.trans (((he _ _).mpr hs').trans (hr j'))))

include he hu hv in
theorem count_distinguished (h : U.Normalized) :
    U.baseCosetCount h b (o) =
      (((if (o) ∈ P.torusSupport then 1 else 0 : ENat) + ENat.card (D₀.poleResidues res) : ENat) : ℝ≥0∞) := by
  let T := U.stabilizerTorus b (o)
  obtain ⟨_, hx⟩ := D₀.residue_representatives res he hu hv T
  have hn : ENat.card (Node) = if (o) ∈ P.torusSupport then 1 else 0 := by
    split
    · rename_i ht
      exact ENat.card_eq_one_iff_unique.mpr ⟨⟨⟨⟨ht⟩⟩, fun _ => Subsingleton.elim _ _⟩⟩
    · rename_i ht
      let : IsEmpty (Node) := ⟨fun j => ht j.down⟩
      simp
  rw [P.count h (o) T hx, ENat.card_sum, hn]

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
