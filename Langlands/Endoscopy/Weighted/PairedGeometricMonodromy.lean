import Langlands.Endoscopy.Weighted.DiagonalSplitConstants
import Langlands.Endoscopy.Weighted.PairedCharacterInflation
import Langlands.Galois.RestrictAlongTower

/-! # Geometric monodromy of the paired finite lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

namespace CharacterCohomology
universe u
variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Algebra k (SeparableClosure K)] [IsScalarTower k K (SeparableClosure K)]
local notation "Ω" => SeparableClosure K
local notation "C" => separableClosure k Ω

/-- Restriction to the separable constants in the given separable closure. -/
def onConstants : Gal(Ω/K) →* Gal(C/k) :=
  (AlgEquiv.restrictNormalHom C).comp (AlgEquiv.restrictScalarsHom k)

/-- The geometric absolute Galois group, inside the arithmetic group. -/
def geometricGroup : Subgroup Gal(Ω/K) := (onConstants k K).ker

theorem compact_geometricGroup : CompactSpace (geometricGroup k K) := by
  have hc : Continuous (onConstants k K) :=
    Langlands.FieldTheory.continuous_restrictNormalHom_of_tower C
  have he : IsClosed (geometricGroup k K : Set Gal(Ω/K)) :=
    isClosed_eq hc continuous_const
  exact isCompact_iff_compactSpace.mp he.isCompact

variable {K} {N : Type u} [Field N] [Algebra K N] [IsGalois K N]
    (j : N →ₐ[K] SeparableClosure K)

/-- Restriction to a finite splitting field through the chosen embedding. -/
def restriction : Gal(Ω/K) →* Gal(N/K) := by
  let _ : Algebra N Ω := j.toRingHom.toAlgebra
  have : IsScalarTower K N Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact AlgEquiv.restrictNormalHom N

variable [Algebra k N] [IsScalarTower k K N]

/-- The arithmetic action on the splitting field and the action on constants
can be prescribed independently when the splitting field has no new constants. -/
theorem independent (h : algebraicClosure k N = ⊥) :
    Function.Surjective ((restriction j).prod (onConstants k K)) := by
  let _ : Algebra N Ω := j.toRingHom.toAlgebra
  have : IsScalarTower K N Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsScalarTower k N Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply K N Ω,
      ← IsScalarTower.algebraMap_apply k K Ω]
  have : IsGalois N Ω := IsGalois.tower_top_of_isGalois K N Ω
  have hsep : separableClosure k N = ⊥ := by
    apply bot_unique
    intro a ha
    exact h.le (mem_algebraicClosure_iff'.mpr (IsSeparable.isIntegral (mem_separableClosure_iff.mp ha)))
  rintro ⟨g, c⟩
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
  obtain ⟨τ, hτ⟩ := Langlands.FieldTheory.restrictNormalHom_surjective_of_separableClosure_eq_bot
    C hsep ((onConstants k K σ)⁻¹ * c)
  have he : restriction j (τ.restrictScalars K) = 1 := by
    apply AlgEquiv.ext
    intro a
    apply (algebraMap N Ω).injective
    exact ((τ.restrictScalars K).restrictNormal_commutes N a).trans (τ.commutes a)
  have hc : onConstants k K (τ.restrictScalars K) = (onConstants k K σ)⁻¹ * c := hτ
  refine ⟨σ * τ.restrictScalars K, Prod.ext ?_ ?_⟩
  · change restriction j (σ * _) = g
    rw [map_mul, he, mul_one]
    exact hσ
  · change onConstants k K (σ * _) = c
    rw [map_mul, hc, mul_inv_cancel_left]

theorem geometric_surjective (h : algebraicClosure k N = ⊥) :
    Function.Surjective ((restriction j).comp (geometricGroup k K).subtype) := by
  intro g
  obtain ⟨σ, hσ⟩ := independent k j h (g, 1)
  exact ⟨⟨σ, congrArg Prod.snd hσ⟩, congrArg Prod.fst hσ⟩

variable {D : BasedDatum}

/-- Integral relations from the action of the geometric subgroup alone. -/
def geometricRelations (ρ : Gal(N/K) →* D.datum.Aut) : AddSubgroup D.Y :=
  centerRelations D ((absolute ρ j).comp (geometricGroup k K).subtype) ∅

/-- Continuous character cohomology over the geometric function field. -/
abbrev GeometricClasses (ρ : Gal(N/K) →* D.datum.Aut) :=
  ContinuousClasses ((absolute ρ j).comp (geometricGroup k K).subtype)

theorem geometric_equations (ρ : Gal(N/K) →* D.datum.Aut) (h : algebraicClosure k N = ⊥) :
    centerRelations D ((absolute ρ j).comp (geometricGroup k K).subtype) ∅ =
      centerRelations D ρ ∅ := by
  let π := (restriction j).comp (geometricGroup k K).subtype
  have hs : Function.Surjective π := geometric_surjective k j h
  have he : {z | ∃ (g : geometricGroup k K) (y : D.Y),
       z = y - (ρ (π g)).coweightEquiv.symm y} =
      {z | ∃ (g : Gal(N/K)) (y : D.Y), z = y - (ρ g).coweightEquiv.symm y} := by
    ext z
    constructor
    · rintro ⟨g,y,hg⟩
      exact ⟨π g,y,hg⟩
    · rintro ⟨g,y,hg⟩
      obtain ⟨s, rfl⟩ := hs g
      exact ⟨s,y,hg⟩
  unfold centerRelations
  rw [← he]
  rfl

theorem card_geometric [FiniteDimensional K N] (ρ : Gal(N/K) →* D.datum.Aut)
    (h : algebraicClosure k N = ⊥) :
    Nat.card (ContinuousClasses ((absolute ρ j).comp (geometricGroup k K).subtype)) =
      Nat.card (ContinuousClasses (absolute ρ j)) := by
  have := compact_geometricGroup k K
  rw [card_absolute]
  apply card_continuous ρ _ (geometric_surjective k j h)
  let _ : Algebra N Ω := j.toRingHom.toAlgebra
  have : IsScalarTower K N Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact (IsLocallyConstant.of_discrete (id : Gal(N/K) → Gal(N/K))).comp_continuous
    ((Cover.continuous_restrictNormalHom_of_finiteDimensional K N Ω).comp continuous_subtype_val)

end CharacterCohomology
namespace PairedCut.JointLift
open CharacterCohomology
universe u
variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
    {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
    {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
    {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} (G : JointLift D x)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first)
    (he : InvariantFrame ρ.first e)
    {Z : ToralPoint A (SeparableClosure F)} {a m : ℕ} {J : D.Jet Z a}
    (hx : J.Sections m x) (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    [CharP F p] (j : G.first.T →ₐ[G.fields.F] SeparableClosure G.fields.F)

local notation "ρ₁" => G.first.lift.descent.datumAction
local notation "ρ₂" => G.second.descent.datumAction

omit [Fact p.Prime] in
include hx hw in
theorem constants_eq_bot : algebraicClosure D.k G.first.T = ⊥ := by
  have : CharP D.k p := (algebraMap D.k F).charP (algebraMap D.k F).injective p
  apply G.first.constant_field hx
  rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff D.k p]

include hx hw in
theorem geometric_relations (hp : ψ.LatticeCompatible p) :
    geometricRelations D.k j ρ₁ = (G.relations₁ hd he).equations ∧
    geometricRelations D.k j ρ₂ = (G.relations₂ hd he hp).equations :=
  ⟨geometric_equations D.k j ρ₁ (G.constants_eq_bot hx hw),
    geometric_equations D.k j ρ₂ (G.constants_eq_bot hx hw)⟩

include hx hw in
theorem geometric_orders (hp : ψ.LatticeCompatible p) :
    Nat.card (GeometricClasses D.k j ρ₁) = (G.relations₁ hd he).order ∧
    Nat.card (GeometricClasses D.k j ρ₂) = (G.relations₂ hd he hp).order := by
  obtain ⟨ha, hb⟩ := G.character_orders hd he hp j
  exact ⟨(card_geometric D.k j ρ₁ (G.constants_eq_bot hx hw)).trans ha,
    (card_geometric D.k j ρ₂ (G.constants_eq_bot hx hw)).trans hb⟩

end PairedCut.JointLift
end Langlands.Endoscopy.Weighted
