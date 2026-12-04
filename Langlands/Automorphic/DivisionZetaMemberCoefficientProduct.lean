import Langlands.Automorphic.DivisionMemberRankOneZetaCoefficient
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.TraceFormula.RestrictedTensor.UnitSpaceTailCoefficients

/-! # Choosing factorizable coefficients of the adelic summands -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.RestrictedTensor
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation:max "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation:max "Gp" p:max => PlaceGroupPoints F G (Sum.inr p)
local notation:max "Ad" => AdelicGroupPoints F G
local notation:max "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation:max "inc" p:max => ofPlace F G (Sum.inr p)

private local instance localPointTotallyDisconnectedPre (p : FinitePlace F) :
    TotallyDisconnectedSpace (PlaceGroupPoints F G (Sum.inr p)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

variable (hG : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)))
  (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F
    (FiniteAlgebraUnits.groupScheme (Module.finBasis F A))))) [CompleteSpace T]
  (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction F
      (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) centralSplitTorusCharacter hG) T)

local notation:max "RbG" => Rb F G hG
local notation:max "P" => restrictAction RbG T (summand_invariant F G hG T hT)

/-- A norm-preserving representation as an action by continuous operators. -/
private theorem exists_operator_action {Γ H : Type} [Monoid Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Representation ℂ Γ H)
    (hσn : ∀ a x, ‖σ a x‖ = ‖x‖) :
    ∃ τ : Γ →* (H →L[ℂ] H), ∀ a x, τ a x = σ a x := by
  let τ : Γ →* (H →L[ℂ] H) :=
    { toFun := Langlands.Analysis.isometricOperator σ hσn
      map_one' := ContinuousLinearMap.ext fun x => by
        change σ 1 x = x
        rw [map_one]
        rfl
      map_mul' := fun a b => ContinuousLinearMap.ext fun x => by
        change σ (a * b) x = σ a (σ b x)
        rw [map_mul]
        rfl }
  exact ⟨τ, fun _ _ => rfl⟩

/-- A nonzero isometry with values in a closed subspace, as a bounded operator into it. -/
private theorem exists_codRestrict_isometry {E H : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (T : Submodule ℂ E) (f : H →ₗᵢ[ℂ] E) (hfT : ∀ v, f v ∈ T) :
    ∃ j : H →L[ℂ] T, j ≠ 0 ∧ ∀ x, (j x : E) = f x := by
  let fT : H →ₗᵢ[ℂ] T :=
    { toLinearMap := f.toLinearMap.codRestrict T hfT
      norm_map' := f.norm_map }
  refine ⟨fT.toContinuousLinearMap, fun hj => ?_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h0 := congrArg (fun J : H →L[ℂ] T => J x) hj
  have h1 : fT x = fT 0 := by
    rw [map_zero]
    exact h0
  exact hx (fT.injective h1)

/-- An isometry onto a closed subspace intertwining `τ` with the restriction of `B` gives the
coefficient of `B` at the image vector as the coefficient of `τ`. -/
private theorem inner_isotypy_factor {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Submodule ℂ E} (I : K ≃ₗᵢ[ℂ] M)
    {A : M →L[ℂ] M} (B : E →L[ℂ] E) (τ : K →L[ℂ] K) (hI : ∀ x, I (τ x) = A (I x))
    (hA : ∀ z : M, (A z : E) = B z) (v : K) :
    inner ℂ ((I v : M) : E) (B ((I v : M) : E)) = inner ℂ v (τ v) := by
  rw [← hA, ← Submodule.coe_inner, ← hI, I.inner_map_map]

set_option backward.isDefEq.respectTransparency true in
/-- The archimedean representation preserves norms, through its isometric embedding. -/
private theorem archimedean_norm (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H) (f : H →ₗᵢ[ℂ] L₂)
    (hfInt : ∀ a v, f (σ a v) = RbG (ofInfinite F G a) (f v))
    (a : InfiniteAdelicGroupPoints F G) (x : H) : ‖σ a x‖ = ‖x‖ := by
  rw [← f.norm_map (σ a x), hfInt a x, norm_Rb F G hG _ (f x), f.norm_map]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
/-- An operator form of the archimedean representation intertwines into the summand. -/
private theorem archimedean_intertwining (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (f : H →ₗᵢ[ℂ] L₂) (hfInt : ∀ a v, f (σ a v) = RbG (ofInfinite F G a) (f v))
    (τ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H)) (hτσ : ∀ a x, τ a x = σ a x)
    (j : H →L[ℂ] T) (hjf : ∀ x, (j x : L₂) = f x) (a : InfiniteAdelicGroupPoints F G) (x : H) :
    j (τ a x) = P (ofInfinite F G a) (j x) := by
  have hPval (b : Ad) (y : T) : ((P b y : T) : L₂) = RbG b (y : L₂) := rfl
  apply Subtype.ext
  rw [hPval, hjf, hjf, hτσ, hfInt]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 6000000 in
/-- An irreducible archimedean representation embedded isometrically and equivariantly in the
summand gives a norm-preserving operator action with a nonzero intertwiner into the summand. -/
private theorem exists_archimedean_occurrence
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (hσ : Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤)
    (f : H →ₗᵢ[ℂ] L₂) (hfT : ∀ v, f v ∈ T)
    (hfInt : ∀ a v, f (σ a v) = RbG (ofInfinite F G a) (f v)) :
    ∃ τ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H),
      (∀ a x, τ a x = σ a x) ∧ (∀ a x, ‖τ a x‖ = ‖x‖) ∧
      Langlands.Archimedean.IsTopologicallyIrreducible τ ∧
      ∃ j : H →L[ℂ] T, j ≠ 0 ∧ ∀ a x, j (τ a x) = P (ofInfinite F G a) (j x) := by
  have hσnorm := archimedean_norm hG H σ f hfInt
  obtain ⟨τ, hτσ⟩ := exists_operator_action σ hσnorm
  obtain ⟨v₀, _, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ.2.1
  have : Nontrivial H := ⟨⟨v₀, 0, hv₀⟩⟩
  have hτ : Langlands.Archimedean.IsTopologicallyIrreducible τ :=
    ⟨inferInstance, fun W hc hi => hσ.2.2.2 W le_top hc fun g x hx => hτσ g x ▸ hi g x hx⟩
  obtain ⟨j, hj₀, hjf⟩ := exists_codRestrict_isometry T f hfT
  exact ⟨τ, hτσ, fun a x => (hτσ a x).symm ▸ hσnorm a x, hτ, j, hj₀,
    archimedean_intertwining hG T hT H σ f hfInt τ hτσ j hjf⟩

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

private local instance coefficientProductUnitsAffine {k₀ C₀ : Type} [Field k₀] [Ring C₀]
    [Algebra k₀ C₀] {n : ℕ} (b : Module.Basis (Fin n) k₀ C₀) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

private local instance coefficientProductUnitsSmooth {k₀ C₀ : Type} [Field k₀] [Ring C₀]
    [Algebra k₀ C₀] {n : ℕ} (b : Module.Basis (Fin n) k₀ C₀) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

private local instance localPointTotallyDisconnected (p : FinitePlace F) :
    TotallyDisconnectedSpace (PlaceGroupPoints F G (Sum.inr p)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

set_option genSizeOfSpec false in
set_option maxHeartbeats 2000000 in
/-- A local smooth model of the summand, with its occurrence in the actual Hilbert space. -/
structure DivisionZetaFiniteOccurrence (p : FinitePlace F) where
  V : Type
  [instAdd : AddCommGroup V]
  [instModule : Module ℂ V]
  model : Representation ℂ (Gp p) V
  admissible : IsAdmissible model
  irreducible : model.IsIrreducible
  inclusion : V →ₗ[ℂ] T
  inclusion_ne_zero : inclusion ≠ 0
  intertwines : ∀ g v, inclusion (model g v) = P (inc p g) (inclusion v)

attribute [instance] DivisionZetaFiniteOccurrence.instAdd DivisionZetaFiniteOccurrence.instModule

/-- Every finite place has a local occurrence in the summand. -/
theorem nonempty_divisionZetaFiniteOccurrence (p : FinitePlace F) :
    Nonempty (DivisionZetaFiniteOccurrence hG T hT p) := by
  obtain ⟨V, _, _, ρ₀, hρ, hirr, j, hj₀, hj⟩ :=
    exists_finite_factor F G hG T hT finitePlaceFactorOccurrence p
  exact ⟨⟨V, ρ₀, hρ, hirr, j, hj₀, hj⟩⟩

variable (localModel : ∀ p : FinitePlace F, DivisionZetaFiniteOccurrence hG T hT p)
  (U : ∀ p : FinitePlace F,
    OpenSubgroup (PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (Sum.inr p)))
  (hUc : ∀ p, IsCompact
    (U p : Set (PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (Sum.inr p)))) (S : Finset (FinitePlace F))

local notation:max "localHaar" => fun p : FinitePlace F => (Measure.haar : Measure (Gp p))
local notation:max "ρ" p:max => DivisionZetaFiniteOccurrence.model (localModel p)

/-- A choice of the two quotient vectors and normalized local coefficients realizing
one prescribed archimedean matrix coefficient. -/
def DivisionZetaMemberCoefficientProductStatement : Prop :=
  (∀ p, p ∉ S → Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1) →
  (∀ a : Ad, ∀ᶠ p : FinitePlace F in cofinite, atPlace F G (.inr p) a ∈ U p) →
  tailProjection U P S ≠ 0 →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H),
    Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤ →
    ∀ f : H →ₗᵢ[ℂ] L₂, (∀ v, f v ∈ T) →
      (∀ a v, f (σ a v) = RbG (ofInfinite F G a) (f v)) → ∀ v : H,
      ∃ (ψ : ∀ p : FinitePlace F, Module.Dual ℂ (localModel p).V) (w : ∀ p, (localModel p).V)
        (x y : T), (∀ p, ψ p (w p) = 1) ∧
        (∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p))) ∧
        (∀ p, p ∉ S → (ψ p).smulRight (w p) =
          Hecke.heckeAction (localHaar p) (ρ p) (localModel p).admissible.1
            (Hecke.HeckeAlgebra.normalizedIndicator (localHaar p) (U p) (hUc p))) ∧
        ∀ a : Ad,
          inner ℂ (y : L₂) (RbG a (x : L₂)) =
            (∏ᶠ p, ψ p (ρ p (atPlace F G (.inr p) a) (w p))) *
              inner ℂ v (σ (infinite F G a) v)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 8000000 in
/-- The unit-space isometry transports a prescribed archimedean vector, while the
finite factors come from the normalized rank-one operators of the local models. -/
theorem divisionZetaMemberCoefficientProduct :
    DivisionZetaMemberCoefficientProductStatement hG T hT localModel U hUc S := by
  intro hline hev htail H _ _ _ σ hσ f hfT hfInt v
  let hρ (p : FinitePlace F) := (localModel p).admissible
  let hirr (p : FinitePlace F) := (localModel p).irreducible
  obtain ⟨ψ, w, hψw, he, hunit⟩ := exists_rankOneData U hUc localHaar hρ hirr S hline
  have hPnorm (a : Ad) (x : T) : ‖P a x‖ = ‖x‖ := norm_Rb F G hG a (x : L₂)
  have hPcont (x : T) : Continuous fun a => P a x :=
    continuous_induced_rng.2 (continuous_Rb F G hG (x : L₂))
  have hPirr := summand_restrict_irreducible F G hG T hT
  have hsep (p : FinitePlace F) : OccurrencesSeparate P (inc p) (ρ p) :=
    occurrencesSeparate P (inc p) (ρ p)
      (summand_restrict_inner F G hG T hT) (IsotypicTrace.exists_split F G p)
      hPirr (hirr p) (localModel p).inclusion (localModel p).intertwines (localModel p).inclusion_ne_zero
  obtain ⟨τ, hτσ, hτn, hτ, j, hj₀, hj⟩ :=
    exists_archimedean_occurrence hG T hT H σ hσ f hfT hfInt
  obtain ⟨I, hI⟩ := unitAction_isotypy U hUc localHaar P hPnorm hPcont hρ S ψ w hirr hsep hψw he hunit
    hev hPirr htail τ hτn hτ j hj₀ hj
  let M := unitSpace U localHaar P hPnorm hPcont hρ S ψ w
  have hright (a : Ad) :
      inner ℂ ((I v : M) : T) (P (ofInfinite F G (infinite F G a)) ((I v : M) : T)) =
        inner ℂ v (σ (infinite F G a) v) :=
    (inner_isotypy_factor I (P (ofInfinite F G (infinite F G a))) (τ (infinite F G a))
      (hI (infinite F G a)) (fun _ => rfl) v).trans (congrArg (inner ℂ v) (hτσ _ v))
  refine ⟨ψ, w, ((I v : M) : T),
    ContinuousLinearMap.adjoint (unitProjection U localHaar P hPnorm hPcont hρ S ψ w)
      ((I v : M) : T), hψw, he, hunit, fun a => ?_⟩
  change inner ℂ (ContinuousLinearMap.adjoint (unitProjection U localHaar P hPnorm hPcont hρ S ψ w)
    ((I v : M) : T)) (P a ((I v : M) : T)) = _
  rw [unitSpace_adelic_coefficient_product U hUc localHaar P hPnorm hPcont hρ S ψ w
    hirr hsep hψw he hunit hev a (I v) ((I v : M) : T), hright a]

end Langlands.Automorphic.DivisionHeckeClass
