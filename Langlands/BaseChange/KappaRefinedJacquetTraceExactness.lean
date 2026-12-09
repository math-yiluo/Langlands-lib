import Langlands.BaseChange.KappaJacquetStages
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.AllField.Representation.CuspidalSupport.RefinedJacquetLengthProof

/-! # Exactness of refined Jacquet traces with a determinant twist -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory

universe u uV uW uX

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

set_option quotPrecheck false in
local notation "H" => (∀ i : Fin B.length, (S i).Levi F)
local notation "T" => LocalFieldData.ofInstances F

variable {V : Type uV} {W : Type uW} {X : Type uX}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

/-- The normalized refined Jacquet action in the individual inner Levi coordinates. -/
abbrev normalizedRefinedJacquetProduct (ρ : Representation ℂ (B.Levi F) V) :
    Representation ℂ H (RefinedJacquetModule B S ρ) :=
  ((T).normalizedRefinedJacquet B S ρ).comp (refinedLeviEquiv F B S).toMonoidHom

variable {ρ : Representation ℂ (B.Levi F) V} {τ : Representation ℂ (B.Levi F) W}
  {η : Representation ℂ (B.Levi F) X}

/-- The refined Jacquet map in the inner Levi coordinates has the same quotient linear map. -/
def normalizedRefinedJacquetProductMap (f : ρ.IntertwiningMap τ) :
    (normalizedRefinedJacquetProduct B S ρ).IntertwiningMap
      (normalizedRefinedJacquetProduct B S τ) :=
  ⟨((T).normalizedRefinedJacquetMap B S f).toLinearMap,
    fun m => ((T).normalizedRefinedJacquetMap B S f).isIntertwining' (refinedLeviEquiv F B S m)⟩

variable (κ : Fˣ →* Circle) {A : Module.End ℂ V} {D : Module.End ℂ W}
  {E : Module.End ℂ X}
  (hA : ∀ m, ρ m ∘ₗ A = (leviKappaCharacter κ B m : ℂ) • (A ∘ₗ ρ m))
  (hD : ∀ m, τ m ∘ₗ D = (leviKappaCharacter κ B m : ℂ) • (D ∘ₗ τ m))
  (hE : ∀ m, η m ∘ₗ E = (leviKappaCharacter κ B m : ℂ) • (E ∘ₗ η m))

/-- A commutative square of twisting endomorphisms descends to the refined Jacquet modules. -/
theorem kappaRefinedJacquetMap_comm (f : ρ.IntertwiningMap τ)
    (hf : f.toLinearMap ∘ₗ A = D ∘ₗ f.toLinearMap) :
    (normalizedRefinedJacquetProductMap B S f).toLinearMap ∘ₗ kappaRefinedJacquetEnd B S κ hA =
      kappaRefinedJacquetEnd B S κ hD ∘ₗ (normalizedRefinedJacquetProductMap B S f).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ (refinedUnipotent F B S) x
  change refinedJacquetMk B S τ (f (A v)) = refinedJacquetMk B S τ (D (f v))
  exact congrArg (refinedJacquetMk B S τ) (LinearMap.congr_fun hf v)

variable [∀ i : Fin B.length, MeasurableSpace ((S i).Levi F)]
  [∀ i : Fin B.length, BorelSpace ((S i).Levi F)]
  (ν : Measure (∀ i : Fin B.length, (S i).Levi F)) [ν.IsHaarMeasure]
  (f : ρ.IntertwiningMap τ) (g : τ.IntertwiningMap η)

/-- The refined Jacquet twisted trace is additive along a short exact sequence whose
endomorphisms have determinant covariance and commute with the two arrows. -/
def KappaRefinedJacquetTraceExactnessStatement : Prop :=
  ∀ (hρJ : IsAdmissible (normalizedRefinedJacquetProduct B S ρ))
    (hτJ : IsAdmissible (normalizedRefinedJacquetProduct B S τ))
    (hηJ : IsAdmissible (normalizedRefinedJacquetProduct B S η)),
    IsSmooth τ → Function.Injective f → Function.Surjective g →
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap →
    f.toLinearMap ∘ₗ A = D ∘ₗ f.toLinearMap →
    g.toLinearMap ∘ₗ D = E ∘ₗ g.toLinearMap →
    twistedDistribution ν _ hτJ (kappaRefinedJacquetEnd B S κ hD) =
      twistedDistribution ν _ hρJ (kappaRefinedJacquetEnd B S κ hA) +
        twistedDistribution ν _ hηJ (kappaRefinedJacquetEnd B S κ hE)

set_option maxHeartbeats 800000 in
theorem kappaRefinedJacquetTraceExactness :
    KappaRefinedJacquetTraceExactnessStatement B S κ hA hD hE ν f g := by
  intro hρJ hτJ hηJ hτ hf hg hfg hfA hgD
  obtain ⟨hfJ, hfgJ, hgJ⟩ :=
    AllField.CuspidalSupport.RefinedJacquetLengthProof.map_exact T B S f g hτ hf hg hfg
  exact twistedDistribution_shortExact ν hρJ hτJ hηJ
    (normalizedRefinedJacquetProductMap B S f) (normalizedRefinedJacquetProductMap B S g)
    hfJ hgJ hfgJ _ _ _ (kappaRefinedJacquetMap_comm B S κ hA hD f hfA).symm
    (kappaRefinedJacquetMap_comm B S κ hD hE g hgD)

end Langlands.BaseChange
