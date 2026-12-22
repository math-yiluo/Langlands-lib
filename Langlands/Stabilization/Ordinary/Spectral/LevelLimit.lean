import Langlands.Stabilization.Ordinary.Spectral.UniformLevel
import Langlands.Stabilization.Ordinary.Spectral.ProjectedLimit

/-! # Selection inside a projected trace at one fixed outside level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open NumberField hiding FinitePlace InfinitePlace
open scoped CategoryTheory.MonObj CompactlySupported Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

universe v w

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : (InfiniteAdelicGroupPoints F G → ℂ) →ₗ[ℂ] (InfiniteAdelicGroupPoints F G → ℂ)}
  {A : CentralDatum F G} (L : A.Level)

local notation "H" => normOneSubgroup F G
local notation "Z" => CentralFibre.kernel (CentralDatum.Z A)
local notation "χ" => MonoidHom.comp (CentralDatum.ζ A) (CentralFibre.inclusion (CentralDatum.Z A))

variable (ha : ∀ w : InfinitePlace F, Sum.inl w ∈ L.V)
  (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G))) (hT : A.D.PreservesArch T)

/-- Apply the multiplier on the ambient group before central projection,
keeping the same outside level at every step. -/
def levelPower (n : ℕ) : ambientLevel L →ₗ[ℂ] L.space :=
  (atLevel L hd).comp (levelAction L ha hT ^ n)

theorem project_levelPower (n : ℕ) (f : ambientLevel L) :
    A.project (L.lift (levelPower L ha hd hT n f)) =
      A.project (A.D.toNormOne ((hT.action ^ n) f.val)) := by
  rw [L.project_lift, levelPower, LinearMap.comp_apply, adelic_atLevel, levelAction_pow_val]

variable (hG : IsConnectedReductive G) (m : Measure (normOneSubgroup F G)) [m.IsHaarMeasure]
  {c : ℂ}

include hG in
theorem integrated_restrict_pow (U : UnitaryModel.{0,v} H) (hs : A.D.ArchScalar T U.onSpace c)
    (n : ℕ) (f : A.D.ordinary.space) :
    U.integrated m (A.D.toNormOne ((hT.action ^ n) f)).val =
      c ^ n • U.integrated m (A.D.toNormOne f).val := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_smul, ← ih]
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply, U.integrated_apply, U.integrated_apply]
    exact hT.integral_restrict hG m U.continuous_onSpace hs _ x

variable [MeasurableSpace (LeftQuotient (CentralFibre.kernel A.Z))]
  {ν : Measure (LeftQuotient (CentralFibre.kernel A.Z))}
  (hν : IsCompatible (CentralFibre.kernel A.Z) m A.dz ν)

include hG hν in
theorem integrated_levelPower (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    (hs : A.D.ArchScalar T π.model.onSpace c) (n : ℕ) (f : ambientLevel L) :
    π.model.integrated m (L.lift (levelPower L ha hd hT n f)).val =
      c ^ n • π.model.integrated m (L.lift (atLevel L hd f)).val := by
  have hf : A.project (L.lift (atLevel L hd f)) = A.project (A.D.toNormOne f.val) := by
    rw [L.project_lift, adelic_atLevel]
  rw [A.integrated_congr m hν π hχ (project_levelPower L ha hd hT n f),
    A.integrated_congr m hν π hχ hf]
  exact integrated_restrict_pow hT hG m π.model hs n f.val

include hG hν in
theorem character_levelPower (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    (hs : A.D.ArchScalar T π.model.onSpace c) (n : ℕ) (f : ambientLevel L)
    (ht : π.Traceable m (L.lift (atLevel L hd f)).val) :
    π.Traceable m (L.lift (levelPower L ha hd hT n f)).val ∧
      π.character m (L.lift (levelPower L ha hd hT n f)).val =
        c ^ n * π.character m (L.lift (atLevel L hd f)).val := by
  unfold UnitaryClass.Traceable UnitaryClass.character
  rw [integrated_levelPower L ha hd hT hG m hν π hχ hs n f]
  exact ⟨isTraceClass_smul _ _ ht, operatorTrace_smul _ _ ht⟩

include hG hν in
/-- Select the part in `r` by a sequence of tests at `L`. Only the
initial test enters the hypotheses on the size of the scalar. -/
theorem projected_level_limit (B : TraceFamily.{0,v,w} H) (s r : Set (UnitaryClass.{0,v} H))
    (Γ : Subgroup Z) [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (dm : Measure (LeftQuotient Γ)) [IsProbabilityMeasure dm] (hΓ : B.TrivialOn Γ)
    (hdm : ∀ z : Z, MeasurePreserving (rightTranslate Γ z) dm dm) (hχ : ∀ a : Γ, χ a = 1)
    (f : ambientLevel L) (hg : ∀ n, B.Estimated s m (L.lift (levelPower L ha hd hT n f)).val)
    (β : B.centralSupport s χ → ℂ)
    (hs : ∀ π : B.centralSupport s χ, A.D.ArchScalar T π.val.model.onSpace (β π))
    (hone : ∀ π : B.centralSupport s χ,
      π.val ∈ r → π.val.character m (L.lift (atLevel L hd f)).val ≠ 0 → β π = 1)
    (hlt : ∀ π : B.centralSupport s χ,
      π.val ∉ r → π.val.character m (L.lift (atLevel L hd f)).val ≠ 0 → ‖β π‖ < 1) :
    Tendsto (fun n => B.projected s Γ χ m (L.lift (levelPower L ha hd hT n f)).val dm) atTop
      (𝓝 (B.projected (s ∩ r) Γ χ m (L.lift (atLevel L hd f)).val dm)) := by
  have he : B.Estimated s m (L.lift (atLevel L hd f)).val := hg 0
  have hZ : Z ≤ Subgroup.center H := fun _ hz => Subgroup.mem_center_iff.mpr fun h =>
    Subtype.ext (Subgroup.mem_center_iff.mp (A.central hz) h.val)
  have hc : Continuous χ := A.continuous.comp
    (show Continuous (CentralFibre.inclusion A.Z) from
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine B.projected_limit s m Γ χ dm hZ hΓ hdm hc hχ _ _ he hg r β ?_ hone hlt
  intro n π
  have ht := B.traceable s m _ he ⟨π.val, π.property.1⟩
  exact (character_levelPower L ha hd hT hG m hν π.val π.property.2 (hs π) n f ht).2

end Langlands.Stabilization.Ordinary.Spectral
