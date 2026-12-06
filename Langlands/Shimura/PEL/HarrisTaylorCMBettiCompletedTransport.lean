import Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedSections
import Langlands.Shimura.PEL.HarrisTaylorCMBettiTransport
import Langlands.Shimura.PEL.HarrisTaylorCMTransportCoefficientFrames

/-! # Integral and completed Betti transport -/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ)

set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option hygiene false in
local notation "Sh(" U ")" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "q(" U ")" => cmHarrisComplexProjection D C U
set_option hygiene false in
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal
set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p
variable {U V : SmallCMLevel D} (b : V ⟶ U) (O : Opens Sh(U))

private abbrev transportPreimage : Opens Sh(V) :=
  (Opens.map ((cmHarrisComplexPointTower D C).map b)).obj O

set_option hygiene false in
local notation "preimage(" b "," O ")" => transportPreimage D C b O

/-- The transporter maps the domain representatives over the inverse image
of an open into the representatives over the original open. -/
def cmHarrisBettiPreimageTransportLift :
    q(V) ⁻¹' (preimage(b, O)).1 → q(U) ⁻¹' O.1 :=
  fun x => ⟨cmHarrisComplexTransportLift D C b x.val, x.property⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem continuous_preimageTransportLift :
    Continuous (cmHarrisBettiPreimageTransportLift D C b O) :=
  ((continuous_cmHarrisComplexTransportLift D C b).comp continuous_subtype_val).subtype_mk _

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem preimageTransportLift_snd
    (x y : q(V) ⁻¹' (preimage(b, O)).1) (γ : D.rationalInvolution.similitudes) (g : Gf)
    (hy : y.val.2 = diag γ * x.val.2 * g) :
    (cmHarrisBettiPreimageTransportLift D C b O y).val.2 =
      diag γ * (cmHarrisBettiPreimageTransportLift D C b O x).val.2 *
        (((cmHarrisInverseOppositeLevel D).map b).element⁻¹ *
          g * ((cmHarrisInverseOppositeLevel D).map b).element) := by
  let a := ((cmHarrisInverseOppositeLevel D).map b).element
  change y.val.2 * a = diag γ * (x.val.2 * a) * (a⁻¹ * g * a)
  simp [hy, mul_assoc]

variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "CS(" U "," O ")" => cmHarrisCompletedBettiLocalSections D C ρ p U l O
private local instance : Algebra R S := harrisCoefficientComponentAlgebra K p l

/-- Completed sections pull back by precomposition with the transporter on the domain
times the finite-adelic group. -/
def cmHarrisCompletedBettiLocalSectionsPullback :
    CS(U, O) →ₗ[S] CS(V, preimage(b, O)) where
  toFun s := by
    let t := cmHarrisBettiPreimageTransportLift D C b O
    let a := (cmHarrisInverseOppositeLevel D).map b
    refine ⟨s.val ∘ t, s.property.1.comp_continuous (continuous_preimageTransportLift D C b O), ?_⟩
    intro x y γ g hg h₁ h₂
    exact s.property.2 (t x) (t y) γ _ (a.respects g hg) h₁
      (preimageTransportLift_snd D C b O x y γ g h₂)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X Y : CMScaledLevel D ρ p} (f : X ⟶ Y)

set_option hygiene false in
local notation "bf" => CMScaledLevel.Hom.hom f
set_option hygiene false in
local notation "factor" => ℓ ^ (Y.scale - X.scale)
set_option hygiene false in
local notation "IL(" U "," O ")" => cmHarrisIntegralBettiLocalSections D C ρ p U (O).1

/-- The pullback of integral Betti sections precomposes along the transporter
and multiplies the section by the scale factor. -/
def cmHarrisIntegralBettiLocalSectionsPullback (O' : Opens Sh(Y.level)) :
    IL(Y.level, O') →ₗ[R] IL(X.level, preimage(bf, O')) where
  toFun s := by
    let t := cmHarrisBettiPreimageTransportLift D C bf O'
    let a := (cmHarrisInverseOppositeLevel D).map bf
    refine ⟨fun x => factor • s.val (t x), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact (s.property.1.1.comp_continuous (continuous_preimageTransportLift D C bf O')).comp
        (factor • ·)
    · intro x y γ g hg h₁ h₂
      have h := s.property.1.2 (t x) (t y) γ _ (a.respects g hg) h₁
        (preimageTransportLift_snd D C bf O' x y γ g h₂)
      simp only [h, map_nsmul]
    · intro x _
      let v := cmHarrisIntegralBettiLocalValue D C ρ p Y.level (O' : Set Sh(Y.level)) s (t x)
      exact (cmHarrisBettiFrameTransport D ρ p f x.val.2 v).property
  map_add' s t := by
    apply Subtype.ext
    funext x
    exact nsmul_add _ _ _
  map_smul' c s := by
    apply Subtype.ext
    funext x
    let v := s.val (cmHarrisBettiPreimageTransportLift D C bf O' x)
    change factor • (c • v) = c • (factor • v)
    rw [← Nat.cast_smul_eq_nsmul R factor (c • v), ← Nat.cast_smul_eq_nsmul R factor v]
    exact smul_comm (Nat.cast factor : R) c v

/-- Projection to a completed coefficient component commutes with the
scaled integral transporter on sections. -/
theorem cmHarrisIntegralBettiToCompleted_pullback (O' : Opens Sh(Y.level))
    (s : IL(Y.level, O')) :
    cmHarrisIntegralBettiToCompleted D C ρ p X.level l (preimage(bf, O'))
        (cmHarrisIntegralBettiLocalSectionsPullback D C ρ p f O' s) =
      factor • cmHarrisCompletedBettiLocalSectionsPullback D C ρ p bf O' l
        (cmHarrisIntegralBettiToCompleted D C ρ p Y.level l O' s) := by
  apply Subtype.ext
  funext x
  let v := s.val (cmHarrisBettiPreimageTransportLift D C bf O' x)
  change harrisCoefficientEquiv K p W (factor • v) l =
    factor • harrisCoefficientEquiv K p W v l
  rw [map_nsmul]
  rfl

/-- In the local lattices the pullback of a section is the scaled
transport of its value at the lifted representative. -/
theorem cmHarrisIntegralBettiLocalValue_pullback (O' : Opens Sh(Y.level))
    (s : IL(Y.level, O')) (x : q(X.level) ⁻¹' (preimage(bf, O')).1) :
    cmHarrisIntegralBettiLocalValue D C ρ p X.level (preimage(bf, O')).1
      (cmHarrisIntegralBettiLocalSectionsPullback D C ρ p f O' s) x =
    cmHarrisBettiFrameTransport D ρ p f x.val.2
      (cmHarrisIntegralBettiLocalValue D C ρ p Y.level O'.1 s
        (cmHarrisBettiPreimageTransportLift D C bf O' x)) :=
  Subtype.ext rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The pointwise map of rational Betti sections into the completed frame
commutes with actual Betti pullback. -/
theorem cmHarrisRationalBettiToCompleted_pullback
    (s : cmHarrisLocalSections D C ρ U (O : Set Sh(U))) :
    cmHarrisRationalBettiToCompleted D C ρ p V l (preimage(b, O))
      (cmHarrisLocalSectionsPullback D C ρ b (O : Set Sh(U)) s) =
    cmHarrisCompletedBettiLocalSectionsPullback D C ρ p b O l
      (cmHarrisRationalBettiToCompleted D C ρ p U l O s) := by
  apply Subtype.ext
  funext x
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
