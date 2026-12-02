import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Mathlib.Topology.Sheaves.Functors

/-! # Transport of the Harris CM Betti coefficient sheaves -/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Shimura.Coefficients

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

/-- The complex quotient tower indexed by the small opposite levels. -/
abbrev cmHarrisComplexPointTower : SmallCMLevel D ⥤ TopCat.{0} :=
  cmHarrisInverseOppositeLevel D ⋙ C.tower

variable {U V : SmallCMLevel D}

/-- The lift of a complex transporter to the domain times the finite-adelic group. -/
def cmHarrisComplexTransportLift (b : V ⟶ U)
    (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints) :
    C.Domain × D.rationalInvolution.FiniteAdelicPoints :=
  (p.1, p.2 * ((cmHarrisInverseOppositeLevel D).map b).element)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem continuous_cmHarrisComplexTransportLift (b : V ⟶ U) :
    Continuous (cmHarrisComplexTransportLift D C b) :=
  continuous_fst.prodMk (continuous_snd.mul_const _)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisComplexProjection_transportLift (b : V ⟶ U)
    (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints) :
    cmHarrisComplexProjection D C U (cmHarrisComplexTransportLift D C b p) =
      (cmHarrisComplexPointTower D C).map b (cmHarrisComplexProjection D C V p) :=
  rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisComplexTransportLift_id
    (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints) :
    cmHarrisComplexTransportLift D C (𝟙 U) p = p := by
  simp [cmHarrisComplexTransportLift]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisComplexTransportLift_comp {S : SmallCMLevel D} (a : S ⟶ V) (b : V ⟶ U)
    (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints) :
    cmHarrisComplexTransportLift D C b (cmHarrisComplexTransportLift D C a p) =
      cmHarrisComplexTransportLift D C (a ≫ b) p := by
  simp [cmHarrisComplexTransportLift, mul_assoc]

private def cmHarrisLocalSectionsTransportLift (b : V ⟶ U) (O : Set (cmHarrisComplexPoints D C U)) :
    cmHarrisComplexProjection D C V ⁻¹' ((cmHarrisComplexPointTower D C).map b ⁻¹' O) →
      cmHarrisComplexProjection D C U ⁻¹' O :=
  fun p => ⟨cmHarrisComplexTransportLift D C b p.1, p.2⟩

/-- Pull back a locally constant equivariant section by the actual transporter. -/
def cmHarrisLocalSectionsPullback (b : V ⟶ U) (O : Set (cmHarrisComplexPoints D C U)) :
    cmHarrisLocalSections D C ρ U O →ₗ[K]
      cmHarrisLocalSections D C ρ V ((cmHarrisComplexPointTower D C).map b ⁻¹' O) where
  toFun f := by
    let t := cmHarrisLocalSectionsTransportLift D C b O
    refine ⟨f.1 ∘ t, f.2.1.comp_continuous ?_, ?_⟩
    · exact ((continuous_cmHarrisComplexTransportLift D C b).comp
        continuous_subtype_val).subtype_mk _
    · intro p q γ k hk h₁ h₂
      let a := (cmHarrisInverseOppositeLevel D).map b
      apply f.2.2 (t p) (t q) γ (a.element⁻¹ * k * a.element) (a.respects k hk) h₁
      change q.1.2 * a.element =
        D.rationalInvolution.finiteAdelicDiagonal γ * (p.1.2 * a.element) *
          (a.element⁻¹ * k * a.element)
      simp [h₂, mul_assoc]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
@[simp] theorem cmHarrisLocalSectionsPullback_apply (b : V ⟶ U)
    (O : Set (cmHarrisComplexPoints D C U)) (f : cmHarrisLocalSections D C ρ U O)
    (p : cmHarrisComplexProjection D C V ⁻¹' ((cmHarrisComplexPointTower D C).map b ⁻¹' O)) :
    (cmHarrisLocalSectionsPullback D C ρ b O f).1 p =
      f.1 ⟨cmHarrisComplexTransportLift D C b p.1, p.2⟩ := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- Right translation by an element of the ordinary level leaves section values invariant. -/
theorem cmHarrisLocalSections_transportLift_of_mem (b : U ⟶ U)
    (hb : ((cmHarrisInverseOppositeLevel D).map b).element ∈
      (CompactOpenLevel.inverseOpposite U.obj).subgroup)
    (O : Set (cmHarrisComplexPoints D C U)) (f : cmHarrisLocalSections D C ρ U O)
    (p : cmHarrisComplexProjection D C U ⁻¹' O)
    (hp : cmHarrisComplexTransportLift D C b p.1 ∈ cmHarrisComplexProjection D C U ⁻¹' O) :
    f.1 ⟨cmHarrisComplexTransportLift D C b p.1, hp⟩ = f.1 p := by
  have h := f.2.2 p ⟨cmHarrisComplexTransportLift D C b p.1, hp⟩ 1
    ((cmHarrisInverseOppositeLevel D).map b).element hb
    (by simp [cmHarrisComplexTransportLift]) (by simp [cmHarrisComplexTransportLift])
  simpa only [map_one, LinearEquiv.coe_one, id_eq] using h

/-- Precomposition by the transporter is a map of coefficient presheaves, in the
direct-image convention. -/
def cmHarrisLocalPresheafPullback (b : V ⟶ U) :
    cmHarrisLocalSystemPresheaf D C ρ U ⟶
      (TopCat.Presheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).obj
        (cmHarrisLocalSystemPresheaf D C ρ V) where
  app O := ModuleCat.ofHom (cmHarrisLocalSectionsPullback D C ρ b (O.unop : Set _))
  naturality _ _ _ := rfl

/-- The map of the Betti sheaves attached to the transporter, in the direct-image convention. -/
def cmHarrisLocalSystemPushforwardMap (b : V ⟶ U) :
    cmHarrisLocalSystem D C ρ U ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).obj
        (cmHarrisLocalSystem D C ρ V) where
  hom := sheafifyLift (Opens.grothendieckTopology (cmHarrisComplexPoints D C U))
    (cmHarrisLocalPresheafPullback D C ρ b ≫
      (TopCat.Presheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).map
        (toSheafify (Opens.grothendieckTopology (cmHarrisComplexPoints D C V))
          (cmHarrisLocalSystemPresheaf D C ρ V)))
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).obj
      (cmHarrisLocalSystem D C ρ V)).property

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
@[reassoc (attr := simp)]
theorem cmHarrisLocalSystemPushforwardMap_fac (b : V ⟶ U) :
    toSheafify (Opens.grothendieckTopology (cmHarrisComplexPoints D C U))
        (cmHarrisLocalSystemPresheaf D C ρ U) ≫ (cmHarrisLocalSystemPushforwardMap D C ρ b).hom =
      cmHarrisLocalPresheafPullback D C ρ b ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).map
          (toSheafify (Opens.grothendieckTopology (cmHarrisComplexPoints D C V))
            (cmHarrisLocalSystemPresheaf D C ρ V)) :=
  toSheafify_sheafifyLift _ _ _

/-- The equivalent inverse-image coefficient map for a small-level transporter. -/
def cmHarrisLocalSystemPullbackMap (b : V ⟶ U) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).obj
        (cmHarrisLocalSystem D C ρ U) ⟶ cmHarrisLocalSystem D C ρ V :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K)
    ((cmHarrisComplexPointTower D C).map b)).homEquiv _ _).symm
    (cmHarrisLocalSystemPushforwardMap D C ρ b)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
