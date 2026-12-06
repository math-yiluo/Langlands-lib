import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Representation.Archimedean.SmoothHilbertTransport
import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # Transport of Harris packet members by Hilbert space equivalences -/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace Langlands.Shimura.KottwitzReal.RealRepresentation

universe u v w a h h'

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  (P : RealRepresentation.{u,v,w,h} D C) {V : Type h'}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "K" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)

section Transport

variable (e : P.Space ≃L[ℂ] V)

local notation "S" => transportRepresentation e P.action
local notation "κ" => continuousFinite ((S).comp (K).subtype)

private def compactTransportIntertwiner :
    Representation.IntertwiningMap (P.linearAction.comp (K).subtype)
      ((linearRepresentation S).comp (K).subtype) where
  toLinearMap := e.toLinearEquiv.toLinearMap
  isIntertwining' k := LinearMap.ext fun x => (transportRepresentation_apply_image e P.action k x).symm

private def finitePartTransport : P.finitePart.toSubmodule ≃ₗ[ℂ] (κ).toSubmodule := by
  let T := compactTransportIntertwiner P e
  have hinj : Function.Injective T := e.injective
  apply LinearEquiv.ofBijective (FiniteVectors.map T).toLinearMap
  constructor
  · intro x y heq
    exact Subtype.ext (hinj (congrArg Subtype.val heq))
  · intro y
    obtain ⟨x, hx⟩ := e.surjective (y : V)
    have hTx : T x = (y : V) := hx
    have hy : FiniteVectors.IsFiniteVector ((linearRepresentation S).comp (K).subtype) (T x) :=
      hTx.symm ▸ y.property
    exact ⟨⟨x, (FiniteVectors.isFiniteVector_map_iff T hinj x).mp hy⟩, Subtype.ext hx⟩

local notation "b" => finitePartTransport P e
local notation "δ" => (b).lieConj.toLieHom.comp P.lie

private theorem coe_finitePartTransport (x : P.finitePart.toSubmodule) :
    ((b x) : V) = e (x : P.Space) := rfl

private theorem finitePartTransport_compact (k : K) (x : P.finitePart.toSubmodule) :
    b (P.compactAction k x) = (κ).toRepresentation k (b x) :=
  Subtype.ext ((transportRepresentation_apply_image e P.action k (x : P.Space)).symm)

private theorem finitePartTransport_lie (X : 𝔤) (x : P.finitePart.toSubmodule) :
    δ X (b x) = b (P.lie X x) := by
  change b (P.lie X ((b).symm (b x))) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 600000 in
private theorem isGKModule_transport :
    (D.archimedeanPair C).IsGKModule (κ).toRepresentation δ := by
  have hK := finitePartTransport_compact P e
  have hL := finitePartTransport_lie P e
  have hP := P.isGKModule
  refine ⟨isFiniteVector_continuousFinite, ?_, ?_, ?_⟩
  · intro y ℓ
    obtain ⟨x, rfl⟩ := (b).surjective y
    have hc := hP.2.1 x (ℓ.comp (b).toLinearMap)
    change Continuous (fun k => ℓ (b (P.compactAction k x))) at hc
    simpa only [← hK] using hc
  · intro γ X hγ y ℓ
    obtain ⟨x, rfl⟩ := (b).surjective y
    have hd := hP.2.2.1 γ X hγ x (ℓ.comp (b).toLinearMap)
    change HasDerivAt (fun t => ℓ (b (P.compactAction (γ t) x))) (ℓ (b (P.lie X x))) 0 at hd
    simpa only [← hK, hL] using hd
  · intro k X y
    obtain ⟨x, rfl⟩ := (b).surjective y
    let Y := (D.archimedeanPair C).ad k X
    change (κ).toRepresentation k (δ X (b x)) = δ Y ((κ).toRepresentation k (b x))
    calc
      _ = b (P.compactAction k (P.lie X x)) := by rw [hL, ← hK]
      _ = b (P.lie Y (P.compactAction k x)) := congrArg (b) (hP.2.2.2 k X x)
      _ = _ := by rw [← hK, hL]

/-- Carry a Harris real representation and its finite-vector Lie action to a
continuously linearly equivalent Hilbert space. -/
def transport [CompleteSpace V] : RealRepresentation.{u,v,w,h'} D C where
  Space := V
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
  action := S
  continuous_action := IsContinuousRepresentation.transport e P.action P.continuous_action
  irreducible := IsTopologicallyIrreducible.transport e P.action P.irreducible
  admissible := IsAdmissible.transport e P.action P.admissible
  lie := δ
  isGKModule := isGKModule_transport P e
  differentiates X y := by
    obtain ⟨x, rfl⟩ := (b).surjective y
    rw [finitePartTransport_lie]
    have hd := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (P.differentiates X x)
    change HasDerivAt (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space)))
      (e (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space)) 0 at hd
    simpa only [coe_finitePartTransport, transportRepresentation_apply_image] using hd

end Transport

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (μ : Measure (↥(normOne D.rationalInvolution)))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

set_option maxHeartbeats 900000 in
/-- Linear isometric transport preserves the Harris packet conditions. -/
theorem isPacketMember_transport [CompleteSpace V] (e : P.Space ≃ₗᵢ[ℂ] V)
    (hP : IsPacketMember D C ρ μ χ P) :
    IsPacketMember D C ρ μ χ (P.transport e.toContinuousLinearEquiv) := by
  let U := P.transport e.toContinuousLinearEquiv
  let b := finitePartTransport P e.toContinuousLinearEquiv
  have hact (g : G) (x : P.Space) : U.action g (e x) = e (P.action g x) :=
    transportRepresentation_apply_image e.toContinuousLinearEquiv P.action g x
  have hiso (x y : P.Space) : ⟪e x, e y⟫_ℂ = ⟪x, y⟫_ℂ :=
    e.toLinearIsometry.inner_map_map x y
  have hinner (g : G) (x y : P.Space) :
      ⟪e x, U.action g (e y)⟫_ℂ = ⟪x, P.action g y⟫_ℂ := by
    rw [hact, hiso]
  obtain ⟨⟨hunit, hLp⟩, hcen, hinf⟩ := hP
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro g x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change ⟪(show V from U.action g.val (e x)), (show V from U.action g.val (e y))⟫_ℂ =
      ⟪e x, e y⟫_ℂ
    rw [hact, hact, hiso, hiso]
    exact hunit g x y
  · intro x y
    obtain ⟨x, rfl⟩ := b.surjective x
    obtain ⟨y, rfl⟩ := b.surjective y
    change MemLp (fun g : G₁ => ⟪e (x : P.Space), U.action g (e (y : P.Space))⟫_ℂ) 2 μ
    simp only [hinner]
    exact hLp x y
  · intro z x
    obtain ⟨x, rfl⟩ := e.surjective x
    change U.action z.val (e x) = (χ⁻¹ z : ℂ) • e x
    rw [hact, show P.action z.val x = (χ⁻¹ z : ℂ) • x from hcen z x, map_smul]
  · let adj := b.conjAlgEquiv ℂ
    have hlift : UniversalEnvelopingAlgebra.lift ℂ U.lie =
        adj.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ P.lie) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      change UniversalEnvelopingAlgebra.lift ℂ U.lie (UniversalEnvelopingAlgebra.ι ℂ X) =
        adj (UniversalEnvelopingAlgebra.lift ℂ P.lie (UniversalEnvelopingAlgebra.ι ℂ X))
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    intro z
    obtain ⟨c, hc, hPc⟩ := hinf z
    refine ⟨c, hc, ?_⟩
    change UniversalEnvelopingAlgebra.lift ℂ U.lie z = c • 1
    rw [hlift]
    change adj (UniversalEnvelopingAlgebra.lift ℂ P.lie z) = c • 1
    rw [hPc, map_smul, map_one]

@[instance_reducible]
private def uliftInnerProductSpace (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULift.{h'} H) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y c := InnerProductSpace.smul_left x.down y.down c

/-- A packet member on a small Hilbert space yields a packet member in
any carrier universe. -/
theorem exists_isPacketMember_ulift (P₀ : RealRepresentation.{u,v,w,0} D C)
    (hP : IsPacketMember D C ρ μ χ P₀) :
    ∃ Q : RealRepresentation.{u,v,w,h'} D C, IsPacketMember D C ρ μ χ Q := by
  let : InnerProductSpace ℂ (ULift.{h'} P₀.Space) := uliftInnerProductSpace P₀.Space
  let e : P₀.Space ≃ₗᵢ[ℂ] ULift.{h'} P₀.Space := (LinearIsometryEquiv.ulift ℂ P₀.Space).symm
  exact ⟨P₀.transport e.toContinuousLinearEquiv, P₀.isPacketMember_transport ρ μ χ e hP⟩

end Langlands.Shimura.KottwitzReal.RealRepresentation
