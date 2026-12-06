import Langlands.Shimura.Unitary.ComplexGroupSplitting
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule
import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof

/-! # The distinguished compact action on the Harris coefficient -/

noncomputable section

open NumberField _root_.Algebra _root_.Topology
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (L : Type) [Field L] [Algebra ℚ L] [Algebra L ℂ]

local notation "I" => E →+* ℝ
local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => (D.rationalInvolution.baseChange L).Points ℂ

/-- Product coordinates on the complex similitudes of the coefficient group. -/
def harrisPacketCoefficientGroupChart : G ≃* (I → Bˣ) × ℂˣ :=
  (AlgebraInvolution.baseChangeTowerSimilitudes L ℂ D.rationalInvolution).symm.trans
    (C.scalarGroupSplitting D.totallyRealBasis ℂ)

/-- The distinguished general linear factor, with identity at the other real places
and multiplier one. -/
def harrisPacketCoefficientGLFactor : Bˣ →* G :=
  (harrisPacketCoefficientGroupChart D C L).symm.toMonoidHom.comp
    ((MonoidHom.mulSingle (fun _ : I => Bˣ) C.distinguished).prod (1 : Bˣ →* ℂˣ))

@[simp]
theorem harrisPacketCoefficientGroupChart_GLFactor (g : Bˣ) :
    harrisPacketCoefficientGroupChart D C L (harrisPacketCoefficientGLFactor D C L g) =
      (Pi.mulSingle (M := fun _ : I => Bˣ) C.distinguished g, 1) := by
  exact MulEquiv.apply_symm_apply _ _

/-- The two matrix coordinates of the coefficient group, after cancelling the
scalar-extension tower. -/
def harrisPacketCoefficientMatrixChart :
    ℂ ⊗[L] (L ⊗[ℚ] A) ≃ₐ[ℂ] (I → B × B) :=
  (AlgebraInvolution.baseChangeTowerEquiv ℚ L ℂ A).symm.trans
    (C.scalarMatrixEquiv D.totallyRealBasis ℂ)

/-- In the split chart the second matrix of the distinguished factor is determined
by the inverse signature transpose of the first. -/
theorem harrisPacketCoefficientGLFactor_matrices (g : Bˣ) (i : I) :
    harrisPacketCoefficientMatrixChart D C L ((harrisPacketCoefficientGLFactor D C L g).val.1 :
      ℂ ⊗[L] (L ⊗[ℚ] A)) i =
      let a := Pi.mulSingle (M := fun _ : I => Bˣ) C.distinguished g i
      ((a : B), ComplexMatrix.signatureTransposeOver ℂ n
        (if i = C.distinguished then n - 1 else n) (↑a⁻¹ : B)) := by
  let e := ComplexMatrix.harrisSimilitudesEquiv ℂ n I C.distinguished
  let p : (I → Bˣ) × ℂˣ := (Pi.mulSingle C.distinguished g, 1)
  let w := (C.scalarGroupSplitting D.totallyRealBasis ℂ).symm p
  have hw : harrisPacketCoefficientGLFactor D C L g =
      AlgebraInvolution.baseChangeTowerSimilitudes L ℂ D.rationalInvolution w := rfl
  rw [hw]
  change C.scalarMatrixEquiv D.totallyRealBasis ℂ
    ((AlgebraInvolution.baseChangeTowerEquiv ℚ L ℂ A).symm
      ((AlgebraInvolution.baseChangeTowerSimilitudes L ℂ D.rationalInvolution w).val.1 :
        ℂ ⊗[L] (L ⊗[ℚ] A))) i = _
  rw [AlgebraInvolution.baseChangeTowerSimilitudes_unit, AlgEquiv.symm_apply_apply]
  let eS := C.scalarSimilitudesEquiv ℂ D.totallyRealBasis
  have heS : eS w = e.symm p := eS.apply_symm_apply _
  change (((eS w).val.1 : I → B × B) i) = _
  rw [heS]
  apply Prod.ext
  · have h := congrArg (fun t : (I → Bˣ) × ℂˣ => (t.1 i : B)) (e.apply_symm_apply p)
    exact h
  · rw [ComplexMatrix.harrisSimilitudesEquiv_symm_second]
    simp [p]

@[simp]
theorem harrisPacketCoefficientGLFactor_multiplier (g : Bˣ) :
    AlgebraInvolution.Points.multiplier (D.rationalInvolution.baseChange L) ℂ
      (harrisPacketCoefficientGLFactor D C L g) = 1 := by
  let e := AlgebraInvolution.baseChangeTowerSimilitudes L ℂ D.rationalInvolution
  let x : ↥((D.rationalInvolution.baseChange L).baseChange ℂ).similitudes :=
    harrisPacketCoefficientGLFactor D C L g
  have h := congrArg Prod.snd (harrisPacketCoefficientGroupChart_GLFactor D C L g)
  change (C.scalarGroupSplitting D.totallyRealBasis ℂ (e.symm x)).2 = 1 at h
  rw [C.scalarGroupSplitting_multiplier] at h
  have he := AlgebraInvolution.baseChangeTowerSimilitudes_multiplier L ℂ D.rationalInvolution
    (e.symm x)
  change ((D.rationalInvolution.baseChange L).baseChange ℂ).multiplier (e (e.symm x)) = _ at he
  rw [MulEquiv.apply_symm_apply] at he
  exact he.trans h

/-- In the coefficient point topology, the distinguished factor map is continuous. -/
theorem continuous_harrisPacketCoefficientGLFactor :
    Continuous (harrisPacketCoefficientGLFactor D C L) := by
  let M := ℂ ⊗[L] (L ⊗[ℚ] A)
  let : TopologicalSpace M := moduleTopology ℂ M
  let : ContinuousAdd M := IsModuleTopology.toContinuousAdd ℂ M
  let : Module.Finite ℚ A := D.finite_rat
  let : Fintype I := Fintype.ofFinite I
  let : IsModuleTopology ℂ (I → B × B) := isModuleTopologyOfFiniteDimensional
  let e := harrisPacketCoefficientMatrixChart D C L
  let F := harrisPacketCoefficientGLFactor D C L
  have hE : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hu : Continuous (fun g : Bˣ => (F g).val.1.val) := by
    have hM : Continuous (fun g : Bˣ => e (F g).val.1.val) := by
      apply continuous_pi
      intro i
      let a (g : Bˣ) := Pi.mulSingle (M := fun _ : I => Bˣ) C.distinguished g i
      let θ := ComplexMatrix.signatureTransposeInvolution ℂ n
        (if i = C.distinguished then n - 1 else n)
      have hSingle : Continuous (fun g : Bˣ =>
          Pi.mulSingle (M := fun _ : I => Bˣ) C.distinguished g) :=
        continuous_mulSingle (A := fun _ : I => Bˣ) C.distinguished
      have ha : Continuous a := (continuous_apply i).comp hSingle
      have ht : Continuous (θ : B → B) := θ.linear.continuous_of_finiteDimensional
      have hp : Continuous (fun g : Bˣ => ((a g : B), θ (((a g)⁻¹ : Bˣ) : B))) :=
        (Units.continuous_val.comp ha).prodMk (ht.comp (Units.continuous_coe_inv.comp ha))
      exact hp.congr fun g => (harrisPacketCoefficientGLFactor_matrices D C L g i).symm
    exact (hE.comp hM).congr fun g => e.symm_apply_apply (F g).val.1.val
  have hinv : Continuous (fun g : Bˣ => ((F g).val.1⁻¹ : Mˣ).val) := by
    have h := hu.comp (continuous_inv : Continuous (Inv.inv : Bˣ → Bˣ))
    refine h.congr fun g => ?_
    change (F g⁻¹).val.1.val = ((F g).val.1⁻¹ : Mˣ).val
    rw [map_inv]
    rfl
  apply Continuous.subtype_mk
  refine (Units.continuous_iff.mpr ⟨hu, hinv⟩).prodMk ?_
  change Continuous (fun g : Bˣ => AlgebraInvolution.Points.multiplier
    (D.rationalInvolution.baseChange L) ℂ (harrisPacketCoefficientGLFactor D C L g))
  simp_rw [harrisPacketCoefficientGLFactor_multiplier]
  exact continuous_const

variable {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The coefficient action restricted to the compact real form of the distinguished
complex matrix group. -/
def harrisPacketCoefficientCompactAction :
    Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (ℂ ⊗[L] W) := by
  let act := AlgebraInvolution.AlgebraicRepresentation.act
    (R := L) (A := L ⊗[ℚ] A) (σ := D.rationalInvolution.baseChange L) (W := W) ρ ℂ
  let pt : Matrix.unitaryGroup (Fin n) ℂ →* G :=
    (harrisPacketCoefficientGLFactor D C L).comp Unitary.toUnits
  exact LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (act.comp pt)

/-- The orbit maps for the compact coefficient action are continuous. -/
theorem continuous_harrisPacketCoefficientCompactAction_orbit (x : ℂ ⊗[L] W) :
    letI : TopologicalSpace (ℂ ⊗[L] W) := moduleTopology ℂ (ℂ ⊗[L] W)
    Continuous (fun k : Matrix.unitaryGroup (Fin n) ℂ =>
      harrisPacketCoefficientCompactAction D C L ρ k x) := by
  let : TopologicalSpace (ℂ ⊗[L] W) := moduleTopology ℂ (ℂ ⊗[L] W)
  let : Module.Finite ℚ A := D.finite_rat
  have ho : Continuous (fun g : G => ρ.act ℂ g x) :=
    AlgebraInvolution.AlgebraicRepresentation.continuous_act
      (K := L) (σ := D.rationalInvolution.baseChange L) ρ x
  have hu : Continuous (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ → Bˣ) :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
  exact ho.comp ((continuous_harrisPacketCoefficientGLFactor D C L).comp hu)

end Langlands.Shimura.KottwitzReal
