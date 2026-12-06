import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact
import Langlands.Shimura.PEL.HarrisNormOneConstituentCoefficients

/-! # Finite vectors in closed invariant multiplier-one subspaces -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C
local notation "U" => normOneUnitary σ

namespace RealRepresentation

/-- A closed invariant subspace of the multiplier-one restriction. -/
structure NormOneUnitarySubspace (P : RealRepresentation.{u,v,w,h} D C) where
  carrier : Submodule ℂ P.Space
  closed : IsClosed (carrier : Set P.Space)
  invariant : ∀ g : U, ∀ x ∈ carrier, P.normOneUnitaryAction g x ∈ carrier

namespace NormOneUnitarySubspace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P : RealRepresentation.{u,v,w,h} D C} (V : P.NormOneUnitarySubspace)

instance : CompleteSpace V.carrier := V.closed.completeSpace_coe

/-- The orthogonal projection to the given invariant subspace. -/
abbrev projection : P.Space →L[ℂ] P.Space := V.carrier.starProjection

theorem projection_commutes_unitary (hP : P.IsUnitaryOnNormOne) (g : U) (x : P.Space) :
    V.projection (P.normOneUnitaryAction g x) = P.normOneUnitaryAction g (V.projection x) :=
  starProjection_commutes_of_invariant P.normOneUnitaryAction V.carrier V.closed V.invariant
    (fun k => hP k) g x

/-- The projection also commutes with positive-multiplier elements when positive scalars
act through a character. -/
theorem projection_commutes_of_multiplier_pos
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ)
    (hP : P.IsUnitaryOnNormOne) (g : G) (hg : 0 < (multiplier σ g : ℝ)) (x : P.Space) :
    V.projection (P.action g x) = P.action g (V.projection x) := by
  let a := normalized σ g
  have ha : a ∈ U := by
    have hmul := congrArg (fun t : G => (multiplier σ t : ℝ)) (scalarPoint_mul_normalized σ g)
    change (multiplier σ (scalarPoint σ (scale σ g) * a.val) : ℝ) = _ at hmul
    rw [map_mul, Units.val_mul, multiplier_scalarPoint, Units.val_pow_eq_pow_val] at hmul
    have hp : 0 < (normOneMultiplier σ a : ℝ) := pos_of_mul_pos_right (hmul ▸ hg) (sq_nonneg _)
    exact Units.val_eq_one.mp ((normOneMultiplier_eq_one_or_neg_one σ a).resolve_right
      (fun he => (by norm_num : ¬ (0 : ℝ) < -1) (he ▸ hp)))
  have hscalar (y : P.Space) :
      P.action (scalarPoint σ (scale σ g)) y = (χ (scalarCentral σ (scale σ g)) : ℂ) • y :=
    hχ (scalarCentral σ (scale σ g)) y
  have hcomm (y : P.Space) : V.projection (P.action a y) = P.action a (V.projection y) :=
    V.projection_commutes_unitary hP ⟨a, ha⟩ y
  rw [← scalarPoint_mul_normalized σ g, map_mul, mul_apply_eq_comp]
  change V.projection (P.action (scalarPoint σ (scale σ g)) (P.action a x)) =
    P.action (scalarPoint σ (scale σ g)) (P.action a (V.projection x))
  rw [hscalar, hscalar, map_smul, hcomm]

/-- Orthogonal complement with its restricted action. -/
def orthogonal (hP : P.IsUnitaryOnNormOne) : P.NormOneUnitarySubspace where
  carrier := V.carrierᗮ
  closed := V.carrier.isClosed_orthogonal
  invariant g x hx := by
    apply (Submodule.starProjection_apply_eq_zero_iff (K := V.carrier)).mp
    change V.projection (P.normOneUnitaryAction g x) = 0
    rw [V.projection_commutes_unitary hP, show V.projection x = 0 from
      (Submodule.starProjection_apply_eq_zero_iff (K := V.carrier)).mpr hx, map_zero]

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (hP : P.IsUnitaryOnNormOne)

private abbrev compactHilbertAction (P : RealRepresentation.{u,v,w,h} D C) :
    Representation ℂ K∞ P.Space :=
  P.linearAction.comp (K∞).subtype

private def compactProjectionIntertwiner :
    Representation.IntertwiningMap (compactHilbertAction P) (compactHilbertAction P) :=
  V.projection.toLinearMap.intertwiningMap_of_isIntertwiningMap
    (compactHilbertAction P) (compactHilbertAction P) fun k x =>
    V.projection_commutes_of_multiplier_pos hχ hP k.val
      (multiplier_pos_of_mem_archimedeanCentralizer D C k.val k.property) x

/-- The projection takes actual finite vectors to finite vectors. -/
def finiteProjection : P.finitePart.toSubmodule →ₗ[ℂ] P.finitePart.toSubmodule :=
  (Langlands.FiniteVectors.map (compactProjectionIntertwiner V hχ hP)).toLinearMap

@[simp] theorem finiteProjection_val (x : P.finitePart.toSubmodule) :
    (V.finiteProjection hχ hP x).val = V.projection x.val :=
  rfl

theorem finiteProjection_mem (x : P.finitePart.toSubmodule) :
    (V.finiteProjection hχ hP x).val ∈ V.carrier :=
  V.carrier.starProjection_apply_mem x.val

theorem finiteProjection_add_orthogonal (x : P.finitePart.toSubmodule) :
    V.finiteProjection hχ hP x + (V.orthogonal hP).finiteProjection hχ hP x = x :=
  Subtype.ext (Submodule.starProjection_add_starProjection_orthogonal x.val)

theorem finiteProjection_commutes_compact (k : K∞) (x : P.finitePart.toSubmodule) :
    V.finiteProjection hχ hP (P.compactAction k x) =
      P.compactAction k (V.finiteProjection hχ hP x) := by
  apply Subtype.ext
  exact V.projection_commutes_of_multiplier_pos hχ hP k.val
    (multiplier_pos_of_mem_archimedeanCentralizer D C k.val k.property) x.val

theorem finiteProjection_commutes_lie (X : D.complexLieAlgebra) (x : P.finitePart.toSubmodule) :
    V.finiteProjection hχ hP (P.lie X x) = P.lie X (V.finiteProjection hχ hP x) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul c X =>
    have h0 : V.finiteProjection hχ hP (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
        P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (V.finiteProjection hχ hP x) := by
      apply Subtype.ext
      let T : P.Space →L[ℝ] P.Space := (projection V).restrictScalars ℝ
      have hd := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (P.differentiates X x)
      have he : (T ∘ fun t : ℝ => P.action (D.pointsExp C (t • X)) x.val) =
          fun t : ℝ => P.action (D.pointsExp C (t • X)) (V.finiteProjection hχ hP x).val := by
        funext t
        exact V.projection_commutes_of_multiplier_pos hχ hP (D.pointsExp C (t • X))
          (Real.exp_pos _) x.val
      rw [he] at hd
      exact hd.unique (P.differentiates X (V.finiteProjection hχ hP x))
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h0]

/-- The finite vectors in the closed subspace, with the restricted compact action. -/
def finiteSubrepresentation
    (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (hP : P.IsUnitaryOnNormOne) :
    Subrepresentation P.compactAction where
  toSubmodule := V.carrier.comap P.finitePart.toSubmodule.subtype
  apply_mem_toSubmodule k x hx := by
    change P.action k.val x.val ∈ V.carrier
    apply Submodule.starProjection_eq_self_iff.mp
    have hproj : V.projection x.val = x.val :=
      Submodule.starProjection_eq_self_iff.mpr hx
    change V.projection (P.action k.val x.val) = P.action k.val x.val
    rw [V.projection_commutes_of_multiplier_pos hχ hP k.val
      (multiplier_pos_of_mem_archimedeanCentralizer D C k.val k.property), hproj]

/-- The differentiated action restricts to the finite vectors in the closed subspace. -/
def finiteLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (V.finiteSubrepresentation hχ hP).toSubmodule :=
  restrictLieAction P.lie _ fun X x hx => by
    change (P.lie X x : P.Space) ∈ V.carrier
    apply Submodule.starProjection_eq_self_iff.mp
    change V.projection (P.lie X x : P.Space) = (P.lie X x : P.Space)
    have hproj : V.finiteProjection hχ hP x = x :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hx)
    exact congrArg Subtype.val ((V.finiteProjection_commutes_lie hχ hP X x).trans
      (congrArg (P.lie X) hproj))

end NormOneUnitarySubspace

end RealRepresentation

end Langlands.Shimura.KottwitzReal
