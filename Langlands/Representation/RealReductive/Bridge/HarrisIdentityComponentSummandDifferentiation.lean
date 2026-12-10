import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeCompact
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLie

/-!
# Differentiation on a Harris summand of the identity component

The inclusion of the summand into its closure takes values in the Harish-Chandra space.
-/

noncomputable section

open Filter Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" =>
  (harrisSimilitude D C).identityComponent.zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "B" => SimilitudeAmbient A

/-- Read a multiplier-one tangent vector in the real Lie algebra of the similitude group. -/
def harrisIdentityComponentRealDirection (X : (S°).lieAlgebra) : D.realLieAlgebra :=
  (harrisSimilitudeRealLieEquiv D C).symm ⟨X.val, by
    rw [RealReductiveGroup.mem_lieAlgebra]
    intro t
    obtain ⟨g, hg⟩ := (S°).mem_lieAlgebra.mp X.2 t
    exact ⟨(g.val : G), hg⟩⟩

omit [Module.Finite ℚ A] in
theorem harrisIdentityComponentRealDirection_graph (X : (S°).lieAlgebra) :
    ((harrisSimilitudeRealLieEquiv D C) (harrisIdentityComponentRealDirection D C X) : B) =
      (X : B) :=
  congrArg Subtype.val (LieEquiv.apply_symm_apply _ _)

private theorem harrisIdentityComponent_exp_eq_pointsExp (X : (S°).lieAlgebra) (t : ℝ) :
    (((S°).exp (t • X)).val : G) =
      D.pointsExp C (t • harrisIdentityComponentRealDirection D C X) := by
  rw [← harrisSimilitude_exp_eq_pointsExp, map_smul]
  apply (R).toUnits_injective
  apply Units.ext
  change (((S°).toUnits ((S°).exp (t • X)) : Bˣ) : B) =
    (((R).toUnits ((R).exp (t • harrisSimilitudeRealLieEquiv D C
      (harrisIdentityComponentRealDirection D C X))) : Bˣ) : B)
  rw [RealReductiveGroup.coe_toUnits_exp, RealReductiveGroup.coe_toUnits_exp]
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  change NormedSpace.exp (t • (X : B)) = NormedSpace.exp
    (t • ((harrisSimilitudeRealLieEquiv D C
      (harrisIdentityComponentRealDirection D C X) : (R).lieAlgebra) : B))
  rw [harrisIdentityComponentRealDirection_graph]

omit [Module.Finite ℚ A] in
private theorem zeroMaximalCompact_mem_similitudeMaximalCompact (k : (S°).maximalCompact) :
    (k.val.val : G) ∈ (R).maximalCompact := by
  let : Module.Finite ℚ A := D.finite_rat
  have hk := ((S°).mem_maximalCompact_iff_dagger_mul_self k.val).mp k.2
  exact ((R).mem_maximalCompact_iff_dagger_mul_self (k.val.val : G)).mpr hk

section Summand

variable {D C}
  (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : KottwitzReal.HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)

private def intoClosure : S →ₗ[ℂ] harrisSummandClosure P S :=
  (P.finitePart.toSubmodule.subtype.comp S.subtype).codRestrict (harrisSummandClosure P S)
    fun x => Submodule.le_topologicalClosure _ ⟨x.val, x.2, rfl⟩

omit [Module.Finite ℚ A] in
private theorem intoClosure_injective : Function.Injective (intoClosure P S) := by
  intro x y heq
  have h := congrArg (fun z : harrisSummandClosure P S => (z : P.Space)) heq
  exact Subtype.ext (Subtype.ext h)

private theorem finite_intoClosure (x : S) :
    intoClosure P S x ∈
      kFiniteVectors (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet.linearRepresentation
        (S°).maximalCompact := by
  let ψ : positiveRealScalars →* ℂˣ :=
    χ.comp {
      toFun := fun r => scalarCentral σ r.val
      map_one' := Subtype.ext ((scalarPoint σ).map_one)
      map_mul' := fun r s => Subtype.ext ((scalarPoint σ).map_mul r.val s.val) }
  have hψ (r : positiveRealScalars) (v : P.Space) :
      P.linearAction (scalarPoint σ r.val) v = (ψ r : ℂ) • v :=
    hχ (scalarCentral σ r.val) v
  have hfin : (x.val : P.Space) ∈ kFiniteVectors P.linearAction (R).maximalCompact := by
    rw [kFiniteVectors, finitePart_harrisSimilitude_eq D C P.linearAction hψ]
    exact x.val.2
  rw [mem_kFiniteVectors_iff] at hfin ⊢
  let L := Submodule.span ℂ (Set.range fun k : (R).maximalCompact =>
    P.linearAction (k : G) (x.val : P.Space))
  let M : Submodule ℂ (harrisSummandClosure P S) :=
    Submodule.span ℂ (Set.range fun k : (S°).maximalCompact =>
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet.linearRepresentation
        (k : (R°).zeroGroup) (intoClosure P S x))
  let inc := (harrisSummandClosure P S).subtype
  have hM : ∀ y : M, inc y.val ∈ L := by
    have hle : M ≤ L.comap inc := Submodule.span_le.mpr <| by
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span
        ⟨⟨(k.val.val : G), zeroMaximalCompact_mem_similitudeMaximalCompact D C k⟩, rfl⟩
    exact fun y => hle y.2
  let : FiniteDimensional ℂ L := hfin
  exact FiniteDimensional.of_injective ((inc.comp M.subtype).codRestrict L hM)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : P.Space)) h)))

private def directionAction (X : (S°).lieAlgebra) : Module.End ℂ S :=
  restrictLieAction P.lie S hL ((1 : ℂ) ⊗ₜ[ℝ] harrisIdentityComponentRealDirection D C X)

private theorem hasLieDerivative_intoClosure (X : (S°).lieAlgebra) (x : S) :
    HasLieDerivativeFrechet (S°) (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet
      X (intoClosure P S x)
      (intoClosure P S (directionAction P S hL X x)) := by
  unfold HasLieDerivativeFrechet
  apply tendsto_subtype_rng.mpr
  have hd := (P.differentiates (harrisIdentityComponentRealDirection D C X) x.val).tendsto_slope_zero
  refine hd.congr fun t => ?_
  rw [zero_add, zero_smul, D.pointsExp_zero C, map_one, one_apply_eq_self,
    ← harrisIdentityComponent_exp_eq_pointsExp D C X t]
  rfl

private theorem smooth_intoClosure (x : S) :
    intoClosure P S x ∈ smoothVectorsFrechet (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet := by
  let δ := harrisIdentityComponentZeroRepresentation P hP hχ S hK hL
  have hiter (Xs : List (S°).lieAlgebra) :
      iteratedLieDerivativeFrechet (S°) δ.toFrechet Xs (intoClosure P S x) =
        intoClosure P S (Xs.foldr (fun X y => directionAction P S hL X y) x) := by
    induction Xs with
    | nil => rfl
    | cons X Xs ih =>
      rw [iteratedLieDerivativeFrechet_cons, ih,
        (hasLieDerivative_intoClosure P hP hχ S hK hL X _).lieDerivativeFrechet_eq]
      rfl
  intro Xs
  refine ⟨fun X => ?_, δ.continuous_action.comp (continuous_id.prodMk continuous_const)⟩
  rw [hiter Xs, hiter (X :: Xs)]
  exact hasLieDerivative_intoClosure P hP hχ S hK hL X _

/-- A stable Harris summand embeds into the smooth compact-finite vectors of the restricted
representation on its Hilbert closure. -/
def harrisIdentityComponentSummandEmbedding :
    S →ₗ[ℂ] harishChandraSpace (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet :=
  (intoClosure P S).codRestrict _ fun x =>
    ⟨finite_intoClosure P hP hχ S hK hL x, smooth_intoClosure P hP hχ S hK hL x⟩

theorem harrisIdentityComponentSummandEmbedding_injective :
    Function.Injective (harrisIdentityComponentSummandEmbedding P hP hχ S hK hL) := by
  intro x y heq
  apply intoClosure_injective P S
  exact congrArg
    (fun z : harishChandraSpace (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet => z.val) heq

theorem harrisIdentityComponentSummandEmbedding_intertwines_tmul
    {ρ : Representation ℂ (S°).maximalCompact (harishChandraSpace (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet)}
    {dπ : (S°).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet)}
    (hModule : IsHarishChandraModuleOf (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet ρ dπ)
    (X : (S°).lieAlgebra) (x : S) :
    dπ ((1 : ℂ) ⊗ₜ[ℝ] X) (harrisIdentityComponentSummandEmbedding P hP hχ S hK hL x) =
      harrisIdentityComponentSummandEmbedding P hP hχ S hK hL
        (restrictLieAction P.lie S hL ((1 : ℂ) ⊗ₜ[ℝ]
        harrisIdentityComponentRealDirection D C X) x) := by
  apply Subtype.ext
  rw [hModule.2.1 X]
  exact (hasLieDerivative_intoClosure P hP hχ S hK hL X x).lieDerivativeFrechet_eq

end Summand

end Langlands.RealReductive.Bridge
