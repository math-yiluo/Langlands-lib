import Langlands.Representation.RealReductive.VoganCoinduced
import Langlands.Representation.RealReductive.VoganCompactIntermediate
import Langlands.Representation.RealReductive.VoganParabolicInflation

/-! # Enveloping induction from the compact Levi to the intermediate pair -/

open scoped TensorProduct
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair Langlands.Algebra UniversalEnvelopingAlgebra
open Langlands.FiniteVectors
open Langlands.Representation (HasContinuousFiniteOrbits)
open CompactEnvelopingInduction (coefficientAction)
open private compactEnvelopingAdjoint coefficientAction_adjoint from
  Langlands.Representation.RealReductive.CompactEnvelopingInduction
open private adjointOrbitProperties hasDerivAt_bilinear_orbit from
  Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "L" => Q.levi.group
local notation "B" => Q.levi.group.maximalCompact
local notation "j" => Q.levi.compactInclusion
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ρ" => Coinduced.adjoint Q

/-- The compact Levi algebra included in the ambient Lie algebra. -/
def compactLeviMap : (L).kAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  R.kAlgebra.incl.comp Q.compactLieInclusion

theorem compactLeviMap_ad (k : B) (Z : (L).kAlgebra) :
    Q.compactLeviMap ((L).compactPair.ad k Z) = Q.intermediatePair.ad k (Q.compactLeviMap Z) :=
  Q.levi.map_pairAdjoint k Z.val

theorem lift_intermediate_tangent {γ : ℝ → B} {X : R.complexLieAlgebra}
    (h : Q.intermediatePair.IsTangent γ X) :
    ∃ Z : (L).kAlgebra, Q.compactLeviMap Z = X ∧ (L).compactPair.IsTangent γ Z := by
  let Y : Q.lie := ⟨X,Q.intermediateTangent_mem_lie h⟩
  have ht : (L).harishChandraPair.IsTangent γ (Q.projection Y) := Q.projectionMap_isGeometric.2 γ Y h
  refine ⟨⟨_,(L).harishChandraPair_isCompatible.tangent_mem_kAlgebra γ _ ht⟩,?_,ht⟩
  change Q.levi.complexInclusion (Q.projection Y) = X
  obtain ⟨_,a,ha,_⟩ := (show R.IsPairTangent (fun t => j (γ t)) X from h)
  let b : (L).lieAlgebra := ⟨a,Q.mem_levi_of_real a (ha ▸ Y.property)⟩
  have e : Y = Q.leviToLie ((1 : ℂ) ⊗ₜ[ℝ] b) := Subtype.ext ha
  rw [show Q.projection Y = (1 : ℂ) ⊗ₜ[ℝ] b from (congrArg Q.projection e).trans (Q.projectionOnLevi _)]
  exact ha.symm

namespace LeviInduced

/-- The enveloping algebra inclusion used for balancing. -/
def inclusion : UniversalEnvelopingAlgebra ℂ (L).kAlgebra →ₐ[ℂ] (U) :=
  LieEnvelopingEquiv.map Q.compactLeviMap

theorem inclusion_adjoint (k : B) (b : UniversalEnvelopingAlgebra ℂ (L).kAlgebra) :
    R.envelopingAdjoint (j k : G) (inclusion Q b) = inclusion Q (compactEnvelopingAdjoint k b) := by
  have h : (R.envelopingAdjoint (j k : G)).toAlgHom.comp (inclusion Q) =
      (inclusion Q).comp (compactEnvelopingAdjoint k) := by
    apply envelopingAlgHom_ext
    intro X
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,inclusion,compactEnvelopingAdjoint,
      LieEnvelopingEquiv.map_generator,RealReductiveGroup.envelopingAdjoint_ι]
    rw [← pairAdjoint_eq_complexAdjoint (j k)]
    exact congrArg (ι ℂ) (Q.compactLeviMap_ad k X).symm
  exact DFunLike.congr_fun h b

variable (E : ModuleRep.{v,u,w} Q.levi.group.compactPair)

/-- Balanced tensors over the enveloping algebra of the compact Levi. -/
abbrev space := InducedAlgebraModule.Space (inclusion Q) (coefficientAction E)
local notation "S" => InducedAlgebraModule.relations (inclusion Q) (coefficientAction E)

private theorem stable (k : B) : (S) ≤ (S).comap (((ρ).tprod E.groupAction) k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,x,rfl⟩
  change ((ρ).tprod E.groupAction) k _ ∈ (S)
  simp only [map_sub,Representation.tprod_apply,TensorProduct.map_tmul,Coinduced.adjoint_apply]
  rw [map_mul,inclusion_adjoint,coefficientAction_adjoint]
  exact Submodule.subset_span
    ⟨R.envelopingAdjoint (j k : G) a,compactEnvelopingAdjoint k b,E.groupAction k x,rfl⟩

/-- Diagonal action of the compact Levi. -/
def groupAction : Representation ℂ (B) (space Q E) :=
  ((ρ).tprod E.groupAction).quotient (S) (stable Q E)

/-- Lie action by left multiplication. -/
def lieAction : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (space Q E) :=
  (InducedAlgebraModule.action (inclusion Q) (coefficientAction E)).toLieHom.comp (ι ℂ)

/-- Pure tensors in the quotient. -/
def tensor (a : U) (x : E.Space) : space Q E :=
  InducedAlgebraModule.tensor (inclusion Q) (coefficientAction E) a x

theorem group_tensor (k : B) (a : U) (x : E.Space) :
    groupAction Q E k (tensor Q E a x) = tensor Q E ((ρ) k a) (E.groupAction k x) := by
  change (S).mkQ (TensorProduct.map ((ρ) k) (E.groupAction k) (a ⊗ₜ[ℂ] x)) = _
  rw [TensorProduct.map_tmul]
  rfl

theorem lie_tensor (X : R.complexLieAlgebra) (a : U) (x : E.Space) :
    lieAction Q E X (tensor Q E a x) = tensor Q E (ι ℂ X * a) x :=
  InducedAlgebraModule.action_tensor (inclusion Q) (coefficientAction E) (ι ℂ X) a x

theorem balance (Z : (L).kAlgebra) (a : U) (x : E.Space) :
    tensor Q E (a * ι ℂ (Q.compactLeviMap Z)) x = tensor Q E a (E.lieAction Z x) := by
  have h := InducedAlgebraModule.balance (inclusion Q) (coefficientAction E) a (ι ℂ Z) x
  rw [show inclusion Q (ι ℂ Z) = ι ℂ (Q.compactLeviMap Z) from
    LieEnvelopingEquiv.map_generator Q.compactLeviMap Z,
    show coefficientAction E (ι ℂ Z) = E.lieAction Z from lift_ι_apply ℂ E.lieAction Z] at h
  exact h

private theorem tensor_deriv {γ : ℝ → B} {X : R.complexLieAlgebra}
    (h : Q.intermediatePair.IsTangent γ X) (a : U) (x : E.Space) (l : Module.Dual ℂ (space Q E)) :
    HasDerivAt (fun t => l (groupAction Q E (γ t) (tensor Q E a x)))
      (l (lieAction Q E X (tensor Q E a x))) 0 := by
  obtain ⟨Z,rfl,hZ⟩ := Q.lift_intermediate_tangent h
  have hd := hasDerivAt_bilinear_orbit (ρ) E.groupAction (Q.intermediateTangent_one h)
    ((Coinduced.adjoint_orbits Q).1 a)
    (show ∀ φ : (U) →ₗ[ℂ] ℂ, HasDerivAt (fun t => φ ((ρ) (γ t) a))
      (φ (ι ℂ (Q.compactLeviMap Z) * a - a * ι ℂ (Q.compactLeviMap Z))) 0 from
      (adjointOrbitProperties R a).2.2 (fun t => j (γ t)) _ h)
    (E.isGKModule.2.2.1 γ Z hZ x) (TensorProduct.curry (l.comp (S).mkQ))
  let b := ι ℂ (Q.compactLeviMap Z)
  change HasDerivAt (fun t => l (tensor Q E ((ρ) (γ t) a) (E.groupAction (γ t) x)))
    (l (tensor Q E (b * a - a * b) x) + l (tensor Q E a (E.lieAction Z x))) 0 at hd
  have hsub : tensor Q E (b * a - a * b) x = tensor Q E (b * a) x - tensor Q E (a * b) x :=
    ((S).mkQ.comp ((TensorProduct.mk ℂ (U) E.Space).flip x)).map_sub _ _
  rw [hsub,map_sub,show tensor Q E (a * b) x = _ from balance Q E Z a x,sub_add_cancel] at hd
  simpa only [group_tensor,lie_tensor] using hd

set_option maxHeartbeats 800000 in
theorem compatible : Q.intermediatePair.IsGKModule (groupAction Q E) (lieAction Q E) := by
  let σ := (ρ).tprod E.groupAction
  have hσ : HasContinuousFiniteOrbits σ := (Coinduced.adjoint_orbits Q).tprod
    ⟨E.isGKModule.1,E.isGKModule.2.1⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := (S).mkQ_surjective y
    let : Module.Finite ℂ (orbitSpan σ z) := hσ.1 z
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan σ z).map (S).mkQ)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨σ k z,action_mem_orbitSpan σ k z,rfl⟩
  · intro y l
    obtain ⟨z,rfl⟩ := (S).mkQ_surjective y
    exact hσ.2 z (l.comp (S).mkQ)
  · intro γ X h y l
    obtain ⟨z,rfl⟩ := (S).mkQ_surjective y
    induction z using TensorProduct.inductionOn with
    | tmul a x => exact tensor_deriv Q E h a x l
    | add _ _ ha hb => simpa only [map_add] using ha.fun_add hb
  · intro k X y
    obtain ⟨z,rfl⟩ := (S).mkQ_surjective y
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      change groupAction Q E k (lieAction Q E X (tensor Q E a x)) =
        lieAction Q E (Q.intermediatePair.ad k X) (groupAction Q E k (tensor Q E a x))
      rw [lie_tensor,group_tensor,group_tensor,lie_tensor,Coinduced.adjoint_mul,Coinduced.adjoint_generator]
    | add _ _ ha hb => simp only [map_add,ha,hb]

/-- The induced module of the intermediate pair. -/
def moduleRep : ModuleRep.{v,u,max u w} Q.intermediatePair where
  Space := space Q E
  groupAction := groupAction Q E
  lieAction := lieAction Q E
  isGKModule := compatible Q E

end LeviInduced
end Langlands.RealReductive.VoganThetaParabolic
