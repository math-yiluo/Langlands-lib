import Langlands.Representation.RealReductive.VoganOppositePBW
import Langlands.Representation.RealReductive.VoganOppositeNilradical
import Langlands.Representation.RealReductive.VoganHomDifferential
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicTensor
import Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
import Langlands.Automorphic.DifferentialInfiniteFiniteProof

/-! # The compact finite model of theta-stable parabolic coinduction -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic

open RealGrading RealReductiveGroup Langlands.Algebra UniversalEnveloping
open Langlands.Archimedean.HarishChandraPair Langlands.FiniteVectors
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra
open private adjointOrbitProperties from
  Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

theorem intermediateTangent_mem_lie {γ : ℝ → Q.levi.group.maximalCompact} {X : R.complexLieAlgebra}
    (h : Q.intermediatePair.IsTangent γ X) : X ∈ Q.lie := by
  have ht : -Q.gradingElement ∈ Q.lie := by
    apply Q.lie.neg_mem
    change _ ∈ Q.lie.toSubmodule
    rw [← Q.grading_nonnegative]
    exact mem_nonnegativeLie_self _
  have hb : ⁅X, -Q.gradingElement⁆ ∈ Q.lie.toSubmodule := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have hd := R.harishChandraPair_isCompatible.hasDerivAt_ad
      (fun t => Q.levi.compactInclusion (γ t)) X h (-Q.gradingElement) φ
    apply hd.unique
    have he (t : ℝ) : φ (Q.intermediatePair.ad (γ t) (-Q.gradingElement)) = 0 :=
      (Q.lie.toSubmodule.mem_dualAnnihilator φ).mp hφ _ (Q.pairAdjoint_mem_lie (γ t) ⟨_,ht⟩)
    exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall he)
  have hx : X ∈ Q.lie.toSubmodule ⊔ Q.oppositeNilradical.toSubmodule := by
    rw [Q.isCompl_oppositeNilradical.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨Y, hy, Z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_lie] at hb
  have hb' := (Q.lie.toSubmodule.add_mem_iff_right (Q.lie.lie_mem hy ht)).mp hb
  have hz' : ⁅-Q.gradingElement, Z⁆ ∈ Q.lie := by
    rw [← lie_skew]
    exact Q.lie.neg_mem hb'
  have hk : ⁅-Q.gradingElement, Z⁆ = 0 :=
    Submodule.disjoint_def.mp Q.isCompl_oppositeNilradical.disjoint _ hz'
      (lie_mem_positivePart (mem_nonnegativeLie_self _) hz)
  have hz0 : Z = 0 := Submodule.disjoint_def.mp (disjoint_ker_positivePart (-Q.gradingElement)) _ hk hz
  rwa [hz0, add_zero]

namespace Coinduced

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "B" => Q.levi.group.maximalCompact

/-- The adjoint action on the ambient enveloping algebra, restricted to the compact Levi. -/
def adjoint : Representation ℂ B (U) :=
  (CompactEnvelopingInduction.adjointRepresentation R).comp Q.levi.compactInclusion

theorem adjoint_apply (k : B) (a : U) :
    adjoint Q k a = R.envelopingAdjoint (Q.levi.compactInclusion k : G) a := rfl

theorem adjoint_generator (k : B) (X : R.complexLieAlgebra) :
    adjoint Q k (ι ℂ X) = ι ℂ (Q.intermediatePair.ad k X) := by
  rw [adjoint_apply, envelopingAdjoint_ι, ← pairAdjoint_eq_complexAdjoint]
  rfl

theorem adjoint_mul (k : B) (a b : U) :
    adjoint Q k (a * b) = adjoint Q k a * adjoint Q k b := by
  simp only [adjoint_apply, map_mul]

theorem adjoint_orbits : Langlands.Representation.HasContinuousFiniteOrbits (adjoint Q) := by
  constructor
  · intro a
    let ρ := CompactEnvelopingInduction.adjointRepresentation R
    have : FiniteDimensional ℂ (orbitSpan ρ a) := (adjointOrbitProperties R a).1
    apply Submodule.finiteDimensional_of_le (S₂ := orbitSpan ρ a)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact action_mem_orbitSpan ρ (Q.levi.compactInclusion k) a
  · intro a l
    exact ((adjointOrbitProperties R a).2.1 l).comp Q.levi.continuous_compactInclusion

variable (W : ModuleRep.{v,u,w} Q.parabolicPair)
local notation "H" => (U) →ₗ[ℂ] W.Space

/-- All left-equivariant linear maps, before passing to finite vectors. -/
abbrev algebraic := leftEquivariantMaps Q.lie.incl (lift ℂ W.lieAction)

theorem mem_algebraic_iff (f : H) : f ∈ algebraic Q W ↔
    ∀ (X : Q.lie) (a : U), f (ι ℂ (X : R.complexLieAlgebra) * a) = W.lieAction X (f a) := by
  constructor
  · intro h X a
    have he := h (ι ℂ X) a
    rw [LieEnvelopingEquiv.map_generator, lift_ι_apply] at he
    exact he
  · intro h b a
    induction b using envInduction generalizing a with
    | algebraMap c =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
      rfl
    | ι X => rw [LieEnvelopingEquiv.map_generator, lift_ι_apply]; exact h X a
    | add b c hb hc => rw [map_add, add_mul, map_add, hb, hc, map_add, LinearMap.add_apply]
    | mul b c hb hc => rw [map_mul (LieEnvelopingEquiv.map Q.lie.incl), mul_assoc, hb, hc, map_mul (lift ℂ W.lieAction), Module.End.mul_apply]

/-- Conjugation on the space of linear maps into the coefficients. -/
abbrev ambientAction := (adjoint Q).linHom W.groupAction

theorem action_mem (k : B) {f : H} (hf : f ∈ algebraic Q W) :
    ambientAction Q W k f ∈ algebraic Q W := by
  rw [mem_algebraic_iff] at hf ⊢
  intro X a
  simp only [ambientAction, Representation.linHom_apply, LinearMap.comp_apply,
    adjoint_mul, adjoint_generator]
  change W.groupAction k (f (ι ℂ ((Q.parabolicPair.ad k⁻¹ X : Q.lie) : R.complexLieAlgebra) * _)) = _
  rw [hf, W.isGKModule.2.2.2, ← Module.End.mul_apply (Q.parabolicPair.ad k), ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

/-- Vectors in algebraic coinduction with finite-dimensional compact Levi orbit span. -/
def space : Submodule ℂ (H) := algebraic Q W ⊓
  (FiniteVectors.subrepresentation (ambientAction Q W)).toSubmodule

def groupAction : Representation ℂ B (space Q W) :=
  (ambientAction Q W).subrepresentation (space Q W) fun k _ hf =>
    ⟨action_mem Q W k hf.1, IsFiniteVector.action hf.2 k⟩

/-- Infinitesimal right translation of the argument. -/
def shift : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (H) where
  toFun X := (LinearMap.llcomp ℂ (U) (U) W.Space).flip (LinearMap.mulRight ℂ (ι ℂ X))
  map_add' X Y := by
    ext f a
    change f (a * ι ℂ (X + Y)) = f (a * ι ℂ X) + f (a * ι ℂ Y)
    rw [map_add, mul_add, map_add]
  map_smul' c X := by
    ext f a
    change f (a * ι ℂ (c • X)) = c • f (a * ι ℂ X)
    rw [map_smul, mul_smul_comm, map_smul]
  map_lie' {X Y} := by
    ext f a
    change f (a * ι ℂ ⁅X,Y⁆) = f (a * ι ℂ X * ι ℂ Y) - f (a * ι ℂ Y * ι ℂ X)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_sub, map_sub, mul_assoc, mul_assoc]

theorem shift_covariance (k : B) (X : R.complexLieAlgebra) (f : H) :
    ambientAction Q W k (shift Q W X f) = shift Q W (Q.intermediatePair.ad k X)
      (ambientAction Q W k f) := by
  ext a
  change W.groupAction k (f (adjoint Q k⁻¹ a * ι ℂ X)) =
    W.groupAction k (f (adjoint Q k⁻¹ (a * ι ℂ (Q.intermediatePair.ad k X))))
  rw [adjoint_mul, adjoint_generator, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply]

theorem shift_mem (X : R.complexLieAlgebra) (f : H) (hf : f ∈ space Q W) :
    shift Q W X f ∈ space Q W := by
  constructor
  · intro b a
    change f (LieEnvelopingEquiv.map Q.lie.incl b * a * ι ℂ X) = _
    rw [mul_assoc]
    exact hf.1 b _
  · exact isFiniteVector_bilinear_of_covariance (ambientAction Q W) (shift Q W).toLinearMap
      X hf.2 (fun k => ⟨_, shift_covariance Q W k X f⟩)

def lieAction : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (space Q W) where
  toFun X := (shift Q W X).restrict (shift_mem Q W X)
  map_add' X Y := by ext1 f; exact Subtype.ext (LinearMap.congr_fun (map_add (shift Q W) X Y) f)
  map_smul' c X := by ext1 f; exact Subtype.ext (LinearMap.congr_fun (map_smul (shift Q W) c X) f)
  map_lie' {X Y} := by ext1 f; exact Subtype.ext (LinearMap.congr_fun (LieHom.map_lie (shift Q W) X Y) f)

private theorem derivative {γ : ℝ → B} {X : R.complexLieAlgebra}
    (h : Q.intermediatePair.IsTangent γ X) (f : space Q W) (l : (H) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => l (ambientAction Q W (γ t) f.val)) (l (shift Q W X f.val)) 0 := by
  let Y : Q.lie := ⟨X, Q.intermediateTangent_mem_lie h⟩
  let D : Module.End ℂ (U) := LinearMap.mulLeft ℂ (ι ℂ (-X)) - LinearMap.mulRight ℂ (ι ℂ (-X))
  have hd (a : U) (p : (U) →ₗ[ℂ] ℂ) :
      HasDerivAt (fun t => p (adjoint Q (γ t)⁻¹ a)) (p (D a)) 0 :=
    (adjointOrbitProperties R a).2.2 (fun t => Q.levi.compactInclusion (γ t)⁻¹)
      (-X) (Q.intermediateTangent_inv h) p
  have he : homDifferential D (W.lieAction Y) f.val = shift Q W X f.val := by
    ext a
    change W.lieAction Y (f.val a) + f.val (ι ℂ (-X) * a - a * ι ℂ (-X)) = f.val (a * ι ℂ X)
    have hfa : f.val (ι ℂ X * a) = W.lieAction Y (f.val a) :=
      (mem_algebraic_iff Q W f.val).mp f.property.1 Y a
    rw [map_neg, neg_mul, mul_neg, map_sub, map_neg, map_neg, hfa]
    abel
  rw [← he]
  exact hasDerivAt_linHom (ρ := adjoint Q) (σ := W.groupAction) (Q.intermediateTangent_one h)
    (adjoint_orbits Q).1 hd (W.isGKModule.2.2.1 γ Y h) f.property.2 l

set_option maxHeartbeats 1200000 in
theorem isGKModule : Q.intermediatePair.IsGKModule (groupAction Q W) (lieAction Q W) := by
  refine ⟨?_, ?_, ?_, fun k X f => Subtype.ext (shift_covariance Q W k X f.val)⟩
  · intro f
    let i : (groupAction Q W).IntertwiningMap (ambientAction Q W) :=
      (space Q W).subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
    exact (isFiniteVector_map_iff i Subtype.val_injective f).mp f.property.2
  · intro f l
    obtain ⟨p, hp⟩ := LinearMap.exists_extend l
    rw [← hp]
    exact continuous_linHom (adjoint_orbits Q) (σ := W.groupAction)
      ⟨W.isGKModule.1, W.isGKModule.2.1⟩ f.property.2 p
  · intro γ X h f l
    obtain ⟨p, hp⟩ := LinearMap.exists_extend l
    rw [← hp]
    exact derivative Q W h f p

/-- The module on the compact finite part of algebraic coinduction. -/
def moduleRep : ModuleRep.{v,u,max u w} Q.intermediatePair where
  Space := space Q W
  groupAction := groupAction Q W
  lieAction := lieAction Q W
  isGKModule := isGKModule Q W

/-- Evaluation of a coinduced vector at the unit of the enveloping algebra. -/
def counit : (moduleRep Q W).Space →ₗ[ℂ] W.Space :=
  (LinearMap.applyₗ (1 : U)).comp (space Q W).subtype

end Coinduced
end Langlands.RealReductive.VoganThetaParabolic
