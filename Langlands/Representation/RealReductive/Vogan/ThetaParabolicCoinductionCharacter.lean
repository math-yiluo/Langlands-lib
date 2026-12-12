import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCenterProjection
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-! # The infinitesimal character of theta-parabolic coinduction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.HarishChandra
open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w u'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "L" => RealReductiveGroup.complexLieAlgebra R
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The ambient center intertwines the actions of a pair whose compact
adjoint action is restricted from an inner-type real reductive group. -/
theorem center_intertwines_of_restricted_adjoint {K : Type u'} [Group K] [TopologicalSpace K]
    {P : HarishChandraPair K L} (X : ModuleRep.{u', u, w} P) (hR : R.IsInnerType)
    (f : K → R.maximalCompact) (hf : ∀ k a, P.ad k a = R.pairAdjoint (f k) a)
    (z : R.envelopingCenter) : X.Intertwines X (lift ℂ X.lieAction z.val) := by
  let d := X.lieAction
  let D := lift ℂ d
  constructor
  · intro k x
    let g : G := f k
    let a := R.complexAdjoint g
    have hK (Y : L) (y : X.Space) :
        X.groupAction k (d Y y) = (d.comp a.toLieHom) Y (X.groupAction k y) := by
      have h := X.isGKModule.2.2.2 k Y y
      rw [hf, VoganThetaParabolic.pairAdjoint_eq_complexAdjoint] at h
      exact h
    have hMap : envelopingHom a.toLieHom = (R.envelopingAdjoint g).toAlgHom := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro Y
      change envelopingHom a.toLieHom (ι ℂ Y) = R.envelopingAdjoint g (ι ℂ Y)
      rw [R.envelopingAdjoint_ι, lift_ι_apply]
      rfl
    have h := lift_apply_map_of_intertwines d (d.comp a.toLieHom) (X.groupAction k) hK z.val x
    rw [lift_comp_apply, hMap, AlgEquiv.coe_toAlgHom,
      innerTypeEnvelopingCenter 𝔸 G R hR g z.val z.property] at h
    exact h.symm
  · intro a x
    have h := congrArg D (Subalgebra.mem_center_iff.mp z.property (ι ℂ a)).symm
    have he := LinearMap.congr_fun h x
    change D z.val (d a x) = d a (D z.val x)
    simpa only [map_mul, Module.End.mul_apply, D, lift_ι_apply] using he

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

private theorem coinduction_counit_kills_nilIdeal
    (W : ModuleRep.{v, u, w} Q.parabolicPair) (C : ModuleRep.{v, u, w} Q.intermediatePair)
    (ε : C.Space →ₗ[ℂ] W.Space) (hε : ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε)
    (hN : ∀ X ∈ Q.nilradical, W.lieAction X = 0)
    (a : U L) (ha : a ∈ generatorRightIdeal Q.ambientNilradical) (x : C.Space) :
    ε (lift ℂ C.lieAction a x) = 0 := by
  let D := lift ℂ C.lieAction
  change ε (D a x) = 0
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨Y, hY, c, rfl⟩ := hb
    obtain ⟨y, hy, rfl⟩ := hY
    rw [map_mul, Module.End.mul_apply, lift_ι_apply]
    change ε (C.lieAction (Q.coinductionMap.lieHom y) (D c x)) = 0
    rw [hε.2.2.1, hN y hy, LinearMap.zero_apply]
  | zero => simp
  | add b c _ _ hb hc => simp only [map_add, LinearMap.add_apply, hb, hc, add_zero]
  | smul b c _ hc => simp only [map_smul, LinearMap.smul_apply, hc, smul_zero]

/-- Coinduction of a parabolic coefficient with trivial nilradical action
has the infinitesimal character obtained from its Levi character by the
unshifted center projection. -/
def ThetaParabolicCoinductionCharacterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (Q : VoganThetaParabolic R)
      (p : R.envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter),
      (∀ z, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
        generatorRightIdeal Q.ambientNilradical) →
    ∀ (W : ModuleRep.{v, u, w} Q.parabolicPair) (C : ModuleRep.{v, u, w} Q.intermediatePair)
      (ε : C.Space →ₗ[ℂ] W.Space),
      ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε →
      (∀ X ∈ Q.nilradical, W.lieAction X = 0) →
    ∀ (χ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ),
      HasSpecifiedInfinitesimalCharacter Q.levi.group (W.lieAction.comp Q.leviToLie) χ →
      HasSpecifiedInfinitesimalCharacter R C.lieAction (χ.comp p)

theorem thetaParabolicCoinductionCharacter : ThetaParabolicCoinductionCharacterStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR Q p hp W C ε hε hN χ hχ z
  let D := lift ℂ C.lieAction
  let a := LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val
  let scalar := algebraMap ℂ (Module.End ℂ C.Space) (χ (p z))
  have hA (x : C.Space) : ε (D a x) = χ (p z) • ε x := by
    have hLie (X : Q.levi.group.complexLieAlgebra) (v : C.Space) :
        ε ((C.lieAction.comp Q.levi.complexInclusion) X v) =
          (W.lieAction.comp Q.leviToLie) X (ε v) :=
      hε.2.2.1 (Q.leviToLie X) v
    have h := lift_apply_map_of_intertwines (C.lieAction.comp Q.levi.complexInclusion)
      (W.lieAction.comp Q.leviToLie) ε hLie (p z).val x
    rw [lift_comp_apply, hχ (p z), Module.algebraMap_end_apply] at h
    exact h
  have hComp : ε.comp (D z.val) = ε.comp scalar := by
    ext x
    have hz := Q.coinduction_counit_kills_nilIdeal W C ε hε hN (z.val - a) (hp z) x
    change ε (D (z.val - a) x) = 0 at hz
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at hz
    change ε (D z.val x) = ε (scalar x)
    rw [hz, hA]
    simp [scalar]
  have hs : C.Intertwines C scalar :=
    ⟨fun _ _ => by simp [scalar], fun _ _ => by simp [scalar]⟩
  have hD : C.Intertwines C (D z.val) :=
    center_intertwines_of_restricted_adjoint C hR Q.levi.compactInclusion (fun _ _ => rfl) z
  obtain ⟨_, _, hUnique⟩ := hε.2.2.2 C (ε.comp scalar)
    (fun k x => by
      change ε (scalar (C.groupAction (Q.coinductionMap.groupHom k) x)) = W.groupAction k (ε (scalar x))
      rw [hs.1]
      exact hε.2.1 k (scalar x))
    (fun Y x => by
      change ε (scalar (C.lieAction (Q.coinductionMap.lieHom Y) x)) = W.lieAction Y (ε (scalar x))
      rw [hs.2]
      exact hε.2.2.1 Y (scalar x))
  exact (hUnique _ ⟨hD, hComp⟩).trans (hUnique _ ⟨hs, rfl⟩).symm

#check ThetaParabolicCoinductionCharacterStatement

end VoganThetaParabolic

end Langlands.RealReductive
