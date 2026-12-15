import Langlands.Representation.RealReductive.Vogan.EnvelopingCentralLift
import Langlands.Representation.RealReductive.Vogan.ZuckermanCentralSplit

/-! # Central splitting for coinduction from a quotient -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra
open EnvelopingCentralLift
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (Q : VoganThetaParabolic R)
  (W₀ W : ModuleRep.{0,0,0} Q.parabolicPair) (p : W.Space →ₗ[ℂ] W₀.Space)
  (C₀ C : ModuleRep.{0,0,0} Q.intermediatePair)
  (ε₀ : C₀.Space →ₗ[ℂ] W₀.Space) (ε : C.Space →ₗ[ℂ] W.Space)
  (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- Separation on the full Lie coinduction of the kernel of the coefficient map. -/
def KillsCovariantKernel (z : R.envelopingCenter) : Prop :=
  ∀ f : U →ₗ[ℂ] W.Space, Covariant Q.lie W.lieAction f → p.comp f = 0 → f z.val = 0

private theorem liftCounit (hp : W.Intertwines W₀ p) (hs : Function.Surjective p)
    (h₀ : ModuleRep.IsRightAdjointValue Q.coinductionMap W₀ C₀ ε₀)
    (z : R.envelopingCenter) (hz : lift ℂ C₀.lieAction z.val = 1)
    (hk : KillsCovariantKernel Q W₀ W p z) :
    ∃ g : C₀.Space →ₗ[ℂ] W.Space, p.comp g = ε₀ ∧
      (∀ k x, g (C₀.groupAction k x) = W.groupAction k (g x)) ∧
      (∀ A : Q.lie, ∀ x, g (C₀.lieAction A.val x) = W.lieAction A (g x)) := by
  obtain ⟨g, ⟨hg, he⟩, hu⟩ := centralLift Q.lie W.lieAction W₀.lieAction p C₀.lieAction z.val
    (Subalgebra.mem_center_iff.mp z.property) hz hp.2 hs hk ε₀ h₀.2.2.1
  refine ⟨g,he,?_,hg⟩
  intro k x
  let t := (W.groupAction k⁻¹).comp (g.comp (C₀.groupAction k))
  have h : t = g := by
    apply hu
    constructor
    · intro A y
      change W.groupAction k⁻¹ (g (C₀.groupAction k (C₀.lieAction A.val y))) =
        W.lieAction A (W.groupAction k⁻¹ (g (C₀.groupAction k y)))
      rw [C₀.isGKModule.2.2.2 k A.val y]
      change W.groupAction k⁻¹ (g (C₀.lieAction (Q.parabolicPair.ad k A).val _)) = _
      have ha : Q.parabolicPair.ad k⁻¹ (Q.parabolicPair.ad k A) = A := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hg, W.isGKModule.2.2.2 k⁻¹, ha]
    · ext y
      change p (W.groupAction k⁻¹ (g (C₀.groupAction k y))) = ε₀ y
      have hε : ε₀ (C₀.groupAction k y) = W₀.groupAction k (ε₀ y) := h₀.2.1 k y
      rw [hp.1,MonoidHom.id_apply,show p (g (C₀.groupAction k y)) = _ from LinearMap.congr_fun he _,hε,
        ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← LinearMap.congr_fun h x]
  change g (C₀.groupAction k x) = W.groupAction k (W.groupAction k⁻¹ (g (C₀.groupAction k x)))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- A quotient induces a split projection of coinductions if its kernel is
separated from the retained character by a central element. -/
def ThetaParabolicCoinductionQuotientStatement : Prop :=
  R.IsInnerType → W.Intertwines W₀ p → Function.Surjective p →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W₀ C₀ ε₀ →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε →
  HasSpecifiedInfinitesimalCharacter R C₀.lieAction χ →
  ∀ z : R.envelopingCenter, χ z = 1 → KillsCovariantKernel Q W₀ W p z →
  ∃ (j : C₀.Space →ₗ[ℂ] C.Space) (q : C.Space →ₗ[ℂ] C₀.Space),
    C₀.Intertwines C j ∧ C.Intertwines C₀ q ∧ ε₀.comp q = p.comp ε ∧
      q.comp j = LinearMap.id ∧ j.comp q = lift ℂ C.lieAction z.val

theorem thetaParabolicCoinductionQuotient :
    ThetaParabolicCoinductionQuotientStatement Q W₀ W p C₀ C ε₀ ε χ := by
  intro hR hp hs h₀ h hχ z hz hk
  have hfix : lift ℂ C₀.lieAction z.val = 1 := by rw [hχ z,hz,map_one]
  obtain ⟨g,he,hgk,hgl⟩ := liftCounit Q W₀ W p C₀ ε₀ hp hs h₀ z hfix hk
  obtain ⟨j, ⟨hj, hjε⟩, _⟩ := h.2.2.2 C₀ g hgk hgl
  obtain ⟨q, hq, hqε⟩ := h.lift_intertwiner h₀ hp
  refine ⟨j,q,hj,hq,hqε,?_,?_⟩
  · have hid : C₀.Intertwines C₀ LinearMap.id := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    apply h₀.intertwiner_ext (hq.comp hj) hid
    rw [← LinearMap.comp_assoc,hqε,LinearMap.comp_assoc,hjε,he,LinearMap.comp_id]
  · let D := lift ℂ C.lieAction z.val
    have hD : C.Intertwines C D :=
      center_intertwines_of_restricted_adjoint C hR Q.levi.compactInclusion (fun _ _ => rfl) z
    apply h.intertwiner_ext (hj.comp hq) hD
    rw [← LinearMap.comp_assoc,hjε]
    ext x
    let f : U →ₗ[ℂ] W.Space := (ε - g.comp q).comp
      ((LinearMap.applyₗ (R := ℂ) x).comp (lift ℂ C.lieAction).toLinearMap)
    have hf : Covariant Q.lie W.lieAction f := by
      intro A u
      let y := lift ℂ C.lieAction u x
      change (ε - g.comp q) (lift ℂ C.lieAction (ι ℂ A.val * u) x) =
        W.lieAction A (ε y - g (q y))
      rw [map_mul,Module.End.mul_apply,lift_ι_apply,LinearMap.sub_apply,LinearMap.comp_apply,
        hq.2,LieHom.id_apply,hgl,map_sub]
      exact congrArg (fun t => t - W.lieAction A (g (q y))) (h.2.2.1 A y)
    have hpf : p.comp f = 0 := by
      ext u
      let y := lift ℂ C.lieAction u x
      change p (ε y - g (q y)) = 0
      rw [map_sub,show p (g (q y)) = _ from LinearMap.congr_fun he _]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hqε y).symm
    have ht := hk f hf hpf
    change ε (D x) - g (q (D x)) = 0 at ht
    have hx := lift_apply_map_of_intertwines C.lieAction C₀.lieAction q
      (fun A y => hq.2 A y) z.val x
    rw [hfix,Module.End.one_apply] at hx
    change q (D x) = q x at hx
    rw [hx] at ht
    exact (sub_eq_zero.mp ht).symm

#check ThetaParabolicCoinductionQuotientStatement
end Langlands.RealReductive.VoganThetaParabolic
