import Langlands.Representation.RealReductive.Vogan.DerivedComparison
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionSplit

/-! # Central projections on derived Zuckerman values -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.VoganThetaParabolic

open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra
open ModuleCochainComplex

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (Q : VoganThetaParabolic R)
  {C₀ C : ModuleRep.{v, u, w} Q.intermediatePair} {n : ℕ}
  {H₀ H : ModuleRep.{v, u, w'} R.harishChandraPair}

private def centralComparison {K : Type v} [Group K] [TopologicalSpace K]
    {P : HarishChandraPair K R.complexLieAlgebra} (I : ModuleCochainComplex.{v, u, w} P)
    (hR : R.IsInnerType) (f : K → R.maximalCompact) (hf : ∀ k a, P.ad k a = R.pairAdjoint (f k) a)
    (z : R.envelopingCenter) : Comparison I I where
  app k := lift ℂ (I.term k).lieAction z.val
  int k := center_intertwines_of_restricted_adjoint (I.term k) hR f hf z
  comm k := LinearMap.ext fun x => (lift_apply_map_of_intertwines _ _ (I.d k)
    (fun a y => (I.d_intertwines k).2 a y) z.val x).symm

theorem zuckerman_lifts_center (hR : R.IsInnerType)
    (D : DerivedPresentation Q.zuckermanMap n C H) (z : R.envelopingCenter) :
    D.Lifts D (lift ℂ C.lieAction z.val) (lift ℂ H.lieAction z.val) := by
  let f := centralComparison D.I hR Q.levi.compactInclusion (fun _ _ => rfl) z
  let g := centralComparison D.J hR id (fun _ _ => rfl) z
  refine ⟨f, g, LinearMap.ext fun x => ?_, fun k => LinearMap.ext fun x => ?_, fun x => ?_⟩
  · exact (lift_apply_map_of_intertwines _ _ D.a (fun a y => D.ha.2 a y) z.val x).symm
  · exact lift_apply_map_of_intertwines (D.J.term k).lieAction (D.I.term k).lieAction (D.c k)
      (fun a y => (D.hc k).2.2.1 a y) z.val x
  · let A := ModuleRep.kerModule (D.J.d_intertwines n)
    have he := lift_apply_map_of_intertwines A.lieAction H.lieAction D.p
      (fun a y => D.hp.2 a y) z.val x
    rw [← he]
    apply congrArg D.p
    exact Subtype.ext (lift_apply_map_of_intertwines A.lieAction (D.J.term n).lieAction
      (LinearMap.ker (D.J.d n)).subtype
      (fun a y => (ModuleRep.kerModule_inclusion (D.J.d_intertwines n)).2 a y) z.val x)

/-- A central splitting of intermediate modules passes to any witnessed
derived values in a common degree. -/
theorem zuckerman_central_split (hR : R.IsInnerType)
    {j : C₀.Space →ₗ[ℂ] C.Space} {q : C.Space →ₗ[ℂ] C₀.Space} {z : R.envelopingCenter}
    (hj : C₀.Intertwines C j) (hq : C.Intertwines C₀ q) (hl : q.comp j = LinearMap.id)
    (hr : j.comp q = lift ℂ C.lieAction z.val)
    (h₀ : IsDerivedRightAdjointValue Q.zuckermanMap n C₀ H₀)
    (h : IsDerivedRightAdjointValue Q.zuckermanMap n C H) :
    ∃ (a : H₀.Space →ₗ[ℂ] H.Space) (b : H.Space →ₗ[ℂ] H₀.Space),
      H₀.Intertwines H a ∧ H.Intertwines H₀ b ∧ b.comp a = LinearMap.id ∧
        a.comp b = lift ℂ H.lieAction z.val := by
  obtain ⟨D⟩ := DerivedPresentation.nonempty h₀
  obtain ⟨E⟩ := DerivedPresentation.nonempty h
  obtain ⟨a, ha, hja⟩ := D.lifts E hj
  obtain ⟨b, hb, hqb⟩ := E.lifts D hq
  have hba := hqb.comp hja
  have hab := hja.comp hqb
  rw [hl] at hba
  rw [hr] at hab
  exact ⟨a, b, ha, hb, hba.unique D.lifts_id, hab.unique (zuckerman_lifts_center Q hR E z)⟩

private theorem fixed_of_power {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (ht : ∀ x, T (T x) = T x) (m : ℕ) (x : V)
    (hx : ((T - 1) ^ m) x = 0) : T x = x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hx
    rw [hx, map_zero]
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply] at hx
    have he := ih _ hx
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, ht, sub_self] at he
    exact sub_eq_zero.mp he.symm

variable (W₀ W : ModuleRep.{v, u, w} Q.parabolicPair) (i : W₀.Space →ₗ[ℂ] W.Space)
  (C₀ C : ModuleRep.{v, u, w} Q.intermediatePair)
  (ε₀ : C₀.Space →ₗ[ℂ] W₀.Space) (ε : C.Space →ₗ[ℂ] W.Space)
  (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (n : ℕ) (H₀ H : ModuleRep.{v, u, w'} R.harishChandraPair)

/-- Projection onto the generalized infinitesimal character in degree `n`. -/
def ZuckermanCentralSplitStatement : Prop :=
  R.IsInnerType → W₀.Intertwines W i → Function.Injective i →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W₀ C₀ ε₀ →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε →
  HasSpecifiedInfinitesimalCharacter R C₀.lieAction χ →
  CoinductionCenterLowers.{u,v,w,w} Q W.lieAction χ ⊤ (LinearMap.range i) →
  IsDerivedRightAdjointValue Q.zuckermanMap n C₀ H₀ →
  IsDerivedRightAdjointValue Q.zuckermanMap n C H →
  ∃ (z : R.envelopingCenter) (a : H₀.Space →ₗ[ℂ] H.Space) (b : H.Space →ₗ[ℂ] H₀.Space),
    χ z = 1 ∧ H₀.Intertwines H a ∧ H.Intertwines H₀ b ∧ b.comp a = LinearMap.id ∧
      a.comp b = lift ℂ H.lieAction z.val ∧
      ∀ x : H.Space, x ∈ LinearMap.range a ↔ ∀ t : R.envelopingCenter, ∃ m : ℕ,
        ((lift ℂ H.lieAction t.val - algebraMap ℂ (Module.End ℂ H.Space) (χ t)) ^ m) x = 0

theorem zuckermanCentralSplit : ZuckermanCentralSplitStatement Q W₀ W i C₀ C ε₀ ε χ n H₀ H := by
  intro hR hi hinj hc₀ hc hχ hl hh₀ hh
  obtain ⟨z, j, q, hz, hj, hq, _, hqj, hjq⟩ :=
    thetaParabolicCoinductionSplit Q W₀ W i C₀ C ε₀ ε χ hR hi hinj hc₀ hc hχ hl
  obtain ⟨a, b, ha, hb, hba, hab⟩ := zuckerman_central_split Q hR hj hq hqj hjq hh₀ hh
  refine ⟨z, a, b, hz, ha, hb, hba, hab, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩ t
    have he := lift_apply_map_of_intertwines H₀.lieAction H.lieAction a
      (fun A v => ha.2 A v) t.val y
    have hχ₀ := zuckermanInfinitesimalCharacter _ _ R hR Q n C₀ H₀ χ hh₀ hχ
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, ← he, hχ₀ t, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul, sub_self]
  · intro hx
    obtain ⟨m, hm⟩ := hx z
    rw [hz, map_one] at hm
    have hIdem (y : H.Space) : lift ℂ H.lieAction z.val (lift ℂ H.lieAction z.val y) =
        lift ℂ H.lieAction z.val y := by
      rw [← hab, LinearMap.comp_apply, LinearMap.comp_apply]
      exact congrArg a (LinearMap.congr_fun hba (b y))
    exact ⟨b x, (LinearMap.congr_fun hab x).trans (fixed_of_power _ hIdem m x hm)⟩

#check ZuckermanCentralSplitStatement

end Langlands.RealReductive.VoganThetaParabolic
