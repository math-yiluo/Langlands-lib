import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCompactCentralProjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDecreasingSegmentHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentSupportCharacter

/-! # Descent of a central projection through segment fusion -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open private submodule_of_realPair from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDecreasingSegmentHead

variable {n : ℕ} {D H L : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
  {χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ}

/-- A central operator with value one at the specified character splits an
embedded module of that character if its image lies in the embedding. -/
theorem RealSegmentCentralProjection.of_embedding
    (hL : HasSpecifiedInfinitesimalCharacter (glReal n) L.lieAction χ)
    (z : (glReal n).envelopingCenter) (hz : χ z = 1)
    (i : L.Space →ₗ[ℂ] H.Space) (hi : L.Intertwines H i) (inj : Function.Injective i)
    (hr : LinearMap.range (lift ℂ H.lieAction z.val) ≤ LinearMap.range i) :
    RealSegmentCentralProjection χ L H := by
  obtain ⟨s,hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let b := s.comp (lift ℂ H.lieAction z.val)
  have hib (x) : i (b x) = lift ℂ H.lieAction z.val x := by
    obtain ⟨y,hy⟩ := hr (LinearMap.mem_range_self (lift ℂ H.lieAction z.val) x)
    rw [show b x = s (lift ℂ H.lieAction z.val x) from rfl, ← hy]
    exact congrArg i (LinearMap.congr_fun hs y)
  apply RealSegmentCentralProjection.of_split hL z hz i b hi _ _ (LinearMap.ext hib)
  · constructor
    · intro k x
      apply inj
      change i (b (H.groupAction k x)) = i (L.groupAction k (b x))
      rw [hib,hi.1,hib,realPair_center_compact,MonoidHom.id_apply]
    · intro X x
      apply inj
      change i (b (H.lieAction X x)) = i (L.lieAction X (b x))
      rw [hib,hi.2,hib,lift_center_commutes_lie]
      rfl
  · ext y
    apply inj
    change i (b (i y)) = i y
    rw [hib,← lift_apply_map_of_intertwines L.lieAction H.lieAction i (fun X v => hi.2 X v),
      hL z,hz,map_one,Module.End.one_apply]

private theorem projection_of_factor
    (hd : HasSpecifiedInfinitesimalCharacter (glReal n) D.lieAction χ)
    (z : (glReal n).envelopingCenter) (hz : χ z = 1)
    (hne : ∃ x, lift ℂ H.lieAction z.val x ≠ 0)
    (q : D.Space →ₗ[ℂ] L.Space) (hq : D.Intertwines L q) (sq : Function.Surjective q)
    (hl : IsIrreducibleGKModule L.groupAction L.lieAction)
    (f : D.Space →ₗ[ℂ] H.Space) (hf : D.Intertwines H f)
    (hr : LinearMap.range (lift ℂ H.lieAction z.val) ≤ LinearMap.range f)
    (hk : LinearMap.ker q ≤ LinearMap.ker f) : RealSegmentCentralProjection χ L H := by
  let i := q.liftOfSurjective sq ⟨f,hk⟩
  have hiq (x) : i (q x) = f x := LinearMap.equivOfSurjective_apply sq hk
  have hi : L.Intertwines H i := by
    constructor
    · intro k y
      obtain ⟨x,rfl⟩ := sq y
      exact (congrArg i (hq.1 k x).symm).trans
        ((hiq _).trans ((hf.1 k x).trans (congrArg _ (hiq x).symm)))
    · intro X y
      obtain ⟨x,rfl⟩ := sq y
      exact (congrArg i (hq.2 X x).symm).trans
        ((hiq _).trans ((hf.2 X x).trans (congrArg _ (hiq x).symm)))
  have hr' : LinearMap.range (lift ℂ H.lieAction z.val) ≤ LinearMap.range i := by
    intro x hx
    obtain ⟨y,rfl⟩ := hr hx
    exact ⟨q y,hiq y⟩
  apply RealSegmentCentralProjection.of_embedding
    (HasSpecifiedInfinitesimalCharacter.of_surjective (glReal n) q (fun X v => hq.2 X v) sq hd)
    z hz i hi _ hr'
  apply LinearMap.ker_eq_bot.mp
  refine (hl.2 (LinearMap.ker i) ?_ ?_).resolve_right ?_
  · intro k y hy
    rw [LinearMap.mem_ker,hi.1,LinearMap.mem_ker.mp hy,map_zero]
  · intro X y hy
    change i (L.lieAction X y) = 0
    rw [hi.2,LinearMap.mem_ker.mp hy,map_zero]
  · intro he
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy⟩ := hr' (LinearMap.mem_range_self (lift ℂ H.lieAction z.val) x)
    exact hx (hy.symm.trans (LinearMap.mem_ker.mp (show y ∈ LinearMap.ker i by rw [he]; trivial)))

/-- Projecting the two partial inductions on the quotient and submodule sides
of a fusion determines the projection of the fused module, provided the
character survives there. -/
def RealSegmentFusionProjection : Prop :=
  ∀ (n : ℕ) (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (B : BlockShape n) (δ : Blocks ℝ B) (s : Fin B.length → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    Antitone (fun i => (s i).re) →
    let D := realInducedPairModule δ s
    let R := realInducedPairModule (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s)
    HasSpecifiedInfinitesimalCharacter (glReal n) D.lieAction χ →
    ∀ (U V H Y Z L : ModuleRep.{0,0,0} (glReal n).harishChandraPair)
      (p : U.Space →ₗ[ℂ] H.Space) (e : H.Space →ₗ[ℂ] V.Space)
      (u : D.Space →ₗ[ℂ] Y.Space) (v : Z.Space →ₗ[ℂ] R.Space) (q : D.Space →ₗ[ℂ] L.Space),
      U.Intertwines H p → Function.Surjective p → H.Intertwines V e → Function.Injective e →
      D.Intertwines Y u → Function.Surjective u → Z.Intertwines R v → Function.Injective v →
      D.Intertwines L q → Function.Surjective q → IsIrreducibleGKModule L.groupAction L.lieAction →
      RealSegmentCentralProjection χ Y U → RealSegmentCentralProjection χ Z V →
      (∀ z : (glReal n).envelopingCenter, χ z = 1 → ∃ x, lift ℂ H.lieAction z.val x ≠ 0) →
      RealSegmentCentralProjection χ L H

theorem realSegmentFusionProjection : RealSegmentFusionProjection := by
  intro n χ B δ s hδ hs D R hd U V H Y Z L p e u v q hp sp he ie hu su hv iv hq sq hl hy hz hn
  obtain ⟨z,a,b,hzχ,ha,_,_,hab,_⟩ := hy
  obtain ⟨t,c,g,htχ,_,hg,_,hcg,_⟩ := hz
  let f := p.comp (a.comp u)
  have hf : D.Intertwines H f := hp.comp (ha.comp hu)
  apply projection_of_factor hd z hzχ (hn z hzχ) q hq sq hl f hf
  · rintro _ ⟨h,rfl⟩
    obtain ⟨x,rfl⟩ := sp h
    obtain ⟨w,hw⟩ := su (b x)
    refine ⟨w,?_⟩
    change p (a (u w)) = _
    rw [hw,show a (b x) = lift ℂ U.lieAction z.val x from LinearMap.congr_fun hab x]
    exact lift_apply_map_of_intertwines U.lieAction H.lieAction p (fun X y => hp.2 X y) z.val x
  · let T := v.comp (g.comp (e.comp f))
    have hT : D.Intertwines R T := hv.comp (hg.comp (he.comp hf))
    let A : InducedMap δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s) :=
      ⟨T,(realInducedPairModule_intertwines _ _ _ _ _).mp hT⟩
    have hk : IsGKSubmodule (inducedRep δ s) (inducedLie δ s) (LinearMap.ker q) := by
      apply submodule_of_realPair
      · intro k x hx
        rw [LinearMap.mem_ker,hq.1,LinearMap.mem_ker.mp hx,map_zero]
      · intro X x hx
        change q (D.lieAction X x) = 0
        rw [hq.2,LinearMap.mem_ker.mp hx,map_zero]
    have hne : LinearMap.ker q ≠ ⊤ := by
      let _ := hl.1
      exact fun h => LinearMap.ne_zero_of_surjective sq (LinearMap.ker_eq_top.mp h)
    intro x hx
    have h0 := LinearMap.mem_ker.mp (reverseInducedKernel.1 n B δ hδ s hs A _ hk hne hx)
    have hg0 : g (e (f x)) = 0 := iv (h0.trans (map_zero v).symm)
    have hh := lift_apply_map_of_intertwines D.lieAction V.lieAction (e.comp f)
      (fun X y => (he.comp hf).2 X y) t.val x
    rw [hd t,htχ,map_one,Module.End.one_apply,← hcg] at hh
    change e (f x) = c (g (e (f x))) at hh
    rw [hg0,map_zero] at hh
    exact LinearMap.mem_ker.mpr (ie (hh.trans (map_zero e).symm))

#check RealSegmentFusionProjection
end Langlands.NormalizedIntertwining.Archimedean
