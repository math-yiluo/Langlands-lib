import Langlands.Endoscopy.Weighted.RelativeFiber
import Langlands.Endoscopy.Weighted.FaceSectionsProof
import Langlands.Endoscopy.Weighted.RaoCoverProof
import Langlands.Endoscopy.Weighted.RelativeParabolicProof
import Langlands.Endoscopy.Weighted.RelativeWeightProof
import Langlands.BruhatTits.RationalPoints.DynamicSmoothAnnihilation

/-! # Proof of descent on the inner quotient with independent compact subgroups -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight
attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe t e v y w z r u₁ v₁

/-- The submodule of functions agreeing along `l` with a member of `U`. -/
private def nearSpace {X Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (l : Filter X) (U : Submodule ℂ (X → Y)) : Submodule ℂ (X → Y) where
  carrier := {f | ∃ v ∈ U, ∀ᶠ x in l, f x = v x}
  zero_mem' := ⟨0, U.zero_mem, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨v, hv, ev⟩ ⟨u, hu, eu⟩
    refine ⟨v + u, U.add_mem hv hu, ?_⟩
    filter_upwards [ev, eu] with x h k
    rw [Pi.add_apply, Pi.add_apply, h, k]
  smul_mem' := by
    rintro c f ⟨v, hv, ev⟩
    refine ⟨c • v, U.smul_mem c hv, ?_⟩
    filter_upwards [ev] with x h
    rw [Pi.smul_apply, Pi.smul_apply, h]

set_option maxHeartbeats 2800000 in
/-- The fiber expansion from the Rao cover, the parabolic contribution and the
relative weight, using the face sections from `faceSections`. -/
theorem relativeFiber_of_inputs (cover : RaoCoverStatement.{t,e,w,z,u₁,v₁})
    (para : RelativeParabolicStatement.{t,max w u₁,e,t,v,t,y,w,z,t,t,r})
    (rel : RelativeWeightStatement.{e}) :
    RelativeFiberStatement.{t,e,v,y,w,z,r,u₁,v₁} := by
  have sections : FaceSectionsStatement.{e} := faceSections
  intro F _ _ _ _ _ I _ S G _ _ _ X _ _ B U D _ _ _ _ _ _ _ _ Y _ _ BD Z H A j E _ _ _ R' R b a C P q
    incl σ hj hB hcl hconj ht hk hA unit hd hR' hb hR ha hba align hpos D₀ Ω _ β α c proj t
    hweight hfaces g
  have hc : Continuous j := by
    have eq : (fun x => (q x).val) = j := funext hj
    rw [← eq]
    exact continuous_subtype_val.comp q.continuous
  have hlc : IsLocallyConstant P.ω := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hr : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ U.K :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (U.isOpen.eventually_mem (show x⁻¹ * x ∈ U.K by simp))
    filter_upwards [hr] with y hy
    have he := hk _ hy
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he.symm
  obtain ⟨f, _, he⟩ := rel.2.1 E R' R b a hR' hb hR ha hba align
  let T := parabolicTerms.{t,max w u₁,e,t,y,w,z} S A σ P.δ
  let L := nearSpace (𝓝[positions F S] 1) (Submodule.span ℂ T)
  let d := fun Q J => (dDescent b (centralSpace (leviRoots R' Q)) a J : ℂ)
  let w := fun Q J => relativeIntegrand P C g A Q (D₀.selected Q J) (f Q) α t
  have mem : (P.ω g : ℂ) • (∑ Q ∈ faces R' b, ∑ J ∈ D₀.support Q, d Q J • w Q J) ∈ L := by
    refine L.smul_mem _ (L.sum_mem fun Q hQ => L.sum_mem fun J₀ hJ₀ => L.smul_mem _ ?_)
    have hV := ((sections E R' R b a hR' hb hR ha hba).2 D₀ Q hQ J₀ hJ₀).1
    obtain ⟨N, _, _, _, _, _, _, _, _, Y₀, _, _, B₀, A₀, J, H₀, le, W₀, hface, hσ, hu, hw,
      ⟨M₁, _, _, _, _, _, _, _, _, Y₁, _, _, B₁, A₁, δ, U₁, ν, _, hν, ⟨hcompν⟩, hp, geo⟩, hnear⟩ :=
      hfaces Q hQ J₀ hJ₀
    have hwt : IsLocallyConstant W₀.ω := by
      rw [hw]
      exact (hlc.comp_continuous hc).comp_continuous J.P.i.continuous
    have unit' : ∀ x, ‖(W₀.ω x : ℂ)‖ = 1 := by
      rw [hw]
      exact fun x => unit _
    have hker : U₁.D.P.U ≤ W₀.ω.ker := by
      obtain ⟨R₁, _, j₁, _, _, cl, radical, _⟩ := geo
      rw [radical, Subgroup.map_le_iff_le_comap]
      exact Langlands.BruhatTits.RationalPoints.unipotentPoints_le_openKernel R₁.χ (W₀.ω.comp j₁)
        ((hwt.comp_continuous cl.continuous).isOpen_fiber 1)
    have hcov (φ : SchwartzBruhat Y₀) :
        MovingOrbit.Cover.{t,max w u₁,e,_,_} {W₀.restrict le with f := φ} S J.l.ν := by
      rw [← hν]
      exact cover U₁ {W₀ with f := φ} hcompν hd hp hker hwt unit' φ.2.1 φ.2.2 geo
    obtain ⟨u, hu, eu⟩ := para S C P incl hB hc hcl hconj ht hk hA hR' hR ha Q hQ _ hV Ω α t J
      (W₀.restrict le) hface hu hw hcov hnear g (f Q)
    rw [← hσ] at hu
    exact ⟨u, Submodule.subset_span hu, eu⟩
  obtain ⟨u, hu, eu⟩ := mem
  refine ⟨u, hu, ?_⟩
  filter_upwards [eu, hweight] with h hh hw
  rw [← hh]
  funext x
  change P.f (B.conj ((q x.out).val * g) (P.p h)) * (P.ω ((q x.out).val * g) : ℂ) *
    P.v h ((q x.out).val * g) = _
  rw [hj]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w, relativeIntegrand]
  by_cases hn : P.f (B.conj (j x.out * g) (P.p h)) = 0
  · simp [hn]
  rw [hw _ hn, he D₀ _ (C.H x.out) (hpos _) (C.positive _) Ω β α c proj (t h), map_mul,
    Units.val_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun J _ => ?_
  unfold d
  ring

/-- Generic expansion of each inner fiber in the span of the parabolic terms. -/
theorem relativeFiber : RelativeFiberStatement.{t,e,v,y,w,z,r,u₁,v₁} :=
  relativeFiber_of_inputs raoCover relativeParabolic relativeWeightDescent

end Langlands.Endoscopy.Weighted.Unramified
