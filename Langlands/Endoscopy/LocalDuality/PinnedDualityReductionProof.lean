import Langlands.Endoscopy.LocalDuality.PinnedDuality

/-! # Transport of local duality to the fixed centre of the pinned dual -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped _root_.CategoryTheory.MonObj

private theorem pinnedDualityAt_of_comparison
    (F K : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (D : BasedDatum.{0,0,0})
    (s : (K ≃ₐ[F] K) →* basedAutomorphisms D.datum D.base)
    (L : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T))
    (htor : TorusDualityAt F K T) (hred : ReductiveDualityAt F K G hG)
    (hres : TorusRestrictionAt F K T hT G hG i) (hsec : PinnedSectionCriterion D s)
    (a : fixedDual (fundamentalGroupGalois F G K hG) ≃* pinnedFixedCentre D s)
    (ha : ∀ κ ν, (fixedCentreRestriction F K T hT G hG i κ).val (ofAdd (L ν)) =
      (a κ).val (ofAdd ν)) (hcont : Continuous a.symm)
    (q : Components (fundamentalGroupGalois F G K hG) ≃* PinnedComponents D s)
    (hq : ∀ κ, q (component (fundamentalGroupGalois F G K hG) κ) = pinnedComponent D s (a κ)) :
    PinnedDualityAt F K T hT G hG i D s L := by
  let ρ := fundamentalGroupGalois F G K hG
  let r := fixedCentreRestriction F K T hT G hG i
  obtain ⟨hr, hinj, ⟨p₀, ⟨hp₀, hdual⟩, _⟩⟩ := hres
  have inj : Function.Injective r := hinj hi
  have : Finite (Components ρ) := hred.2.1
  have hsurj : Function.Surjective (pinnedComponent D s) := QuotientGroup.mk'_surjective _
  -- Inverse comparison commutes with passage to components.
  have hq' (z : pinnedFixedCentre D s) :
      q.symm (pinnedComponent D s z) = component ρ (a.symm z) := by
    apply q.injective
    rw [q.apply_symm_apply, hq, a.apply_symm_apply]
  let j := r.comp a.symm.toMonoidHom
  have hj (z : pinnedFixedCentre D s) (ν : D.Y) :
      (j z).val (ofAdd (L ν)) = z.val (ofAdd ν) := by
    change (r (a.symm z)).val (ofAdd (L ν)) = _
    rw [ha, a.apply_symm_apply]
  let p := p₀.comp q.symm.toMonoidHom
  have hp (z : pinnedFixedCentre D s) :
      p (pinnedComponent D s z) = component (torusAction F K T) (j z) := by
    change p₀ (q.symm (pinnedComponent D s z)) = _
    rw [hq']
    exact hp₀ _
  refine ⟨htor, hred, hsec, Finite.of_surjective q q.surjective,
    j, ⟨hj, inj.comp a.symm.injective, hr.comp hcont, p, ⟨hp, ?_⟩, ?_⟩, ?_⟩
  · intro b hb
    let := b.commGroup
    obtain ⟨eG, heG⟩ := (hred.2.2.2 b hb).2.exists
    let e := q.symm.trans eG
    have he (z : pinnedFixedCentre D s) (x : SchemeH1 F K G) :
        e (pinnedComponent D s z) x = torsionRestriction ρ (a.symm z) (b x) := by
      change eG (q.symm (pinnedComponent D s z)) x = _
      rw [hq']
      exact heG _ _
    refine ⟨e, ⟨fun z => ⟨a.symm z, rfl, he z⟩, ?_⟩, ?_⟩
    · intro eT heT c x
      exact (hdual b hb).2 eT eG heT heG (q.symm c) x
    · intro e' he'
      apply MulEquiv.ext
      intro c
      obtain ⟨z, rfl⟩ := hsurj c
      obtain ⟨κ, hκ, hval⟩ := he'.1 z
      have hk : κ = a.symm z := inj hκ
      subst κ
      exact MonoidHom.ext fun x => (hval x).trans (he z x).symm
  · intro p' hp'
    apply MonoidHom.ext
    intro c
    obtain ⟨z, rfl⟩ := hsurj c
    exact (hp'.1 z).trans (hp z).symm
  · intro j' hj'
    apply MonoidHom.ext
    intro z
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨ν, hν⟩ := L.surjective y.toAdd
    change (j' z).val (ofAdd y.toAdd) = (j z).val (ofAdd y.toAdd)
    rw [← hν]
    exact (hj'.1 z ν).trans (hj z ν).symm

/-- The comparison in the given maximal torus coordinates transports restriction
and its normalized pairing on local cohomology to the pinned fixed centre. -/
theorem pinnedDualityReduction : PinnedDualityReductionStatement := by
  intro hfund hquot hcentre hres F K _ _ _ _ _ _ _ T hT G hG i hi
  let h := hG.isConnectedReductive
  have := h.isAffineHom
  have := h.smooth
  let d := maximalPinning F K T hT G h i hi
  obtain ⟨htor, hred, hr⟩ := hres F K T hT G hG i
  obtain ⟨hsec, ⟨a, ⟨ha, _, hcont, ⟨q, hq, _⟩⟩, _⟩⟩ := hcentre hfund hquot F K G h d hT hi
  refine pinnedDualityAt_of_comparison F K T hT G h i hi (pinningDatum d) (pinningStar d)
    (LinearEquiv.refl ℤ _) htor hred hr hsec a ?_ hcont q hq
  intro κ ν
  exact DFunLike.congr_fun (ha κ).symm (ofAdd ν)

end Langlands.Endoscopy.LocalDuality
