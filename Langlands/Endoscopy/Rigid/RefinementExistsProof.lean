import Langlands.Endoscopy.Rigid.RefinedCocycleProof
import Langlands.Endoscopy.Rigid.CenterImageSurjectiveProof
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof

/-! # Every endoscopic datum with trivial cocycle comes from a refined one (Kaletha 2016, §5.3) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor

universe u v

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

/-- The canonical projection `X_*(T̄_K) → π₁(H)` for the torus `T̄` of pinning data: the quotient
map of the presentation `pinnedChoice d hH`, followed by the canonical comparison with the chosen
presentation. -/
def pinnedProjection (d : GaloisPinningData F K H) (hH : IsConnectedReductive H) :
    cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH :=
  ((pinnedChoice d hH).comparison K (chosenChoice F H hH)).comp ((pinnedChoice d hH).projection K)

/-- `pinnedProjection d hH` is a pinned projection. -/
theorem isPinnedProjection_pinnedProjection (d : GaloisPinningData F K H)
    (hH : IsConnectedReductive H) : IsPinnedProjection d hH (pinnedProjection d hH) := by
  obtain ⟨g, e, he, hν⟩ := ((algebraicFundamentalGroupComparison F K H hH).1 (pinnedChoice d hH)
    (chosenChoice F H hH)).2.1
  exact ⟨g, e, he, hν⟩

/-- `pinnedProjection d hH` is surjective. -/
theorem pinnedProjection_surjective (d : GaloisPinningData F K H) (hH : IsConnectedReductive H) :
    Function.Surjective (pinnedProjection d hH) :=
  ((algebraicFundamentalGroupComparison F K H hH).1 (pinnedChoice d hH)
    (chosenChoice F H hH)).2.2.1.2.comp (Submodule.mkQ_surjective _)

/-- The kernel of `pinnedProjection d hH` is the integral span of the coroots of the root datum
of the pinning data. -/
theorem ker_pinnedProjection (d : GaloisPinningData F K H) (hH : IsConnectedReductive H) :
    LinearMap.ker (pinnedProjection d hH) = d.rootDatum.corootSpan ℤ := by
  have hc := ((algebraicFundamentalGroupComparison F K H hH).1 (pinnedChoice d hH)
    (chosenChoice F H hH)).2.2.1
  rw [pinnedProjection,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot_of_injective hc.injective),
    Submodule.ker_mkQ]
  exact (pinnedChoice d hH).corootImage_eq_corootSpan hH (P := d.rootDatum) d.isRootDatum

end Pinned

/-- **Kaletha 2016, §5.3, p. 598.** Every endoscopic datum with trivial cocycle, i.e. with
`s ∈ Z(Ĥ)^Γ`, comes from a refined endoscopic datum. -/
theorem refinementExists : RefinementExistsStatement.{u, v} := by
  intro F K _ _ _ _ WF _ _ L D q XG _ _ dG jG xG XH _ _ hXH dH jH xH ℓ ζ _hred hdense hcentral
    hG hH hT hZ hcoc
  -- `s` lies in `Ĝ` and commutes with `jG(T̂_G) = jH(T̂_G ∘ ℓ) ⊆ Ĥ`, so `s = jG(t₀)`.
  have hsG : (D.s, (1 : WF)) ∈ L.group := by
    have h := D.s_mem
    change D.s * 1⁻¹ ∈ L.dual at h
    rw [inv_one, mul_one] at h
    exact h
  obtain ⟨t₀, ht₀⟩ := hG.centralizer_le D.s hsG (fun t => by
    rw [← hT.torus t]
    exact D.commute_s_of_mem_dual (hH.torus_mem _))
  set t : PinnedDualTorus dH := t₀.comp ℓ.toMultiplicative with ht_def
  have ht : jH t = D.s := (hT.torus t₀).trans ht₀
  -- `t` is trivial on the coroots of `H`.
  have hcor : ∀ i, t (Multiplicative.ofAdd (dH.toSplitPinning.rootDatum.coroot i)) = 1 := by
    intro i
    by_cases h0 : dH.toSplitPinning.rootDatum.coroot i = 0
    · rw [h0, ofAdd_zero, map_one]
    · obtain ⟨u, hu1, hu⟩ := (hH.roots_eq _ h0).mpr ⟨i, rfl⟩
      exact apply_eq_one_of_isDualRootHom D jH ht hu hu1
  have hspan : ∀ ν ∈ dH.rootDatum.corootSpan ℤ, t (Multiplicative.ofAdd ν) = 1 := by
    intro ν hν
    induction hν using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hcor i
    | zero => rw [ofAdd_zero, map_one]
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
    | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]
  -- `t` descends along the pinned projection to a character `χ` of `π₁(H)`.
  let p := pinnedProjection dH hXH.reductive
  have hp : IsPinnedProjection dH hXH.reductive p := isPinnedProjection_pinnedProjection _ _
  let f : Multiplicative (cocharacterLattice dH.toSplitPinning.torus) →*
      Multiplicative (fundamentalGroup F XH.G K hXH.reductive) :=
    p.toAddMonoidHom.toMultiplicative
  have hfs : Function.Surjective f := pinnedProjection_surjective dH hXH.reductive
  have hker : f.ker ≤ t.ker := by
    intro x hx
    have hx' : p (Multiplicative.toAdd x) = 0 := congrArg Multiplicative.toAdd hx
    have hmem : Multiplicative.toAdd x ∈ dH.rootDatum.corootSpan ℤ := by
      rw [← ker_pinnedProjection dH hXH.reductive]
      exact hx'
    exact hspan _ hmem
  let χ : ReductiveCenterDual hXH :=
    MonoidHom.liftOfRightInverse f (Function.surjInv hfs) (Function.rightInverse_surjInv hfs)
      ⟨t, hker⟩
  have hχf : ∀ x, χ (f x) = t x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply f (Function.surjInv hfs)
      (Function.rightInverse_surjInv hfs) ⟨t, hker⟩ x
  have hpc : pinnedCenter p χ = t := MonoidHom.ext hχf
  -- As the cocycle is trivial, `t` is fixed by the image of the Weil group.
  have hw : ∀ w, dualAct q (cocharacterLattice.galoisRepresentation F K dH.torus) w t = t := by
    intro w
    obtain ⟨g, hg, hconj, -⟩ := IsDualGroupData.galois hH w
    have hc := congrArg Prod.fst (D.conj (g, w) hg)
    simp only [Prod.fst_mul, Prod.fst_inv] at hc
    rw [show D.cocycle (g, w).2 = 1 from hcoc w, one_mul] at hc
    have hgs : g * D.s * g⁻¹ = D.s := by
      calc g * D.s * g⁻¹ = g * (D.s * g * D.s⁻¹)⁻¹ * D.s := by group
        _ = D.s := by rw [hc]; group
    apply hH.injective
    exact (hconj t).symm.trans ((congrArg (fun x => g * x * g⁻¹) ht).trans (hgs.trans ht.symm))
  have hwν : ∀ (w : WF) (ν : cocharacterLattice dH.toSplitPinning.torus),
      t (Multiplicative.ofAdd
        (cocharacterLattice.galoisRepresentation F K dH.torus ((q w)⁻¹) ν)) =
        t (Multiplicative.ofAdd ν) := fun w ν =>
    DFunLike.congr_fun (hw w) (Multiplicative.ofAdd ν)
  -- The action on cocharacters is continuous and `q` has dense image, so `t` is `Γ`-fixed.
  obtain ⟨E, hE, hEfix⟩ := torusLatticeGaloisContinuity F K dH.torus dH.isSplitTorus
  have hσ : ∀ (σ : K ≃ₐ[F] K) (ν : cocharacterLattice dH.toSplitPinning.torus),
      t (Multiplicative.ofAdd (cocharacterLattice.galoisRepresentation F K dH.torus σ ν)) =
        t (Multiplicative.ofAdd ν) := by
    intro σ ν
    have := hE
    obtain ⟨w, g, hg, hgw⟩ := hdense.exists_mem_open (E.fixingSubgroup_isOpen.leftCoset σ)
      ⟨σ, 1, E.fixingSubgroup.one_mem, mul_one σ⟩
    have hgw' : q w = σ * g := hgw.symm
    have hg1 : cocharacterLattice.galoisRepresentation F K dH.torus g = 1 :=
      (hEfix g ((IntermediateField.mem_fixingSubgroup_iff E g).mp hg)).2
    have hρ : cocharacterLattice.galoisRepresentation F K dH.torus ((q w⁻¹)⁻¹) =
        cocharacterLattice.galoisRepresentation F K dH.torus σ := by
      rw [map_inv q w, inv_inv, hgw', map_mul, hg1, mul_one]
    exact (congrArg (fun y : cocharacterLattice dH.toSplitPinning.torus =>
      t (Multiplicative.ofAdd y)) (LinearMap.congr_fun hρ ν)).symm.trans (hwν w⁻¹ ν)
  have hχ : IsGaloisFixedCenter χ := by
    intro σ m
    obtain ⟨ν, rfl⟩ := pinnedProjection_surjective dH hXH.reductive m
    rw [← hp.galois σ ν]
    exact (hχf (Multiplicative.ofAdd _)).trans
      ((hσ σ ν).trans (hχf (Multiplicative.ofAdd ν)).symm)
  -- The central isogeny lifts `χ` to `ṡ ∈ Z(Ĥ̄)⁺`.
  obtain ⟨s, hs⟩ := centerImageSurjective F K XH hXH hcentral χ hχ
  exact ⟨s, hG, hH, hT, hZ, p, hp, by rw [hs, hpc, ht]⟩

end Langlands.Endoscopy.Rigid
