import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationProjection

/-! # Subquotients of a translated segment pair -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra

variable {n : ℕ}
variable {W A H Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair}

private theorem factorThroughSimple (p : W.Space →ₗ[ℂ] A.Space) (q : W.Space →ₗ[ℂ] Y.Space)
    (hp : W.Intertwines A p) (hq : W.Intertwines Y q) (hs : Function.Surjective q)
    (hirr : IsIrreducibleGKModule A.groupAction A.lieAction) (hy : Nontrivial Y.Space)
    (hker : LinearMap.ker p ≤ LinearMap.ker q) :
    ∃ T : A.Space →ₗ[ℂ] Y.Space, A.Intertwines Y T ∧ Function.Bijective T := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.Space)
  obtain ⟨w, rfl⟩ := hs y
  have ht : LinearMap.range p = ⊤ := by
    refine (hirr.2 (LinearMap.range p) ?_ ?_).resolve_left ?_
    · rintro k _ ⟨v, rfl⟩
      exact ⟨W.groupAction k v, hp.1 k v⟩
    · rintro X _ ⟨v, rfl⟩
      exact ⟨W.lieAction X v, hp.2 X v⟩
    · intro he
      have hw : p w ∈ LinearMap.range p := ⟨w, rfl⟩
      rw [he, Submodule.mem_bot] at hw
      exact hy (hker hw)
  have hps := LinearMap.range_eq_top.mp ht
  obtain ⟨s, hsec⟩ := p.exists_rightInverse_of_surjective ht
  let T := q.comp s
  have hT (v : W.Space) : T (p v) = q v := by
    apply sub_eq_zero.mp
    change q (s (p v)) - q v = 0
    rw [← map_sub]
    apply hker
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hsec _
  have hi : A.Intertwines Y T := by
    constructor
    · intro k x
      obtain ⟨v, rfl⟩ := hps x
      exact (congrArg T (hp.1 k v).symm).trans
        ((hT _).trans ((hq.1 k v).trans (congrArg _ (hT v).symm)))
    · intro X x
      obtain ⟨v, rfl⟩ := hps x
      exact (congrArg T (hp.2 X v).symm).trans
        ((hT _).trans ((hq.2 X v).trans (congrArg _ (hT v).symm)))
  refine ⟨T, hi, LinearMap.ker_eq_bot.mp ?_, fun x => ?_⟩
  · refine (hirr.2 (LinearMap.ker T) ?_ ?_).resolve_right ?_
    · intro k v hv
      rw [LinearMap.mem_ker, hi.1, LinearMap.mem_ker.mp hv, map_zero]
    · intro X v hv
      change T (A.lieAction X v) = 0
      rw [hi.2, LinearMap.mem_ker.mp hv, map_zero]
    · intro he
      have hw : p w ∈ LinearMap.ker T := by rw [he]; exact Submodule.mem_top
      exact hy ((hT w).symm.trans hw)
  · obtain ⟨v, rfl⟩ := hs x
    exact ⟨p v, hT v⟩

variable (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)

/-- A nonzero subquotient with specified infinitesimal character. -/
def RealSegmentCharacterSubquotient (H Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair) : Prop :=
  Nontrivial Y.Space ∧ HasSpecifiedInfinitesimalCharacter (glReal n) Y.lieAction χ ∧
  ∃ (W : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (i : W.Space →ₗ[ℂ] H.Space) (q : W.Space →ₗ[ℂ] Y.Space),
    W.Intertwines H i ∧ Function.Injective i ∧ W.Intertwines Y q ∧ Function.Surjective q

/-- Every nonzero subquotient of the specified character comes from the
irreducible central summand by an isomorphism. -/
theorem realSegmentProjectedSubquotient (h : RealSegmentCentralProjection χ A H)
    (hirr : IsIrreducibleGKModule A.groupAction A.lieAction)
    (hs : RealSegmentCharacterSubquotient χ H Y) :
    ∃ T : A.Space →ₗ[ℂ] Y.Space, A.Intertwines Y T ∧ Function.Bijective T := by
  obtain ⟨z, a, b, hz, _, hb, _, hab, _⟩ := h
  obtain ⟨hy, hχ, W, i, q, hi, inj, hq, surj⟩ := hs
  refine factorThroughSimple (b.comp i) q (hb.comp hi) hq surj hirr hy ?_
  intro w hw
  change b (i w) = 0 at hw
  have hzero : lift ℂ W.lieAction z.val w = 0 := by
    apply inj
    rw [lift_apply_map_of_intertwines W.lieAction H.lieAction i (fun X v => hi.2 X v),
      ← hab, LinearMap.comp_apply, hw, map_zero, map_zero]
  have he := lift_apply_map_of_intertwines W.lieAction Y.lieAction q (fun X v => hq.2 X v) z.val w
  rw [hzero, map_zero, hχ z, hz, map_one, Module.End.one_apply] at he
  exact he.symm

/-- Two nonzero subquotients of the specified character are isomorphic
when the same projection is irreducible. -/
def RealSegmentProjectedSubquotientStatement (A H Y Z : ModuleRep.{0,0,0} (glReal n).harishChandraPair) : Prop :=
  RealSegmentCentralProjection χ A H → IsIrreducibleGKModule A.groupAction A.lieAction →
  RealSegmentCharacterSubquotient χ H Y → RealSegmentCharacterSubquotient χ H Z →
  ∃ T : Y.Space →ₗ[ℂ] Z.Space, Y.Intertwines Z T ∧ Function.Bijective T

theorem realSegmentProjectedSubquotientSwap (A H Y Z : ModuleRep.{0,0,0} (glReal n).harishChandraPair) :
    RealSegmentProjectedSubquotientStatement χ A H Y Z := by
  intro h hirr hy hz
  obtain ⟨f, hf, bf⟩ := realSegmentProjectedSubquotient χ h hirr hy
  obtain ⟨g, hg, bg⟩ := realSegmentProjectedSubquotient χ h hirr hz
  let l := LinearEquiv.ofBijective f bf
  have hsymm : Y.Intertwines A l.symm.toLinearMap := by
    constructor
    · intro k x
      apply l.injective
      rw [LinearEquiv.coe_coe, l.apply_symm_apply]
      exact ((hf.1 k _).trans (congrArg _ (l.apply_symm_apply x))).symm
    · intro X x
      apply l.injective
      rw [LinearEquiv.coe_coe, l.apply_symm_apply]
      exact ((hf.2 X _).trans (congrArg _ (l.apply_symm_apply x))).symm
  exact ⟨g.comp l.symm.toLinearMap, hg.comp hsymm, bg.comp l.symm.bijective⟩

#check RealSegmentProjectedSubquotientStatement

end Langlands.NormalizedIntertwining.Archimedean
