import Langlands.Stabilization.Local.EpsilonGerm

/-! # Interpolation and the ordinary germ of the defect -/

noncomputable section
open Classical Filter

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z r

theorem exceptional (laws : OrdinaryShalikaLaws.{u,v,z}) : ExceptionalStatement.{u,v,z} := by
  intro B Z _ q
  refine ⟨by simp [tests00], ?_⟩
  intro X f
  simp only [tests00, Submodule.mem_iInf]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rw [← (laws B Z q {z} (Set.finite_singleton z)).1, ← Submodule.mem_dualCoannihilator]
  exact (congrArg (fun U : Submodule ℂ B.Q => f ∈ U)
    (Subspace.dualAnnihilator_dualCoannihilator_eq (W := vanishing B (regularNear B q {z})))).symm.to_iff

theorem interpolation : InterpolationStatement.{u,v} := by
  intro A B F _ D
  let K := vanishing A F
  obtain ⟨s,hs⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  let d := D.comp K.mkQ.dualMap
  let e := Module.evalEquiv ℂ (LocalTests A F)
  let φ := e.symm.toLinearMap.comp d.flip
  refine ⟨s.comp φ, ?_⟩
  intro f τ hτ
  have hk : K ≤ LinearMap.ker τ := fun x hx => (Submodule.mem_dualAnnihilator τ).mp hτ x hx
  let t := K.liftQ τ hk
  have ht : K.mkQ.dualMap t = τ := rfl
  have hφ : e (φ f) = d.flip f := e.apply_symm_apply _
  change τ (s (φ f)) = D τ f
  rw [← ht]
  change t ((K.mkQ.comp s) (φ f)) = d t f
  rw [hs, LinearMap.id_apply]
  exact LinearMap.congr_fun hφ t

variable {A B : Tests.{u,v}} {Y : Type w} [TopologicalSpace Y] {p : A.Index → Y}
  {y : Y} {E : Set Y} {Z : Type z} [TopologicalSpace Z] {q : B.Index → Z} {X : Set Z}
  {I IE : Dist A →ₗ[ℂ] Dist B}

theorem GermData.cancel (D : GermData.{u,v,w,z,r} A B p y E q X I IE)
    (laws : OrdinaryShalikaLaws.{u,v,z}) (f : B.Q) (hf : f ∈ tests00 B q X) :
    ∀ᶠ γ in equisingularNear A p {y} E,
      (IE - I) γ f = (IE - I) (shalikaProjection A p {y} γ) f := by
  have top : ∀ᶠ γ in equisingularNear A p {y} E, D.gE γ f = D.g γ f := by
    by_cases hx : D.ambient ∈ X
    · have hz := ((exceptional laws B q).2 X f).mp hf _ hx
      exact Eventually.of_forall fun γ => (hz _ (D.endoscopic.1 ⟨γ,rfl⟩)).trans
        (hz _ (D.ordinary.1 ⟨γ,rfl⟩)).symm
    · exact (D.comparison hx).mono fun _ he => LinearMap.congr_fun he f
  filter_upwards [D.ordinary.2 f, D.endoscopic.2 f, top, eventually_all.mpr D.lowerGerms]
    with γ hI hE he hl
  have mid : properLeviTerms A B D.T D.JE D.hE γ = properLeviTerms A B D.T D.J D.h γ := by
    simp only [properLeviTerms, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hl l, D.lowerIntegrals l _ ⟨γ,rfl⟩]
  simp only [LinearMap.sub_apply, hI, hE, LinearMap.add_apply, LinearMap.comp_apply, mid, he,
    add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]

theorem localDefect (ordinary : OrdinaryShalikaLaws.{u,v,w}) (laws : OrdinaryShalikaLaws.{u,v,z}) :
    LocalDefectStatement.{u,v,w,z,r} := by
  intro A B Y _ p y E Z _ q X I IE _ D
  dsimp only
  obtain ⟨φ,hφ⟩ := interpolation A B (regularNear A p {y}) (IE - I)
  have sh := ordinary A Y p {y} (Set.finite_singleton y)
  have g := sh.2.2.1
  refine ⟨φ, fun f hf => ?_⟩
  have cancel := D.cancel laws f hf
  constructor
  · have hg : ∀ᶠ γ in equisingularNear A p {y} E, shalikaProjection A p {y} γ (φ f) = γ (φ f) :=
      (g.2 _).filter_mono inf_le_left
    filter_upwards [cancel, hg] with γ hc he
    exact ⟨hc, hc.trans ((hφ f _ (g.1 ⟨γ,rfl⟩)).symm.trans he)⟩
  intro V hv hE R hr he τ hτ
  have close := (eventually_inf_principal.mp cancel).and hr
  have lift := (sh.2.2.2.2 _ g).2 V hv
  obtain ⟨γ,hγ,hs,ht⟩ := lift _ close Set.univ univ_mem τ hτ
  rw [Set.univ_inter] at hγ
  rw [← ht, ← hs.1 (hE hγ), hs.2, he γ hγ]

theorem epsilonGerm : EpsilonGermStatement.{u,v,w,z,r} :=
  ⟨interpolation, exceptional, localDefect⟩

end Langlands.Stabilization.Local.Epsilon
