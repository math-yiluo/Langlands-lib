import Langlands.Stabilization.Ordinary.Local.GermCentreCut
import Langlands.Stabilization.Ordinary.Local.ProperLeviGermsProof

/-! # Geometric support and the transpose of the orbital cutoff -/

open CategoryTheory Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

private theorem projection_germ (A : Tests.{0,0}) {Y : Type} [TopologicalSpace Y]
    (p : A.Index → Y) (C : Set Y) :
    IsGerm A (regularNear A p C) (shalikaProjection A p C) := by
  let K := vanishing A (regularNear A p C)
  let a := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  let t := a.choose.comp K.mkQ
  constructor
  · rintro _ ⟨δ, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
    change δ (a.choose (Submodule.Quotient.mk f)) = 0
    rw [(Submodule.Quotient.mk_eq_zero K).mpr hf, map_zero, map_zero]
  · intro f
    have hk : t f - f ∈ K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change K.mkQ (t f - f) = 0
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun a.choose_spec (K.mkQ f)
    filter_upwards [show ∀ᶠ i in regularNear A p C, A.eval i (t f - f) = 0 from hk] with i hi
    rw [map_sub, sub_eq_zero] at hi
    exact hi

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

private theorem centre_space (D : GermCentre M) :
    D.distributions = geometricAt M.tests (regularNear M.tests D.index {D.c}) := by
  have e : D.distributions = (sourceTests M.d D.param.P).supported {D.c} := by
    apply sourceOver_eq M D.param.P D.param.jordan D.orbits
    intro x hx
    exact and_iff_right hx
  rw [e, ClopenTests.supported_eq_sum _ (Set.finite_singleton _)]
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, regularNear, nhdsSet_singleton]
  rfl

private theorem cut_support (D : GermCentre M) (U : OrbitCut (rationalTwist M.α))
    {O : Set (rationalPoints M.G)}
    (hO : overSemisimple M.α O = overSemisimple M.α (D.param.fibre D.c) ∩ U.carrier) :
    sourceOver M O = D.distributions.map (U.project M.d).dualMap := by
  classical
  have hi : overSemisimple M.α O ⊆ overSemisimple M.α (D.param.fibre D.c) :=
    hO ▸ Set.inter_subset_left
  have hf : ∀ δ ∈ sourceOver M O, (U.project M.d).dualMap δ = δ := by
    intro δ hδ
    apply LinearMap.ext
    intro q
    obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective q
    let f' : M.tests.Test := U.cut f
    have hz : δ (M.tests.classOf (f' - f)) = 0 := by
      apply hδ.2
      intro x hx
      change x ∈ overSemisimple M.α O at hx
      rw [hO] at hx
      change U.carrier.indicator f.val x - f.val x = 0
      rw [Set.indicator_of_mem hx.2, sub_self]
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact hz
  apply le_antisymm
  · intro δ hδ
    exact ⟨δ, ⟨hδ.1, fun f h => hδ.2 f fun x hx => h x (hi hx)⟩, hf δ hδ⟩
  rintro _ ⟨δ, hδ, rfl⟩
  have hgeo : (U.project M.d).dualMap δ ∈ D.distributions := by
    rw [centre_space] at hδ ⊢
    refine (Submodule.mem_dualAnnihilator _).mpr fun q hq => ?_
    apply (Submodule.mem_dualAnnihilator _).mp hδ (U.project M.d q)
    filter_upwards [show ∀ᶠ i in regularNear M.tests D.index {D.c}, M.tests.eval i q = 0 from hq] with i hi'
    erw [U.eval M.d]
    simp only [hi', ite_self]
  refine ⟨hgeo.1, ?_⟩
  intro f hf'
  apply hδ.2 (U.cut f)
  intro x hx
  change U.carrier.indicator f.val x = 0
  by_cases h : x ∈ U.carrier
  · rw [Set.indicator_of_mem h]
    apply hf'
    change x ∈ overSemisimple M.α O
    rw [hO]
    exact ⟨hx, h⟩
  exact Set.indicator_of_notMem h _

end

theorem germCentreCut : GermCentreCutStatement := by
  classical
  intro F _ _ _ _ _ M D U O hO L K P
  let V : Set M.tests.Index := {i : Regular M.α | i.val ∈ U.carrier}
  have hcut (q : M.tests.Q) : q ∈ vanishing M.tests K ↔
      U.project M.d q ∈ vanishing M.tests L := by
    change (∀ᶠ i in L ⊓ 𝓟 V, M.tests.eval i q = 0) ↔
      ∀ᶠ i in L, M.tests.eval i (U.project M.d q) = 0
    rw [eventually_inf_principal]
    constructor
    · intro h
      filter_upwards [h] with i hi
      erw [U.eval M.d]
      exact ite_eq_right_iff.mpr hi
    intro h
    filter_upwards [h] with i hi hV
    erw [U.eval M.d, ite_eq_left (show i.val ∈ U.carrier from hV)] at hi
    exact hi
  have hfix (δ : Dist M.tests) (hδ : δ ∈ geometricAt M.tests K) : P δ = δ := by
    apply LinearMap.ext
    intro f
    have hz : U.project M.d f - f ∈ vanishing M.tests K := by
      rw [hcut, map_sub, U.idempotent, sub_self]
      exact Submodule.zero_mem _
    have h := (Submodule.mem_dualAnnihilator _).mp hδ _ hz
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hl : geometricAt M.tests K ≤ geometricAt M.tests L := by
    apply Submodule.dualAnnihilator_anti
    intro q hq
    exact (show ∀ᶠ i in L, M.tests.eval i q = 0 from hq).filter_mono inf_le_left
  have hm := cut_support D U hO
  have he : sourceOver M O = geometricAt M.tests K := by
    rw [hm, centre_space]
    apply le_antisymm
    · rintro _ ⟨δ, hδ, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr fun f hf =>
        (Submodule.mem_dualAnnihilator _).mp hδ _ ((hcut f).mp hf)
    exact fun δ hδ => ⟨δ, hl hδ, hfix δ hδ⟩
  refine ⟨centre_space D, he, hm, ?_, projection_germ _ _ _, ?_⟩
  · intro R hR f hf
    apply (hcut f).mpr
    apply hR
    rw [eventually_inf_principal] at hf
    filter_upwards [hf] with i hi hr
    erw [U.eval M.d]
    exact ite_eq_right_iff.mpr fun h => hi h hr
  intro g hg
  constructor
  · constructor
    · rintro _ ⟨δ, rfl⟩
      rw [← he, hm, centre_space]
      exact ⟨g δ, hg.1 ⟨δ, rfl⟩, rfl⟩
    intro f
    apply eventually_inf_principal.mpr
    filter_upwards [hg.2 (U.project M.d f)] with i hi hU
    erw [U.eval M.d, ite_eq_left (show i.val ∈ U.carrier from hU)] at hi
    exact hi
  have : FiniteDimensional ℂ (geometricAt M.tests L) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing M.tests L)).mpr D.finite
  let d : M.tests.Index → geometricAt M.tests L :=
    fun i => ⟨g (M.tests.eval i), hg.1 ⟨_, rfl⟩⟩
  have ha : ∀ᶠ i in K, g (M.tests.eval i) ∈ geometricAt M.tests K := by
    apply Germs.uniformGermAnnihilation M.tests _ (vanishing M.tests K) _ K d
    intro f hf
    filter_upwards [(hg.2 f).filter_mono (show K ≤ L from inf_le_left),
      show ∀ᶠ i in K, M.tests.eval i f = 0 from hf] with i hi hz
    exact hi.trans hz
  filter_upwards [ha] with i hi
  exact ⟨hfix _ hi, he.symm ▸ hi⟩

end Langlands.Stabilization.Ordinary.Local
