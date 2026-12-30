import Langlands.Stabilization.Geometric.LocalStableRows
import Langlands.Stabilization.Ordinary.Local.StableCentralizerSlice

/-! # Stable regular rows through a centralizer slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private StableLocalization.cut_row from
  Langlands.Stabilization.Local.Weighted.StableLocalizationProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M Y R : SourceSpace F}
  {D : GermCentre M} {A : GermCentre R} {m : StableSource M} {r : StableSource R}
  {P : StableCentralizerSlice D A m r} {c : M.tests.Q →ₗ[ℂ] R.tests.Q}

/-- On the central fibre the transpose of stable descent preserves stability. -/
theorem stable_slice_dual (hc : P.Realizes c) {δ : Dist R.tests}
    (hd : δ ∈ stableSourceOver R r (A.param.fibre A.c)) :
    c.dualMap δ ∈ stableDual M.tests (sourceRows M m) := by
  classical
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  have h : ∀ᶠ i in regularNear R.tests A.index {A.c},
      stableRow R.tests (sourceRows R r) i (c f) = 0 := by
    filter_upwards [P.domain] with i hi
    have he := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf (P.S.ambient ⟨i,hi⟩))
    exact (hc f ⟨i,hi⟩).trans (by rw [he, mul_zero])
  rw [regularNear_singleton] at h
  obtain ⟨W, hw, ho, ha⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
  obtain ⟨V, hv, hcv, hvw⟩ := exists_isClopen_mem_of_isOpen ho ha
  let T := sourceTests R.d A.param.P
  have hz : T.project hv (c f) ∈ stableKernel R.tests (sourceRows R r) := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    refine (StableLocalization.cut_row r A.param hv i (c f)).trans ?_
    split
    · next hi => exact hw (hvw hi) i rfl
    · rfl
  have hA : δ ∈ A.distributions := hd.1
  rw [A.distributions_eq, geometricAt, Submodule.mem_dualAnnihilator] at hA
  have hn : c f - T.project hv (c f) ∈ vanishing R.tests (regularNear R.tests A.index {A.c}) := by
    change ∀ᶠ i in regularNear R.tests A.index {A.c}, R.tests.eval i (c f - T.project hv (c f)) = 0
    rw [regularNear_singleton]
    apply eventually_comap.mpr
    filter_upwards [hv.isOpen.mem_nhds hcv] with y hy i hi
    have hi' : T.index i ∈ V := show A.index i ∈ V by rw [hi]; exact hy
    rw [map_sub, T.eval_project hv, ite_eq_left hi', sub_self]
  have he := hA _ hn
  rw [map_sub, (Submodule.mem_dualAnnihilator δ).mp hd.2 _ hz, sub_zero] at he
  exact he

/-- A neighbourhood on which the centralizer parameter over the given
class is isolated and common regularity is reflected by the slice. -/
structure RegularStablePatch (P : StableCentralizerSlice D A m r)
    (L : SourceLevi X M) (N : SourceLevi Y R) where
  K : Set A.param.T
  compact : IsCompact K
  nhds : K ∈ 𝓝 A.c
  cont : ContinuousOn P.S.parameter K
  isolated : ∀ x ∈ K, P.S.parameter x = D.c → x = A.c
  covers : P.Covers
  regular : ∀ p : P.S.locus, A.index p.val ∈ K → P.S.ambient p ∈ L.L.regular → p.val ∈ N.L.regular

namespace RegularStablePatch

variable {L : SourceLevi X M} {N : SourceLevi Y R} (W : RegularStablePatch P L N)

/-- Shrink a compact neighbourhood with finite central fibre to isolate
the distinguished point and impose regularity reflection. -/
theorem of_finite (cov : P.Covers) {K : Set A.param.T} (hk : IsCompact K) (hn : K ∈ 𝓝 A.c)
    (fin : (K ∩ P.S.parameter ⁻¹' {D.c}).Finite)
    (reg : ∀ᶠ x in 𝓝 A.c, ∀ p : P.S.locus, A.index p.val = x →
      P.S.ambient p ∈ L.L.regular → p.val ∈ N.L.regular) :
    Nonempty (RegularStablePatch P L N) := by
  let B := (K ∩ P.S.parameter ⁻¹' {D.c}) \ {A.c}
  have hb : Bᶜ ∈ 𝓝 A.c :=
    (fin.sdiff (t := {A.c})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨U, hu, ho, ha⟩ := mem_nhds_iff.mp (inter_mem hb (reg.and P.S.localRows))
  obtain ⟨V, hv, hav, hvu⟩ := exists_isClopen_mem_of_isOpen ho ha
  refine ⟨⟨K ∩ V, hk.inter_right hv.isClosed, inter_mem hn (hv.isOpen.mem_nhds hav),
    fun x hx => (hu (hvu hx.2)).2.2.1.continuousWithinAt, ?_, cov, ?_⟩⟩
  · intro x hx he
    by_contra h
    exact (hu (hvu hx.2)).1 ⟨⟨hx.1, he⟩, h⟩
  · exact fun p hp => (hu (hvu hp.2)).2.1 p rfl

/-- A nonzero stable row determines its semisimple parameter up to
arbitrary nonzero multiples. -/
private theorem index_eq {i j : M.tests.Index} {u : ℂˣ}
    (hi : (sourceStableRow m i).val ≠ 0)
    (h : (sourceStableRow m i).val = (u : ℂ) • (sourceStableRow m j).val) :
    D.index i = D.index j := by
  classical
  by_contra hn
  obtain ⟨V, hv, hvi, hvj⟩ := exists_isClopen_mem_of_isOpen
    (isClosed_singleton (x := D.index j)).isOpen_compl hn
  have hj : D.index j ∉ V := fun h' => hvj h' rfl
  apply hi
  refine LinearMap.ext fun f => ?_
  have he := LinearMap.congr_fun h ((sourceTests M.d D.param.P).project hv f)
  change stableRow M.tests (sourceRows M m) i _ = (u : ℂ) * stableRow M.tests (sourceRows M m) j _ at he
  erw [StableLocalization.cut_row m D.param hv i, StableLocalization.cut_row m D.param hv j,
    ite_eq_left hvi, ite_eq_right hj, mul_zero] at he
  exact he

private theorem shrinks {V : Set A.param.T} (hv : V ∈ 𝓝 A.c) :
    ∀ᶠ i in sourceRegularNear L D, ∀ x ∈ W.K, P.S.parameter x = D.index i → x ∈ V := by
  obtain ⟨U, hu, ho, ha⟩ := mem_nhds_iff.mp hv
  have hk := ((W.compact.diff ho).image_of_continuousOn (W.cont.mono sdiff_subset)).isClosed
  have hn : D.c ∉ P.S.parameter '' (W.K \ U) := by
    rintro ⟨x, ⟨hx,hm⟩, he⟩
    exact hm ((W.isolated x hx he).symm ▸ ha)
  refine Eventually.filter_mono inf_le_left ?_
  rw [regularNear_singleton]
  apply eventually_comap.mpr
  filter_upwards [hk.isOpen_compl.mem_nhds hn] with y hy i hi x hx he
  apply hu
  by_contra h
  exact hy ⟨x,⟨hx,h⟩,he.trans hi⟩

private def Lift (c : M.tests.Q →ₗ[ℂ] R.tests.Q) (i : M.tests.Index) (x : Dist R.tests) : Prop :=
  c.dualMap x = (sourceStableRow m i).val ∧
    (x = 0 ∨ ∃ (p : P.S.locus) (a : ℂ), A.index p.val ∈ W.K ∧ p.val ∈ N.L.regular ∧
      P.S.parameter (A.index p.val) = D.index i ∧ x = a • (sourceStableRow r p.val).val)

private theorem eventually_lift [CharZero F] (hc : P.Realizes c) :
    ∀ᶠ i in sourceRegularNear L D, ∃ x, W.Lift c i x := by
  classical
  apply eventually_inf_principal.mpr
  filter_upwards [W.covers W.K W.nhds] with i hi hreg
  by_cases hz : (sourceStableRow m i).val = 0
  · exact ⟨0, (map_zero _).trans hz.symm, Or.inl rfl⟩
  obtain ⟨p, hp, u, hu⟩ := hi
  have he : D.index i = D.index (P.S.ambient p) := index_eq hz (u := u) hu
  have hcj := (D.param.classes i.val (P.S.ambient p).val
    (M.D.model i).semisimple (M.D.model (P.S.ambient p)).semisimple).mp he
  have hr := ((L.L.corresponds_regular ⟨i,hreg⟩).image (P.S.ambient p).val
    ⟨(P.S.ambient p).property, hcj⟩).1
  let a := (u : ℂ) / (P.weight p : ℂ)
  refine ⟨a • (sourceStableRow r p.val).val, ?_,
    Or.inr ⟨p,a,hp,W.regular p hp hr,(P.S.compatible p).symm.trans he.symm,rfl⟩⟩
  refine LinearMap.ext fun f => ?_
  change a * stableRow R.tests (sourceRows R r) p.val (c f) =
    stableRow M.tests (sourceRows M m) i f
  rw [hc f p, hu, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (P.weight p).ne_zero]

private theorem lift_mem (arg : M.tests.Index → Dist R.tests)
    (ha : ∀ᶠ i in sourceRegularNear L D, W.Lift c i (arg i))
    {H : Submodule ℂ (Dist R.tests)}
    (h : ∀ᶠ j in sourceRegularNear N A, (sourceStableRow r j).val ∈ H) :
    ∀ᶠ i in sourceRegularNear L D, arg i ∈ H := by
  erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at h
  filter_upwards [ha, W.shrinks (eventually_comap.mp h)] with i hi hs
  rcases hi.2 with hz | ⟨p,a,hp,hr,he,hx⟩
  · rw [hz]
    exact H.zero_mem
  rw [hx]
  exact H.smul_mem _ (hs _ hp he p.val rfl hr)

include W in
/-- A single choice of stable lifts which works for every neighbourhood
of the lower centre, with the stable Haar weights removed. -/
theorem exists_lift [CharZero F] (hc : P.Realizes c)
    (ht : Tendsto R.tests.eval (sourceRegularNear N A) (A.near (equisingularSupport N))) :
    ∃ arg : M.tests.Index → Dist R.tests,
      Tendsto arg (sourceRegularNear L D) (A.near (stableEquisingularSupport N r)) ∧
      ∀ᶠ i in sourceRegularNear L D, c.dualMap (arg i) = (sourceStableRow m i).val := by
  classical
  let arg (i : M.tests.Index) : Dist R.tests :=
    if h : ∃ x, W.Lift c i x then h.choose else 0
  have ha : ∀ᶠ i in sourceRegularNear L D, W.Lift c i (arg i) :=
    (W.eventually_lift hc).mono fun i hi => by simpa only [arg, dite_eq_left hi] using hi.choose_spec
  refine ⟨arg, ?_, ha.mono fun _ h => h.1⟩
  have hs := tendsto_sourceStableRow r ht
  apply tendsto_inf.mpr
  constructor
  · intro S hS
    obtain ⟨V, hv, hvS⟩ := (mem_nearClasses R.tests A.index {A.c} S).mp hS
    have he : ∀ᶠ i in sourceRegularNear N A,
        (sourceStableRow r i).val ∈ supportedOn R.tests A.index V :=
      (hs.mono_right inf_le_left) ((mem_nearClasses R.tests A.index {A.c} _).mpr ⟨V,hv,Subset.rfl⟩)
    exact (W.lift_mem arg ha he).mono fun _ hi => hvS hi
  · exact tendsto_principal.mpr (W.lift_mem arg ha (hs.eventually (A.eventually_mem _)))

end RegularStablePatch
end Langlands.Stabilization.Geometric
