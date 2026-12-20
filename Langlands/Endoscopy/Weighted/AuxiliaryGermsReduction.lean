import Langlands.Endoscopy.Weighted.AuxiliaryGerms
import Langlands.Endoscopy.Weighted.OrbitalGermProof
import Langlands.Endoscopy.Weighted.OrbitalSupportProof

/-! # Transport of the diagonal germ along a lift and the auxiliary expansions -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t e l s k

section Transport

variable {A B : Tests.{u,v}} {C Y : Type s} [TopologicalSpace C] [TopologicalSpace Y]

/-- A regular evaluation is a local distribution at its own class. -/
private theorem eval_mem_geometricAt (q : A.Index → C) (j : A.Index) :
    A.eval j ∈ geometricAt A (classFilter q (q j)) := by
  refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
  exact (eventually_comap.mp hf).self_of_nhds j rfl

/-- A test vanishing near a class at which `d ∘ q` tends to `d c` vanishes on the
regular evaluations over `d (q j)` for nearby `j`. -/
private theorem eventually_classFilter_subset {p : A.Index → Y} {q : B.Index → C} {d : C → Y}
    {c : C} (hd : ContinuousAt d c) {U : Set A.Index} (hU : U ∈ classFilter p (d c)) :
    ∀ᶠ j in classFilter q c, p ⁻¹' {d (q j)} ⊆ U := by
  obtain ⟨W, hW, hsub⟩ := mem_comap.mp hU
  filter_upwards [(hd.tendsto.comp tendsto_comap) hW] with j hj i hi
  apply hsub
  change p i ∈ W
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hi
  rw [hi]
  exact hj

variable {D : Auxiliary B} {q : B.Index → C} {V : Set B.Index} {c : C} {x : D.C}
  {p : D.aux.Index → Y} {d : C → Y}

/-- The lifted nearby regular evaluations lie in the regular span of every
neighborhood of the auxiliary class. -/
theorem Auxiliary.LocalLift.eventually_regularSpan (h : D.LocalLift q V c x p d)
    {U : Set D.aux.Index} (hU : U ∈ classFilter p (d c)) :
    ∀ᶠ j in classFilter q c, j ∈ V → D.atCenter x (B.eval j) ∈ regularSpan D.aux U := by
  filter_upwards [h.2.1, eventually_classFilter_subset h.1 hU] with j hj hsub hV
  exact Submodule.span_mono (Set.image_mono hsub) (hj hV)

/-- A linear condition holding on nearby auxiliary evaluations holds on the
lifts of nearby regular stable evaluations. -/
theorem Auxiliary.LocalLift.eventually_mem (h : D.LocalLift q V c x p d)
    (P : Submodule ℂ (Dist D.aux)) (hP : ∀ᶠ i in classFilter p (d c), D.aux.eval i ∈ P) :
    ∀ᶠ j in classFilter q c, j ∈ V → D.atCenter x (B.eval j) ∈ P := by
  filter_upwards [h.eventually_regularSpan hP] with j hj hV
  exact Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hi) (hj hV)

/-- Under detection, the lift takes the local stable dual into the local auxiliary dual. -/
theorem Auxiliary.LocalLift.map_geometricAt (h : D.LocalLift q V c x p d)
    (hdet : Detects B (classFilter q c) V) :
    (geometricAt B (classFilter q c)).map (D.atCenter x) ≤
      geometricAt D.aux (classFilter p (d c)) := by
  rintro _ ⟨τ, hτ, rfl⟩
  refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
  obtain ⟨k, hk, hreg⟩ := h.2.2 f
  have hvan : k ∈ vanishing B (classFilter q c) := by
    apply hdet k
    filter_upwards [hreg, h.eventually_mem (LinearMap.ker (Module.Dual.eval ℂ D.aux.Q f)) hf]
      with j h₁ h₂ hV
    rw [← h₁ hV]
    exact h₂ hV
  rw [hk τ hτ]
  exact (Submodule.mem_dualAnnihilator τ).mp hτ k hvan

/-- Testwise, both compositions with the diagonal germs agree with the lifted
regular evaluation near the class. -/
theorem Auxiliary.LocalLift.eventually_commute_apply (h : D.LocalLift q V c x p d)
    {g : Dist D.aux →ₗ[ℂ] Dist D.aux} {g' : Dist B →ₗ[ℂ] Dist B}
    (hg : IsGerm D.aux (classFilter p (d c)) g) (hg' : IsGerm B (classFilter q c) g')
    (f : D.aux.Q) :
    ∀ᶠ j in classFilter q c, j ∈ V →
      g (D.atCenter x (B.eval j)) f = D.atCenter x (g' (B.eval j)) f := by
  obtain ⟨k, hk, hreg⟩ := h.2.2 f
  let ev := Module.Dual.eval ℂ D.aux.Q f
  filter_upwards [h.eventually_mem ((ev.comp g).eqLocus ev) (hg.2 f), hreg, hg'.2 k]
    with j h₁ h₂ h₃ hV
  rw [hk _ (hg'.1 ⟨B.eval j, rfl⟩)]
  exact ((LinearMap.mem_eqLocus.mp (h₁ hV)).trans (h₂ hV)).trans h₃.symm

/-- Local support, regular spans and commutation with the diagonal germs on one
neighborhood independent of the test. -/
theorem liftGermTransport : LiftGermTransportStatement.{u,v,s} := by
  intro B C Y _ _ D q V c x p d _ hdet h
  have hloc := h.map_geometricAt hdet
  refine ⟨hloc, fun U hU => h.eventually_regularSpan hU, fun g g' hg hg' => ?_⟩
  exact eventually_eq_of_geometricAt (L := classFilter p (d c))
    (fun j => hg.1 ⟨D.atCenter x (B.eval j), rfl⟩)
    (fun j => hloc ⟨g' (B.eval j), hg'.1 ⟨B.eval j, rfl⟩, rfl⟩)
    (h.eventually_commute_apply hg hg')

end Transport

section Expansion

/-- Uniform central cells at the single class and the equisingular diagonal
germ on each translated lift give the auxiliary expansions, all with the same
stable germ. -/
theorem auxiliaryExpansion_of (hU : UniformCellsStatement.{u,v,s})
    (hE : EquisingularDiagonalStatement.{u,v,s,e}) :
    AuxiliaryExpansionStatement.{u,v,e,s} := by
  intro B C _ _ D q V c hdet S g' hg'
  obtain ⟨P, U, hdisj, hUo, hcU, hres⟩ := hU B C D q S.height {c} isCompact_singleton
  have hc : c ∈ U := hcU (Set.mem_singleton c)
  have hsup : ∀ c' ∈ U, geometricAt B (classFilter q c') ≤
      ⨆ c ∈ U, geometricAt B (classFilter q c) :=
    fun c' hc' => le_iSup₂ (f := fun c (_ : c ∈ U) => geometricAt B (classFilter q c)) c' hc'
  choose g hg using fun x : D.C => exists_germ D.aux (classFilter S.p (S.d x c))
  choose H hHd hHe hHv using fun x : D.C =>
    (hE D.aux S.Y S.p D.ordinary S.O S.slices (S.d x c) (S.regularity x) (g x) (hg x)).2
  refine ⟨⟨P, fun x => classFilter S.p (S.d x c), H⟩, ⟨hdisj, ?_, ?_, ?_⟩, fun x _ => hHv x⟩
  · exact fun τ hτ => hres τ (hsup c hc hτ)
  · filter_upwards [preimage_mem_comap (m := q) (hUo.mem_nhds hc)] with j hj _
    exact hres _ (hsup (q j) hj (eval_mem_geometricAt q j))
  · intro x _
    have := (orbitalSupport.2.1 D.aux S.Y S.p S.O (S.d x c)).1
    obtain ⟨-, hspan, hcomm⟩ :=
      liftGermTransport B C S.Y D q V c x S.p (S.d x) hdet (S.lift x)
    refine ⟨hHe x, hspan, ?_⟩
    have hgx : IsGerm D.aux (classFilter S.p (S.d x c)) (H x).diagonal := by
      rw [hHd x]
      exact hg x
    exact hcomm _ g' hgx hg'

end Expansion

section ClassGerm

variable {B : Tests.{u,v}} {C : Type*} [TopologicalSpace C]

/-- Class neighborhoods have an open basis, so a dense locus detects their local quotients. -/
private theorem detects_classFilter [TopologicalSpace B.Index] {q : B.Index → C} (hq : Continuous q)
    (he : ∀ f : B.Q, Continuous fun j => B.eval j f) {V : Set B.Index} (hV : Dense V)
    (c : C) : Detects B (classFilter q c) V := by
  refine denseDetection B (classFilter q c) ?_ he V hV
  intro U hU
  obtain ⟨W, hWV, hsub⟩ := mem_comap.mp hU
  obtain ⟨W', hW'W, hW', hc⟩ := mem_nhds_iff.mp hWV
  exact ⟨q ⁻¹' W', preimage_mem_comap (hW'.mem_nhds hc), hW'.preimage hq,
    (Set.preimage_mono hW'W).trans hsub⟩

/-- At each equisingular class, the equisingular diagonal germ on the ordinary
side and the auxiliary expansions for one stable germ give the class germs. -/
theorem classGerm_of (hA : AuxiliaryExpansionStatement.{u,v,e,s})
    (hE : EquisingularDiagonalStatement.{u,v,s,e}) :
    ClassGermStatement.{u,v,w,t,e,l,s,k} := by
  intro F _ _ _ _ P H hS c hc
  let _ := H.topIndex
  obtain ⟨⟨R, -, hR⟩, hN⟩ := hS c hc
  obtain ⟨g, hg⟩ := exists_germ P.A (classFilter H.p (H.d c))
  obtain ⟨g', hg'⟩ := exists_germ P.B (classFilter H.q c)
  obtain ⟨-, O, rfl, hOe, hOv⟩ := hE P.A H.Y H.p P.R H.ordinary R (H.d c) hR g hg
  have hdet : Detects P.B (classFilter H.q c) P.L.ambient :=
    detects_classFilter H.q_cont H.eval_cont H.dense c
  choose W hWe hWv using fun n =>
    hA P.B H.C (P.aux n) H.q P.L.ambient c hdet (hN n).some g' hg'
  exact ⟨⟨O, g', W⟩, ⟨hOe, hg', hWe⟩, ⟨hOv, hWv⟩⟩

end ClassGerm

end Langlands.Endoscopy.Weighted.Unramified
