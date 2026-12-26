import Langlands.Stabilization.Geometric.AdmissibleReplacement
import Langlands.Stabilization.Geometric.AdmissiblePolynomialCutProof

/-! # Realizing admissible germs on rational parts by a finite-place cutoff -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace AdmissibleReplacement

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

private theorem same_degree {k : Type u} [Field k] [CharZero k] (H : Component k)
    (x : H.points) : (weylPolynomial H.reductive x).natDegree =
      (weylPolynomial H.reductive 1).natDegree := by
  let _ := H.reductive.isAffineHom
  let _ := H.reductive.smooth
  unfold weylPolynomial
  rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]

private theorem degree_bound (G : GlobalKGroup F) (w : S) :
    ∃ d : ℕ, ∀ x : G.Points S, (G.weylTuple S x w).natDegree ≤ d := by
  let H := G.localGroup w.val
  let _ := H.finite
  let _ := Fintype.ofFinite H.Index
  let d (i : H.Index) := (weylPolynomial (H.component i).reductive 1).natDegree
  refine ⟨Finset.univ.sup d, fun x => ?_⟩
  unfold GlobalKGroup.weylTuple
  apply Polynomial.natDegree_map_le.trans
  rw [same_degree]
  exact Finset.le_sup (f := d) (Finset.mem_univ (x.1 w))

private theorem bounds (hr : Z.WeylRegularity S) (ht : T.CompactModTorus) (f : T.space) :
    CompactCoefficientBounds F S (G.weylTuple S '' T.support f) := by
  let _ := GeometricTests.domainTopology Z S
  obtain ⟨C, hc, hs⟩ := ht f
  intro n
  let c (y : Z.Domain S) (w : S) := (G.weylTuple S (GeometricTests.forgetHeight Z S y) w).coeff n
  have h : Continuous c := continuous_pi fun w => (continuous_apply n).comp (hr.1 w)
  refine ⟨c '' C, hc.image h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, t, rfl⟩ := hs x hx
  rw [hr.2 y t]
  exact ⟨y, hy, rfl⟩

private theorem cut_support (hr : Z.WeylRegularity S) (w : S)
    {U : Set (ℕ → placeCompletion F w.val)} (hu : IsClopen U) (f g : T.space)
    (hg : g.val = ((G.weylCoefficients S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U).indicator f.val) :
    T.support g ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∈ U} ∧
    T.support (f - g) ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∉ U} := by
  let _ := GeometricTests.domainTopology Z S
  let A := (G.weylCoefficients S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U
  have ha : IsClopen A := hu.preimage (hr.1 w)
  have h₁ : Function.support g.val ⊆ Function.support f.val ∩ A := by
    intro x h
    change g.val x ≠ 0 at h
    rw [hg] at h
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx] at h
      exact ⟨h, hx⟩
    · exact (h (Set.indicator_of_notMem hx _)).elim
  have h₂ : Function.support (f - g).val ⊆ Function.support f.val ∩ Aᶜ := by
    intro x h
    change f.val x - g.val x ≠ 0 at h
    rw [hg] at h
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, sub_self] at h
      exact (h rfl).elim
    · rw [Set.indicator_of_notMem hx, sub_zero] at h
      exact ⟨h, hx⟩
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, closure_mono (h₁.trans Set.inter_subset_left) hx, rfl⟩,
      closure_minimal (h₁.trans Set.inter_subset_right) ha.isClosed hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, closure_mono (h₂.trans Set.inter_subset_left) hx, rfl⟩,
      closure_minimal (h₂.trans Set.inter_subset_right) ha.compl.isClosed hx⟩

private theorem cut_null (w : S) (hker : D.StableFibreKernels w)
    (U : Set (ℕ → placeCompletion F w.val)) {f g : T.space}
    (hg : T.support g ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∈ U})
    (hd : T.support (f - g) ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∉ U})
    (hf : f ∈ D.stablyNull) : g ∈ D.stablyNull := by
  obtain ⟨B, hb, h⟩ := hker
  apply (h g).mpr
  intro L hL
  obtain ⟨a, ha⟩ := hb L hL
  by_cases hu : a ∈ U
  · have he := ha (f - g) (Set.disjoint_left.mpr fun x hx he => (hd hx).2
      ((show G.weylCoefficients S w x = a from he).symm ▸ hu))
    rw [map_sub, sub_eq_zero] at he
    exact he.symm.trans ((h f).mp hf L hL)
  · exact ha g (Set.disjoint_left.mpr fun x hx he => hu
      ((show G.weylCoefficients S w x = a from he) ▸ (hg hx).2))

private theorem realize (hr : Z.WeylRegularity S) (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (ht : T.CompactModTorus) (hcut : T.WeylCutoffs ⟨Sum.inr v, hv⟩)
    (hker : D.StableFibreKernels ⟨Sum.inr v, hv⟩) (P : Set (ζ.Part S))
    (hl : T.LocallyFinite P) (hP : ∀ p ∈ P, ζ.RationalAdmissible S p) :
    D.AdmissibleReplacement P := by
  intro f
  let E := {p ∈ P | ¬ Disjoint (T.support f) (ζ.locus S p)}
  have hE : E.Finite := hl _ ⟨{f}, by simp⟩
  let _ := hE.to_subtype
  choose a ha he using fun p : E => hP p.val p.property.1
  let A := Set.range a
  have hA : A.Finite := Set.finite_range a
  have hadm : Admissible F S (localizePolynomial F S '' A) := by
    refine ⟨T.arch, ?_, ?_⟩
    · rintro ⟨_, ⟨p, rfl⟩, hp⟩
      exact (ha p).2.1 (Set.mem_singleton_iff.mpr hp.symm)
    · rintro q ⟨_, ⟨p, rfl⟩, hp⟩
      exact (ha p).2.2 q (Set.mem_singleton_iff.mpr hp.symm)
  let w : S := ⟨Sum.inr v, hv⟩
  let C := G.weylTuple S '' T.support f
  obtain ⟨d, hd⟩ := degree_bound G w
  have hb : ∃ d : ℕ, ∀ y ∈ C, (y w).natDegree ≤ d := by
    refine ⟨d, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hd x
  obtain ⟨U, hu, hkeep, hAdm⟩ :=
    (admissiblePolynomialCut F S T.arch v hv C (bounds hr ht f) hb).2 A hA hadm
  let g : T.space := ⟨_, hcut U hu f⟩
  obtain ⟨hg, hdiff⟩ := cut_support hr w hu f g rfl
  refine ⟨g, ?_, fun _ hx => (hg hx).1, cut_null w hker U hg hdiff, ?_⟩
  · change Admissible F S (G.weylTuple S '' T.support g)
    apply hAdm.mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, (hg hx).1, rfl⟩, (hg hx).2⟩
  · intro p hp
    apply Set.disjoint_left.mpr
    intro x hx hxp
    let i : E := ⟨p, hp, fun h => Set.disjoint_left.mp h (hdiff hx).1 hxp⟩
    apply (hdiff hx).2
    unfold GlobalKGroup.weylCoefficients
    rw [he i x hxp]
    exact hkeep (a i) ⟨i, rfl⟩

end AdmissibleReplacement

open GeometricTests AdmissibleReplacement in
/-- Admissible replacement along a locally finite set of rationally admissible
parts, for general tests and for the Hecke tests. -/
theorem admissibleReplacement : AdmissibleReplacementStatement.{u} := by
  intro F _ _ G Z ζ S v hv w hr
  constructor
  · intro T D
    exact realize hr v hv
  · intro harch hZ K D Q hloc N
    exact realize hr v hv (hecke_compactModTorus ζ S harch hZ K) hloc.1
      (hloc.2.1 (D.stableOrbitalKernels_of_regular N.kernel w))

end Langlands.Stabilization.Geometric
