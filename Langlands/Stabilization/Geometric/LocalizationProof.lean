import Langlands.Stabilization.Geometric.Localization

/-! # Geometric localization

A proof of `LocalizationStatement`: vanishing of the basis distributions away
from their loci, flattening of block sums on a fixed test, admissibility of
basis indices, and detection of vanishing and of stability by isolating one
semisimple part on a bounded set. -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

namespace DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

private theorem evaluate_block {p : ζ.Part V} {J : Type u}
    (B : Module.Basis J ℂ (D.U p)) (d : D.U p) (f : T.space) :
    d.val f = ∑ j ∈ (B.repr d).support, B.repr d j * (B j).val f := by
  have h := congrArg (fun x : D.U p => x.val f) (B.repr.symm_apply_apply d).symm
  simpa only [B.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h

private theorem vanishes_away (p : ζ.Part V) (d : D.U p) (f : T.space)
    (h : Disjoint (T.support f) (ζ.locus V p)) : d.val f = 0 := by
  rw [D.evaluate_block (D.A p)]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  obtain ⟨C, _, hc, hv⟩ := D.supported ⟨p, i⟩
  apply hv f
  refine h.mono_right ?_
  rintro x ⟨c, hC, hx⟩
  exact ⟨_, D.liesOver ⟨p, i⟩, c, hc c hC, hx⟩

private theorem finite_window (d : D.Blocks) (hd : D.FiniteOnSupports d)
    (X : Set (G.Points V)) (hX : T.Bounded X) :
    ∃ s : Finset (ζ.Part V), ∀ p, d p ≠ 0 → ¬ Disjoint X (ζ.locus V p) → p ∈ s := by
  have h := hd X hX
  exact ⟨h.toFinset, fun _ h₁ h₂ => h.mem_toFinset.mpr ⟨h₁, h₂⟩⟩

private theorem flatten (d : D.Blocks) (hd : D.FiniteOnSupports d) (f : T.space) :
    (Function.support fun p => (d p).val f).Finite ∧
    ∀ {J : ζ.Part V → Type u} (B : ∀ p, Module.Basis (J p) ℂ (D.U p)),
      (Function.support (D.summand d B f)).Finite ∧
      D.blockSum d f = ∑ᶠ j, D.summand d B f j := by
  obtain ⟨s, hs⟩ := D.finite_window d hd (T.support f) ⟨{f}, by simp⟩
  have hval : (Function.support fun p => (d p).val f) ⊆ (s : Set (ζ.Part V)) := by
    intro p hp
    change (d p).val f ≠ 0 at hp
    exact hs p (fun hz => hp (by rw [hz]; rfl)) (fun h => hp (D.vanishes_away p _ f h))
  refine ⟨s.finite_toSet.subset hval, ?_⟩
  intro J B
  let t := fun p => ((B p).repr (d p)).support
  have hflat : Function.support (D.summand d B f) ⊆ (s.sigma t : Set (Σ p, J p)) := by
    rintro ⟨p, j⟩ h
    change (B p).repr (d p) j * (B p j).val f ≠ 0 at h
    obtain ⟨hc, he⟩ := mul_ne_zero_iff.mp h
    refine Finset.mem_sigma.mpr ⟨hs p ?_ ?_, Finsupp.mem_support_iff.mpr hc⟩
    · intro hz
      exact hc (by rw [hz, map_zero]; rfl)
    · exact fun hdis => he (D.vanishes_away p _ f hdis)
  refine ⟨(s.sigma t).finite_toSet.subset hflat, ?_⟩
  unfold blockSum
  rw [finsum_eq_sum_of_support_subset _ hval, finsum_eq_sum_of_support_subset _ hflat,
    Finset.sum_sigma]
  exact Finset.sum_congr rfl fun p _ => D.evaluate_block (B p) (d p) f

private theorem ss_subset {p : ζ.Part V} {s : ζ.SS V} (hs : s ∈ p.val) :
    s.val ⊆ ζ.locus V p := by
  intro x hx
  refine ⟨s, hs, s.val, ?_, hx⟩
  obtain ⟨j, t, he, ht, _⟩ := s.property
  refine ⟨j, t, t, he, he, fun v => ⟨ht v, 1, ?_, Commute.one_right _, (mul_one _).symm⟩⟩
  intro n ρ
  rw [map_one, Units.val_one, sub_self]
  exact ⟨1, pow_one _⟩

private theorem admissible_orbit (hw : ζ.WeylConstant V) (a : D.Γ) :
    D.admissibleΓ a ↔ GeometricRange.elliptic.allowed a.1 := by
  change G.AdmissibleSet V (D.semisimple a).val ↔ G.AdmissibleSet V (ζ.locus V a.1)
  refine ⟨fun h => Admissible.mono h ?_, fun h =>
    Admissible.mono h (Set.image_mono (ss_subset (D.liesOver a)))⟩
  rintro _ ⟨y, hy, rfl⟩
  have hn : (D.semisimple a).val.Nonempty := by
    obtain ⟨j, t, he, _⟩ := (D.semisimple a).property
    rw [he]
    exact ⟨_, 1, 1, rfl⟩
  obtain ⟨x, hx⟩ := hn
  exact ⟨x, hx, hw _ _ (D.liesOver a) x hx y hy⟩

private theorem admissible_extended (hw : ζ.WeylConstant V) (δ : D.ΔE) :
    D.admissibleΔE δ ↔ GeometricRange.elliptic.allowed δ.1 := by
  obtain ⟨p, j⟩ := δ
  have hrow : (D.transfer ⟨p, j⟩).support = ((D.A p).repr (D.B p j)).support.map
      (Function.Embedding.sigmaMk p) := Finsupp.support_embDomain _ _
  constructor
  · intro h
    have hn : (D.A p).repr (D.B p j) ≠ 0 := by
      rw [EmbeddingLike.map_ne_zero_iff]
      exact (D.B p).ne_zero j
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    apply (D.admissible_orbit hw ⟨p, i⟩).mp
    apply D.admissibleΓ_of_transfer h
    exact hrow.symm ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
  · intro h
    change G.AdmissibleSet V (ζ.locus V p) at h
    apply Admissible.mono h
    apply Set.image_mono
    unfold semisimplePart
    apply Set.iUnion_subset
    intro a
    apply Set.iUnion_subset
    intro ha
    rw [hrow] at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact ss_subset (D.liesOver ⟨p, i⟩)

private theorem allowed_of_meets (hw : ζ.WeylConstant V) {k : GeometricRange}
    {p : ζ.Part V} {f : T.space} (hf : f ∈ k.tests T)
    (hm : ¬ Disjoint (T.support f) (ζ.locus V p)) : k.allowed p := by
  cases k with
  | orbital => trivial
  | elliptic =>
    change G.AdmissibleSet V (T.support f) at hf
    change G.AdmissibleSet V (ζ.locus V p)
    obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp hm
    obtain ⟨s, hs, hsy⟩ := hy'
    obtain ⟨j, t, he, _⟩ := s.property
    have hn : s.val.Nonempty := by rw [he]; exact ⟨_, 1, 1, rfl⟩
    obtain ⟨x, hx⟩ := hn
    apply Admissible.mono hf
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨y, hy, (hw _ _ hs x hx y ⟨s, hs, hsy⟩).symm.trans (hw _ _ hs x hx z hz)⟩

private theorem isolate {k : GeometricRange} (hv : D.LocalVariation k)
    (d : D.Blocks) (hd : D.FiniteOnSupports d) (p : ζ.Part V)
    (hp : k.allowed p) (f : T.space) :
    ∃ g ∈ k.tests T, (f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      D.blockSum d g = (d p).val f := by
  obtain ⟨X, hX, hi⟩ := hv p hp f
  obtain ⟨s, hs⟩ := D.finite_window d hd X hX
  let t := fun q => ((D.A q).repr (d q)).support
  obtain ⟨g, hg, hgX, hn, he⟩ := hi ((insert p s).sigma t)
  have hval (q : ζ.Part V) (hq : q ∈ insert p s) (i : D.gamma q) (hi : i ∈ t q) :
      (D.A q i).val g = if q = p then (D.A q i).val f else 0 :=
    he ⟨q, i⟩ (Finset.mem_sigma.mpr ⟨hq, hi⟩)
  refine ⟨g, hg, hn, ?_⟩
  unfold blockSum
  rw [finsum_eq_single _ p]
  · rw [D.evaluate_block (D.A p) _ g, D.evaluate_block (D.A p) _ f]
    refine Finset.sum_congr rfl fun i h => ?_
    rw [hval p (Finset.mem_insert_self _ _) i h, ite_eq_left rfl]
  · intro q hqp
    by_cases hq : q ∈ s
    · rw [D.evaluate_block (D.A q)]
      refine Finset.sum_eq_zero fun i h => ?_
      rw [hval q (Finset.mem_insert_of_mem hq) i h, ite_eq_right hqp, mul_zero]
    · by_contra hne
      apply hq
      apply hs q (fun hz => hne (by rw [hz]; rfl))
      exact fun hdis => hne (D.vanishes_away q _ g (hdis.mono_left hgX))

private theorem detects (hw : ζ.WeylConstant V) {k : GeometricRange} (hv : D.LocalVariation k)
    (d : D.Blocks) (hd : D.FiniteOnSupports d) (N : Submodule ℂ T.space)
    (hN : N = ⊤ ∨ N = D.stablyNull) :
    (∀ f ∈ k.tests T, f ∈ N → D.blockSum d f = 0) ↔
      ∀ p, k.allowed p → N ≤ LinearMap.ker (d p).val := by
  constructor
  · intro h p hp f hf
    obtain ⟨g, hg, hn, he⟩ := D.isolate hv d hd p hp f
    have hgN : g ∈ N := by
      rcases hN with rfl | rfl
      · exact Submodule.mem_top
      · exact hn hf
    exact LinearMap.mem_ker.mpr (he.symm.trans (h g hg hgN))
  · intro h f hf hn
    apply finsum_eq_zero_of_forall_eq_zero
    intro p
    by_cases hdis : Disjoint (T.support f) (ζ.locus V p)
    · exact D.vanishes_away p _ f hdis
    · exact LinearMap.mem_ker.mp (h p (allowed_of_meets hw hf hdis) hn)

private theorem detect_zero (hw : ζ.WeylConstant V) {k : GeometricRange}
    (hv : D.LocalVariation k) (d : D.Blocks) (hd : D.FiniteOnSupports d) :
    (∀ f ∈ k.tests T, D.blockSum d f = 0) ↔ ∀ p, k.allowed p → d p = 0 := by
  have h := D.detects hw hv d hd ⊤ (Or.inl rfl)
  constructor
  · intro hz p hp
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    exact LinearMap.mem_ker.mp (h.mp (fun g hg _ => hz g hg) p hp Submodule.mem_top)
  · intro hz f hf
    refine h.mpr (fun p hp => ?_) f hf Submodule.mem_top
    rw [hz p hp]
    exact fun _ _ => LinearMap.mem_ker.mpr rfl

private theorem detect_stable (hw : ζ.WeylConstant V) {k : GeometricRange}
    (hv : D.LocalVariation k) (d : D.Blocks) (hd : D.FiniteOnSupports d) (hb : D.StableSpan) :
    (∀ f ∈ k.tests T, f ∈ D.stablyNull → D.blockSum d f = 0) ↔
      ∀ p, k.allowed p → ∀ δ : D.delta p, (⟨p, δ⟩ : D.ΔE) ∉ D.Δ →
        (D.B p).repr (d p) δ = 0 := by
  rw [D.detects hw hv d hd D.stablyNull (Or.inr rfl)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [hb p, (D.B p).mem_span_image]
  constructor
  · intro h δ hn
    exact Classical.byContradiction fun hne => hn (h (Finsupp.mem_support_iff.mpr hne))
  · intro h δ hδ
    exact Classical.byContradiction fun hn => Finsupp.mem_support_iff.mp hδ (h δ hn)

end DistributionBasis

theorem localization : LocalizationStatement.{u} := by
  intro F _ _ G Z ζ V T D
  refine ⟨D.vanishes_away, D.flatten, fun hw => ⟨D.admissible_orbit hw,
    D.admissible_extended hw, ?_⟩⟩
  intro k hv d hd
  exact ⟨D.detect_zero hw hv d hd, D.detect_stable hw hv d hd⟩

end Langlands.Stabilization.Geometric
