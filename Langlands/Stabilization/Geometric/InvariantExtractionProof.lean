import Langlands.Stabilization.Geometric.InvariantExtraction
import Langlands.Stabilization.Geometric.HeckeGeometricCriteriaProof
import Langlands.Stabilization.Geometric.OrbitalSeparationProof

/-! # Uniqueness of the invariant coefficients in the geometric recursion -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {T : GeometricTests ζ V} {D : DistributionBasis ζ V T} {k : GeometricRange}

namespace DistributionBasis

private theorem finite_projection {E : Set D.Γ} (he : T.DiscreteIndices E) :
    T.LocallyFinite (Sigma.fst '' E) := by
  intro X hX
  apply ((he X hX).image Sigma.fst).subset
  rintro p ⟨⟨γ, hγ, rfl⟩, hd⟩
  exact ⟨γ, ⟨hγ, hd⟩, rfl⟩

private theorem elliptic_admissible {E : Set D.Γ} (he : D.InvariantSupport elliptic E)
    (p : ζ.Part V) (hp : p ∈ Sigma.fst '' E) : ζ.RationalAdmissible V p := by
  obtain ⟨γ, hγ, rfl⟩ := hp
  obtain ⟨h, ha⟩ := he.2 rfl γ hγ
  have had := (((localization D).2.2 (ζ.weylConstant V)).1 γ).mp ha
  have hg : ζ.GlobalPart V γ.1 := by
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨i, x, _, _, _, hx, _⟩ := hc
    exact Or.inl ⟨i, x, _, D.liesOver _, c.val, D.orbitalPart c, hx⟩
  obtain ⟨a, heq⟩ := hg.weylTuple_image
  change Admissible F V (G.weylTuple V '' ζ.locus V γ.1) at had
  rw [heq] at had
  refine ⟨a, had, fun x hx => ?_⟩
  exact Set.mem_singleton_iff.mp (heq ▸ Set.mem_image_of_mem (G.weylTuple V) hx :
    G.weylTuple V x ∈ {localizePolynomial F V a})

private theorem elliptic_replacement {E : Set D.Γ} (he : D.InvariantSupport elliptic E)
    (N : D.RegularNormalization) (ht : T.IsHecke) (hv : ∃ v : FinitePlace F, Sum.inr v ∈ V) :
    D.AdmissibleReplacement (Sigma.fst '' E) := by
  obtain ⟨K, hK⟩ := ht
  obtain ⟨v, hv⟩ := hv
  let w : V := ⟨Sum.inr v, hv⟩
  obtain ⟨hc, hk⟩ := (heckeGeometricCriteria.{u,0,0,0} (F := F)).1 G Z ζ V T D w
  have hcmp : T.CompactModTorus := by
    rw [hK]
    exact GeometricTests.hecke_compactModTorus _ _ _ _ _
  have hcut : T.StableCutoffs w := by
    rw [hK]
    exact GeometricTests.hecke_stableCutoffs _ _ _ _ _ v hv
  exact (admissibleReplacement F G Z ζ V v hv (Z.weylRegularity V)).1 T D hcmp
    (hc hcut) (hk (D.stableOrbitalKernels_of_regular N.kernel w)) _
    (finite_projection he.1) (elliptic_admissible he)

private def Separates (D : DistributionBasis ζ V T) (k : GeometricRange) : Prop :=
  ∀ E, D.InvariantSupport k E → ∀ γ ∈ E, ∃ f : ↥(k.tests T),
    ∀ μ ∈ E, D.invariant μ f.val = if μ = γ then 1 else 0

private theorem separates (hn : D.NormalizedTests)
    (hr : k = .orbital ∨ (T.IsHecke ∧ ∃ v : FinitePlace F, Sum.inr v ∈ V)) : D.Separates k := by
  obtain ⟨_, N, M, hsep, ho⟩ := hn
  have hv := (testMultipliers F G Z ζ V T D N M hsep ho).1
  intro E hE γ hγ
  obtain ⟨f, hf⟩ := orbitalSeparation D hv D.A E hE.1 γ hγ
  cases k with
  | orbital => exact ⟨⟨f, Submodule.mem_top⟩, hf⟩
  | elliptic =>
    obtain ⟨ht, hfin⟩ := hr.resolve_left (by nofun)
    obtain ⟨g, hg, _, _, hd⟩ := elliptic_replacement hE N ht hfin f
    refine ⟨⟨g, hg⟩, fun μ hμ => ?_⟩
    have he := (localization D).1 μ.1 (D.A μ.1 μ.2) (f - g) (hd _ ⟨μ, hμ, rfl⟩)
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).symm.trans (hf μ hμ)

private theorem InvariantSupport.union {E E' : Set D.Γ}
    (h : D.InvariantSupport k E) (h' : D.InvariantSupport k E') : D.InvariantSupport k (E ∪ E') := by
  constructor
  · intro X hX
    apply ((h.1 X hX).union (h'.1 X hX)).subset
    rintro γ ⟨he | he, hd⟩
    · exact Or.inl ⟨he, hd⟩
    · exact Or.inr ⟨he, hd⟩
  · intro hk γ hγ
    exact Or.elim hγ (h.2 hk γ) (h'.2 hk γ)

variable {I : ↥(k.tests T) →ₗ[ℂ] ℂ} {a a' : D.Γ → ℂ}

private theorem InvariantSeries.read_off (h : D.InvariantSeries k I a) (γ : D.Γ)
    (f : ↥(k.tests T)) (hf : ∀ μ ∈ Function.support a,
      D.invariant μ f.val = if μ = γ then 1 else 0) : I f = a γ := by
  rw [h.2 f, finsum_eq_single _ γ]
  · by_cases he : a γ = 0
    · rw [he, zero_mul]
    · rw [hf γ he, ite_eq_left rfl, mul_one]
  · intro μ hμ
    by_cases he : a μ = 0
    · rw [he, zero_mul]
    · rw [hf μ he, ite_eq_right hμ, mul_zero]

theorem InvariantSeries.eq_of_separation (h : D.InvariantSeries k I a)
    (h' : D.InvariantSeries k I a')
    (hs : ∀ E, D.InvariantSupport k E → ∀ γ ∈ E, ∃ f : ↥(k.tests T),
      ∀ μ ∈ E, D.invariant μ f.val = if μ = γ then 1 else 0) : a = a' := by
  funext γ
  by_cases hγ : γ ∈ Function.support a ∪ Function.support a'
  · obtain ⟨f, hf⟩ := hs _ (h.1.union h'.1) γ hγ
    exact (h.read_off γ f fun μ hμ => hf μ (Or.inl hμ)).symm.trans
      (h'.read_off γ f fun μ hμ => hf μ (Or.inr hμ))
  · have h₁ : a γ = 0 := Classical.byContradiction fun he => hγ (Or.inl he)
    have h₂ : a' γ = 0 := Classical.byContradiction fun he => hγ (Or.inr he)
    exact h₁.trans h₂.symm

private theorem InvariantSeries.part_finite (h : D.InvariantSeries k I a) (p : ζ.Part V) :
    (Function.support fun j : D.gamma p => a ⟨p, j⟩).Finite := by
  by_cases he : Nonempty (D.gamma p)
  · obtain ⟨j⟩ := he
    obtain ⟨f, hf⟩ : ∃ f : T.space, ¬ Disjoint (T.support f) (ζ.locus V p) := by
      by_contra! hn
      apply (D.A p).ne_zero j
      exact Subtype.ext (LinearMap.ext fun f => (localization D).1 p _ f (hn f))
    have hs := h.1.1 (T.support f) ⟨{f}, by simp⟩
    exact (hs.preimage_embedding (Function.Embedding.sigmaMk p)).subset fun _ hj => ⟨hj, hf⟩
  · exact Set.finite_empty.subset fun j _ => (he ⟨j⟩).elim

private theorem recover (h : D.InvariantSeries k I a) (hs : D.Separates k) :
    ∃! q, D.Recovers k I q := by
  let q := fun p => Finsupp.ofSupportFinite _ (h.part_finite p)
  have hp := finite_projection h.1.1
  have he (p : ζ.Part V) (hn : q p ≠ 0) : p ∈ Sigma.fst '' Function.support a := by
    by_contra hm
    apply hn
    ext j
    exact Classical.byContradiction fun hj => hm ⟨⟨p, j⟩, hj, rfl⟩
  have hq : T.LocallyFinite {p | q p ≠ 0} :=
    fun X hX => (hp X hX).subset fun p hh => ⟨he p hh.1, hh.2⟩
  let b : D.Blocks := fun p => (D.A p).repr.symm (q p)
  have hb : D.FiniteOnSupports b := by
    intro X hX
    apply (hq X hX).subset
    exact fun p hh => ⟨fun hz => hh.1 (by simp [b, hz]), hh.2⟩
  refine ⟨q, ⟨hq, h, ?_, fun a' h' γ => congrFun (h.eq_of_separation h' hs) γ⟩, ?_⟩
  · intro f
    rw [h.2 f, (((localization D).2.1 b hb f.val).2 D.A).2]
    apply finsum_congr
    intro γ
    simp only [summand, b, LinearEquiv.apply_symm_apply]
    rfl
  · intro q' h'
    funext p
    exact Finsupp.ext fun j => h'.2.2.2 a h ⟨p, j⟩

end DistributionBasis

/-- Extraction for the invariant orbital and elliptic forms. -/
theorem invariantExtraction : InvariantExtractionStatement.{u} := by
  intro F _ _ G Z ζ V T D k hn hr
  have hs := DistributionBasis.separates hn hr
  refine ⟨hs, fun I h => ?_⟩
  obtain ⟨_, ha⟩ := h
  exact DistributionBasis.recover ha hs

end Langlands.Stabilization.Geometric
