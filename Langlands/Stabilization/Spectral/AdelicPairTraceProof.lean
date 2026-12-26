import Langlands.Stabilization.Spectral.AdelicPairTrace
import Langlands.Stabilization.Spectral.AdelicLeviComparisonProof

/-! # Matching spherical insertions and summing the source traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {V : Finset (FinitePlace F)}

private theorem displayed_test (D : AdelicTwist F G) (K : AdelicLevels F G)
    (V : Finset (FinitePlace F)) (f : D.Test) :
    ∃ T : TestTypes (K.displayed D V), T.Contains (K.displayed D V).subtype f.val := by
  obtain ⟨T₀, ht⟩ := (adelicTestTypes D K).2.1 f
  obtain ⟨T, hT⟩ := TransferRows.displayed_types D K V T₀
  exact ⟨T, hT f ht⟩

theorem AdelicSpectrum.HeckeSum.evaluate {n : ℕ} {f : D.Test} {a : Fin n → D.Test}
    {b : Fin n → LevelHeckeAlgebra ℂ (K.away V).subgroup} (h : S.HeckeSum V f a b)
    (c : K.Character V) (d : I → ℂ)
    (hl : ∀ i, d i ≠ 0 → (S.rep i).HasSphericalLabel K V c)
    (hs : ∀ k, Summable (fun i => d i * (S.rep i).character (a k))) :
    ∑' i, d i * (S.rep i).character f =
      ∑ k, c (b k) * ∑' i, d i * (S.rep i).character (a k) := by
  calc
    _ = ∑' i, ∑ k, c (b k) * (d i * (S.rep i).character (a k)) := by
      apply tsum_congr
      intro i
      by_cases hi : d i = 0
      · simp [hi]
      rw [h i c (hl i hi), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Summable.tsum_finsetSum fun k _ => (hs k).mul_left (c (b k))]
      exact Finset.sum_congr rfl fun _ _ => tsum_mul_left

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D}

theorem DiscreteSource.SphericalMatch.comparison {P : DiscreteSource.{v,w,v',w'} S}
    {f : D.Test} {g : P.twist.Test} (hfg : P.SphericalMatch V f g)
    (h : P.Inputs N) (hV : ram ⊆ V)
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    {p : P.Pair V} (hm : P.MapsTo ν c p) :
    (∑' i, P.rows.coeff V p.1 p.2 i * (S.rep i).character f) =
      P.spectrum.trace (P.spectrum.part P.stable V p.1 p.2) g := by
  rcases hfg with ho | ⟨_, _, _, n, a, a', b, b', ha, hf, hg, hb⟩
  · exact h.comparison V hV f g ho p.1 p.2
  have hl : ∀ i, P.rows.coeff V p.1 p.2 i ≠ 0 → (S.rep i).HasSphericalLabel K V c := by
    intro i hi
    obtain ⟨_, hi', ht⟩ := (h.bounds.labels V hV p.1 p.2 i hi).2.2.1
    exact ht.unique hm.2 ▸ hi'
  have hs (k : Fin n) : Summable (fun i => P.rows.coeff V p.1 p.2 i *
      (S.rep i).character (a k)) := by
    obtain ⟨T, hT⟩ := displayed_test D K V (a k)
    apply summable_of_hasFiniteSupport
    apply ((h.bounds.finite_incidence h.induction.1 hV (P.rows.dest p.1) T).image Prod.snd).subset
    intro i hi
    obtain ⟨hi, hn⟩ := mul_ne_zero_iff.mp hi
    exact ⟨(p, i), ⟨rfl, hi, a k, hT, hn⟩, rfl⟩
  have hs' (k : Fin n) : Summable (fun i => P.spectrum.part P.stable V p.1 p.2 i *
      (P.spectrum.rep i).character (a' k)) := by
    obtain ⟨T, hT⟩ := displayed_test P.twist P.levels V (a' k)
    apply summable_of_hasFiniteSupport
    apply (h.induction.1.finite_at_label V (h.bounds.places.trans hV) p.1 p.2 T).subset
    intro i hi
    obtain ⟨hi, hn⟩ := mul_ne_zero_iff.mp hi
    exact ⟨hi, a' k, hT, hn⟩
  rw [hf.evaluate c _ hl hs, P.spectrum.trace_part,
    hg.evaluate p.2 _ (fun _ hi => (P.spectrum.part_ne_zero.mp hi).1) hs']
  apply Finset.sum_congr rfl
  intro k _
  rw [hb k p.2 c hm.2, h.comparison V hV _ _ (ha k) p.1 p.2, P.spectrum.trace_part]

omit [IsAffineHom G.X.hom] in
private theorem ordinary_character (S : AdelicSpectrum.{v,w} D K ram I)
    (V : Finset (FinitePlace F)) (f : D.Test) :
    ∃ W : LeviCharacter S V, ∀ d : I → ℂ, W.eval d = ∑' i, d i * (S.rep i).character f := by
  obtain ⟨T, hT⟩ := displayed_test D K V f
  let W : LeviCharacter S V := {
    types := T
    Λ := Unit
    Q := fun _ => Unit
    measures := fun _ => Measure.dirac ()
    r := fun _ _ => 1
    localValue := fun i _ _ => (S.rep i).character f
    convergence := fun _ _ => integrable_const _
    visible := fun _ hn => ⟨f, hT, by simpa [GlobalWeightedCharacter.value] using hn⟩ }
  refine ⟨W, fun d => tsum_congr fun i => ?_⟩
  simp [LeviCharacter.value, W, GlobalWeightedCharacter.value, mul_comm]

theorem adelicPairTrace : AdelicPairTraceStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ _ D K ram I S B N h V hV f
  have hd := adelicDiscreteDecomposition B N h
  have hp := hd.2.2.1 V hV
  constructor
  · intro hf
    have he (j : ↥(B.E V)) := ((hp.2 f hf).2 j.val j.property).1
    choose g hg using he
    exact ⟨g, fun j => Or.inl (hg j)⟩
  intro g hg ν c
  obtain ⟨W, hW⟩ := ordinary_character S V f
  have hw : W.Compares B ν c (B.sourceTrace g) := by
    intro j hj p hm
    rw [hW, AdelicEndoscopicFamily.sourceTrace, dite_eq_left hj]
    exact ((hg ⟨j, hj⟩).comparison (h.each j)
      (Finset.union_subset hV ((B.level V hV j).mp hj)) hm).symm
  have he := (adelicLeviComparison B N B.coefficients h hd.1 V hV ν c W
    (B.sourceTrace g) hw).2.2.2
  refine ⟨he.1, ?_⟩
  rw [AdelicEndoscopicFamily.pairTrace, he.2.1, hW, ← hp.1 ν c, S.trace_part]

end Langlands.Stabilization.Spectral
