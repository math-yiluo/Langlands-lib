import Langlands.Stabilization.Spectral.AdelicDecomposition

/-! # Separating the two spectral indices in a semi-finite combination -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram V : Finset (FinitePlace F)} {I : Type w}

theorem AdelicOmegaRep.HasSphericalLabel.unique {π : AdelicOmegaRep.{0,v} D}
    {c d : K.Character V} (hc : π.HasSphericalLabel K V c)
    (hd : π.HasSphericalLabel K V d) : c = d := by
  obtain ⟨x, hx, hfix⟩ := hc.1
  let y : fixedVectors (π.ordinary.comp (awayPoints F G V).subtype) (K.away V).subgroup :=
    ⟨x, fun k => hfix k.val.val (by rw [← K.away_eq V]; exact ⟨k.val, k.property, rfl⟩)⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  apply AlgHom.ext
  intro b
  apply smul_left_injective ℂ hy
  exact (hc.2 y Submodule.mem_top b).symm.trans (hd.2 y Submodule.mem_top b)

namespace AdelicSpectrum

variable (S : AdelicSpectrum.{v,w} D K ram I) {a b : I → ℂ}
local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

theorem infinitesimalPart_ne_zero {ν : InfChar} {i : I} :
    S.infinitesimalPart a ν i ≠ 0 ↔ S.infinitesimal i = ν ∧ a i ≠ 0 :=
  Set.indicator_apply_ne_zero

theorem part_ne_zero {ν : InfChar} {i : I} {c : K.Character V} :
    S.part a V ν c i ≠ 0 ↔
      (S.rep i).HasSphericalLabel K V c ∧ S.infinitesimal i = ν ∧ a i ≠ 0 :=
  Set.indicator_apply_ne_zero.trans (and_congr_right fun _ => S.infinitesimalPart_ne_zero)

theorem hasSum_infinitesimalPart (a : I → ℂ) : HasSum (S.infinitesimalPart a) a := by
  apply Pi.hasSum.mpr
  intro i
  classical
  apply (hasSum_ite_eq' (S.infinitesimal i) (a i)).congr_fun
  intro ν
  simp only [infinitesimalPart, Set.indicator_apply, Set.mem_ofPred_eq]

theorem hasSum_part (hV : ram ⊆ V) (ha : S.UnramifiedOff a V) (ν : InfChar) :
    HasSum (S.part a V ν) (S.infinitesimalPart a ν) := by
  apply Pi.hasSum.mpr
  intro i
  classical
  by_cases hi : S.infinitesimalPart a ν i = 0
  · simp [part, Set.indicator_apply, hi]
  obtain ⟨c, hc⟩ := S.spherical i V hV (ha i ((S.infinitesimalPart_ne_zero).mp hi).2)
  apply (hasSum_ite_eq' c (S.infinitesimalPart a ν i)).congr_fun
  intro d
  have he : (S.rep i).HasSphericalLabel K V d ↔ c = d :=
    ⟨hc.unique, fun h => h ▸ hc⟩
  simp only [part, Set.indicator_apply, Set.mem_ofPred_eq, he]

theorem traceAt_zero_of_ne {ν ν' : InfChar}
    (hb : ∀ i, b i ≠ 0 → S.infinitesimal i = ν) (hne : ν' ≠ ν) (f : D.Test) :
    S.traceAt b ν' f = 0 := by
  have h : S.infinitesimalPart b ν' = 0 := by
    funext i
    by_contra hi
    obtain ⟨he, hbi⟩ := S.infinitesimalPart_ne_zero.mp hi
    exact hne (he.symm.trans (hb i hbi))
  simp [traceAt, h]

theorem trace_of_single_label {ν : InfChar}
    (hb : ∀ i, b i ≠ 0 → S.infinitesimal i = ν) (f : D.Test) :
    S.trace b f = ∑' i, b i * (S.rep i).character f := by
  have h : S.infinitesimalPart b ν = b := by
    funext i
    by_cases hi : b i = 0
    · simp [infinitesimalPart, hi]
    · simp [infinitesimalPart, hb i hi]
  unfold trace
  rw [tsum_eq_single ν (fun _ hne => S.traceAt_zero_of_ne hb hne f)]
  rw [traceAt, h]

theorem trace_infinitesimalPart (a : I → ℂ) (ν : InfChar) (f : D.Test) :
    S.trace (S.infinitesimalPart a ν) f = S.traceAt a ν f :=
  S.trace_of_single_label (ν := ν) (fun _ hi => (S.infinitesimalPart_ne_zero.mp hi).1) f

theorem trace_part (a : I → ℂ) (V : Finset (FinitePlace F))
    (ν : InfChar) (c : K.Character V) (f : D.Test) :
    S.trace (S.part a V ν c) f = ∑' i, S.part a V ν c i * (S.rep i).character f :=
  S.trace_of_single_label (ν := ν) (fun _ hi => (S.part_ne_zero.mp hi).2.1) f

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D}

theorem isSemiFinite_of_single_label (ha : S.IsSemiFinite N a) {ν : InfChar}
    (hb : ∀ i, b i ≠ 0 → S.infinitesimal i = ν ∧ a i ≠ 0) : S.IsSemiFinite N b := by
  have hs : ∀ {W : Finset (FinitePlace F)} {ν' : InfChar} {c : K.Character W} {i : I},
      S.part b W ν' c i ≠ 0 → S.part a W ν' c i ≠ 0 := by
    intro W ν' c i hi
    obtain ⟨hc, he, hbi⟩ := S.part_ne_zero.mp hi
    exact S.part_ne_zero.mpr ⟨hc, he, (hb i hbi).2⟩
  refine ⟨fun i hi => ha.hermitian i (hb i hi).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    obtain ⟨R, hR, h⟩ := ha.real_bound T
    exact ⟨R, hR, fun i hi => h i (hb i hi).2⟩
  · intro W hW R hR T J hJ
    apply (ha.finite_labels W hW R hR T J hJ).subset
    rintro s ⟨hR', i, hi, hT, hJ'⟩
    exact ⟨hR', i, hs hi, hT, hJ'⟩
  · intro W hW ν' c T
    apply (ha.finite_at_label W hW ν' c T).subset
    exact fun i hi => ⟨hs hi.1, hi.2⟩
  · intro ν' T
    apply (ha.finite_at_types ν' T).subset
    exact fun i hi => ⟨(hb i hi.1).2, hi.2⟩
  · intro T f _
    apply summable_of_ne_finset_zero (s := {ν})
    intro ν' hν'
    rw [Finset.mem_singleton] at hν'
    exact norm_eq_zero.mpr (S.traceAt_zero_of_ne (fun i hi => (hb i hi).1) hν' f)

theorem hasSum_trace_parts (ha : S.IsSemiFinite N a) (hV : ram ⊆ V)
    (hu : S.UnramifiedOff a V) (T : TestTypes (K.full D)) (f : D.Test)
    (hf : T.Contains (K.full D).subtype f.val) (ν : InfChar) :
    HasSum (fun i => S.typePart a ν T i * (S.rep i).character f) (S.traceAt a ν f) ∧
    (Function.support (fun c => S.trace (S.part a V ν c) f)).Finite ∧
    HasSum (fun c => S.trace (S.part a V ν c) f) (S.traceAt a ν f) := by
  classical
  let t := (ha.finite_at_types ν T).toFinset
  have ht (i : I) : i ∈ t ↔ i ∈ S.visible a ν T := Set.Finite.mem_toFinset _
  have outside (i : I) (hi : i ∉ t) :
      S.infinitesimalPart a ν i * (S.rep i).character f = 0 := by
    by_contra hn
    obtain ⟨hi', hχ⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨he, hia⟩ := S.infinitesimalPart_ne_zero.mp hi'
    exact hi ((ht i).mpr ⟨hia, he, f, hf, hχ⟩)
  have hν : S.traceAt a ν f = ∑ i ∈ t, S.infinitesimalPart a ν i * (S.rep i).character f :=
    tsum_eq_sum outside
  have hc (c : K.Character V) : S.trace (S.part a V ν c) f =
      ∑ i ∈ t, S.part a V ν c i * (S.rep i).character f := by
    rw [S.trace_part]
    apply tsum_eq_sum
    intro i hi
    by_cases h : (S.rep i).HasSphericalLabel K V c
    · simpa [part, h] using outside i hi
    · simp [part, h]
  refine ⟨?_, ?_, ?_⟩
  · unfold traceAt
    apply (summable_of_ne_finset_zero outside).hasSum.congr_fun
    intro i
    by_cases hi : i ∈ t
    · have h := (ht i).mp hi
      simp [typePart, h, infinitesimalPart, h.2.1]
    · rw [outside i hi]
      simp [typePart, mt (ht i).mpr hi]
  · have hfin : (⋃ i ∈ (t : Set I), {c : K.Character V |
        (S.rep i).HasSphericalLabel K V c}).Finite := by
      apply t.finite_toSet.biUnion
      intro i _
      apply Set.Subsingleton.finite
      exact fun _ h _ h' => AdelicOmegaRep.HasSphericalLabel.unique h h'
    apply hfin.subset
    intro c h
    by_contra hn
    apply h
    change S.trace (S.part a V ν c) f = 0
    rw [hc]
    apply Finset.sum_eq_zero
    intro i hi
    have hno : ¬ (S.rep i).HasSphericalLabel K V c :=
      fun hl => hn (Set.mem_iUnion₂.mpr ⟨i, hi, hl⟩)
    simp [part, hno]
  · rw [hν]
    have hp := Pi.hasSum.mp (S.hasSum_part hV hu ν)
    apply (hasSum_sum (s := t) fun i _ => (hp i).mul_right ((S.rep i).character f)).congr_fun
    exact hc

end AdelicSpectrum

/-- The two successive partitions of a semi-finite representation and their traces. -/
theorem adelicDecomposition : AdelicDecompositionStatement.{v,w} := by
  intro F _ _ G _ _ _ D K ram I S N a ha V hV hu
  refine ⟨S.hasSum_infinitesimalPart a, ?_, ?_⟩
  · intro ν
    refine ⟨S.isSemiFinite_of_single_label ha (ν := ν) ?_, S.hasSum_part hV hu ν, ?_⟩
    · exact fun _ hi => S.infinitesimalPart_ne_zero.mp hi
    · intro c
      exact S.isSemiFinite_of_single_label ha (ν := ν) fun _ hi => (S.part_ne_zero.mp hi).2
  · intro T f hf
    refine ⟨?_, S.hasSum_trace_parts ha hV hu T f hf⟩
    exact (ha.absolute T f hf).of_norm.hasSum.congr_fun fun ν =>
      S.trace_infinitesimalPart a ν f

end Langlands.Stabilization.Spectral
