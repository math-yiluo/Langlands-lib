import Langlands.Stabilization.Spectral.AdelicTransferBounds
import Langlands.Stabilization.Spectral.AdelicTypeLevelProof
import Langlands.Stabilization.Spectral.LabelTransferLawsProof

/-! # Local control implies finiteness of the transferred coefficients -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w'

namespace TransferRows

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {ram ram' : Finset (FinitePlace F)} {I : Type w} {I' : Type w'}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth
local notation "Inf'" => CanonicalInfinitesimalCharacter F J D'.smooth

variable {S' : AdelicSpectrum.{v',w'} D' K' ram' I'} {S : AdelicSpectrum.{v,w} D K ram I}
  {R : TransferRows S' S} {V : Finset (FinitePlace F)} {i : I}

/-- Compare both levels to their union. -/
theorem Coherent.block_eq (hc : R.Coherent) (hV : ram ⊆ V)
    (hi : (S.rep i).UnramifiedOff K V) (ν' : Inf') : R.block ν' i = R.row V ν' i := by
  have h : ∃ W, ram ⊆ W ∧ (S.rep i).UnramifiedOff K W := ⟨V, hV, hi⟩
  rw [block, dite_eq_left h]
  exact (hc _ (h.choose ∪ V) h.choose_spec.1 Finset.subset_union_left i h.choose_spec.2 ν').trans
    (hc V _ hV Finset.subset_union_right i hi ν').symm

private theorem exists_term {α : Type*} {f : α → ℂ} (h : ∑' x, f x ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! hz
  exact h (by simp [hz])

private theorem total_witness (hi : R.total i ≠ 0) :
    ∃ V, ram ⊆ V ∧ ∃ ν' c', R.coeff V ν' c' i ≠ 0 := by
  obtain ⟨ν', hν⟩ := exists_term (f := fun ν' => R.block ν' i) hi
  unfold block at hν
  split at hν
  · next h => exact ⟨h.choose, h.choose_spec.1, ν', exists_term hν⟩
  · exact (hν rfl).elim

private theorem Coherent.witness (hc : R.Coherent) (hV : ram ⊆ V)
    (hu : (S.rep i).UnramifiedOff K V) (hi : R.total i ≠ 0) :
    ∃ ν' c', R.coeff V ν' c' i ≠ 0 := by
  obtain ⟨ν', hν⟩ := exists_term (f := fun ν' => R.block ν' i) hi
  rw [hc.block_eq hV hu] at hν
  exact ⟨ν', exists_term hν⟩

private def restrictType {C H : Type} [Group C] [Group H] [TopologicalSpace C]
    [TopologicalSpace H] (j : H →* C) (hj : Continuous j) (T : CompactTypeData C) :
    CompactTypeData H :=
  ⟨T.dimension, T.representation.comp j, fun v => (T.continuous_apply v).comp hj⟩

private theorem restrict_span {C H X : Type} [Group C] [Group H] [TopologicalSpace C]
    [TopologicalSpace H] [AddCommGroup X] [Module ℂ X] (j : H →* C) (hj : Continuous j)
    (T : CompactTypeData C) (ρ : Representation ℂ C X) :
    T.span ρ ≤ (restrictType j hj T).span (ρ.comp j) := by
  apply iSup_le
  intro f
  let g : (restrictType j hj T).representation.IntertwiningMap (ρ.comp j) :=
    ⟨f.toLinearMap, fun k => LinearMap.ext (Representation.IntertwiningMap.isIntertwining T.representation ρ f (j k))⟩
  exact le_iSup (fun h : (restrictType j hj T).representation.IntertwiningMap (ρ.comp j) =>
    h.toLinearMap.range) g

/-- Restriction of a common pair of types works for all tests of those types. -/
theorem displayed_types (D : AdelicTwist F G) (K : AdelicLevels F G)
    (V : Finset (FinitePlace F)) (T : TestTypes (K.full D)) :
    ∃ U : TestTypes (K.displayed D V), ∀ f : D.Test, T.Contains (K.full D).subtype f.val →
      U.Contains (K.displayed D V).subtype f.val := by
  let j : K.displayed D V →* K.full D := Subgroup.inclusion inf_le_left
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨⟨restrictType j hj T.left, restrictType j hj T.right⟩, fun f hf => ⟨?_, ?_⟩⟩
  · exact restrict_span j hj T.left (TestTypes.leftAction (K.full D).subtype) hf.1
  · exact restrict_span j hj T.right (TestTypes.rightAction (K.full D).subtype) hf.2

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
  {N : AdelicSpectralNorms D} {N' : AdelicSpectralNorms D'} {a : I' → ℂ}

namespace Controls

private theorem match_iff (h : R.Controls N' N a) (hV : ram ⊆ V)
    {ν' : Inf'} {c' : K'.Character V} (hi : R.coeff V ν' c' i ≠ 0) (ν : Inf) (c : K.Character V) :
    R.center.Related ν' ν ∧ SphericalTransfer R.satake c' c ↔
      (S.rep i).HasSphericalLabel K V c ∧ S.infinitesimal i = ν := by
  obtain ⟨hr, he, ⟨d, hd, hd'⟩, _⟩ := h.labels V hV ν' c' i hi
  constructor
  · rintro ⟨hν, hc⟩
    obtain ⟨ψ, hψ, hψν⟩ := hν
    have hu := (R.center.existsUnique_iff ν').mpr ⟨ψ, hψ⟩
    exact ⟨hd'.unique hc ▸ hd, he.trans (hu.unique hr ⟨ψ, hψ, hψν⟩)⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨he.symm ▸ hr, hd.unique hc ▸ hd'⟩

/-- Retaining precisely the two matching labels computes the projected part. -/
theorem projection (h : R.Controls N' N a) (hc : R.Coherent) (hV : ram ⊆ V)
    (ν : Inf) (c : K.Character V) (i : I) : S.part R.total V ν c i =
      ∑' ν', ∑' c', if R.center.Related ν' ν ∧ SphericalTransfer R.satake c' c then
        R.coeff V ν' c' i else 0 := by
  by_cases hi : (S.rep i).HasSphericalLabel K V c ∧ S.infinitesimal i = ν
  · rw [AdelicSpectrum.part, Set.indicator_of_mem
      (show i ∈ {j | (S.rep j).HasSphericalLabel K V c} from hi.1),
      AdelicSpectrum.infinitesimalPart, Set.indicator_of_mem
        (show i ∈ {j | S.infinitesimal j = ν} from hi.2)]
    apply tsum_congr
    intro ν'
    rw [hc.block_eq hV hi.1.1]
    apply tsum_congr
    intro c'
    by_cases he : R.coeff V ν' c' i = 0
    · simp [he]
    exact (ite_eq_left ((h.match_iff hV he ν c).mpr hi)).symm
  have hz : S.part R.total V ν c i = 0 := by
    by_contra hn
    exact hi ⟨(S.part_ne_zero.mp hn).1, (S.part_ne_zero.mp hn).2.1⟩
  have he (ν' : Inf') (c' : K'.Character V) :
      (if R.center.Related ν' ν ∧ SphericalTransfer R.satake c' c then
        R.coeff V ν' c' i else 0) = 0 := by
    by_cases h0 : R.coeff V ν' c' i = 0
    · simp [h0]
    exact ite_eq_right (mt (h.match_iff hV h0 ν c).mp hi)
  simp only [hz, he, tsum_zero]

/-- Bound source labels by (iii), their constituents by (iv), and then use
finite local columns. -/
theorem finite_incidence (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (hV : ram ⊆ V) (ν : Inf) (T : TestTypes (K.displayed D V)) :
    (R.incidence V ν {i | (S.rep i).TraceOnTypes (K.displayed D V).subtype T}).Finite := by
  obtain ⟨L, P, U, hP, hT⟩ := h.displayed_types V hV T
  obtain ⟨r, hr, hb⟩ := h.imaginary_preimage (max 1 (N.imaginarySize ν))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hV' := h.places.trans hV
  have hs := ha.finite_labels V hV' r hr L P hP
  let B (s : Inf' × K'.Character V) := {j | S'.part a V s.1 s.2 j ≠ 0 ∧
    (S'.rep j).TraceOnTypes (K'.displayed D' V).subtype U}
  have hfin (s : Inf' × K'.Character V) : (B s).Finite := ha.finite_at_label V hV' s.1 s.2 U
  have hf := hs.biUnion fun s _ => ((hfin s).biUnion fun j _ => h.finite_column V hV j).image
    (Prod.mk s)
  apply hf.subset
  rintro ⟨⟨ν', c'⟩, i⟩ ⟨he, hi, ht⟩
  obtain ⟨j, hj, hl, hp, hu, hji⟩ := hT ν' c' i hi ht
  have he' : R.dest ν' = ν := he
  have hn := hb ν' ν (he' ▸ (h.labels V hV ν' c' i hi).1) (le_max_right _ _)
  exact Set.mem_iUnion₂.mpr ⟨(ν', c'), ⟨hn, j, hj, hl, hp⟩, i,
    Set.mem_iUnion₂.mpr ⟨j, ⟨hj, hu⟩, hji⟩, rfl⟩

private theorem hermitian_total (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (i : I) (hi : R.total i ≠ 0) : D.IsHermitian (S.infinitesimal i) := by
  obtain ⟨V, hV, ν', c', hk⟩ := total_witness hi
  obtain ⟨hr, he, _, j, hj, _⟩ := h.labels V hV ν' c' i hk
  obtain ⟨_, hj', hz⟩ := S'.part_ne_zero.mp hj
  rw [he]
  exact h.hermitian _ _ hr (hj' ▸ ha.hermitian j hz)

private theorem real_total (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (T : TestTypes D.K) : ∃ b : ℝ, 0 < b ∧ ∀ i, R.total i ≠ 0 →
      (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ b := by
  obtain ⟨T', ht⟩ := h.infinite_types T
  obtain ⟨r, hr, hu⟩ := ha.real_bound T'
  obtain ⟨b, hb, hm⟩ := h.real_image r hr
  refine ⟨b, hb, fun i hi hT => ?_⟩
  obtain ⟨V, hV, ν', c', hk⟩ := total_witness hi
  obtain ⟨hr', he, _⟩ := h.labels V hV ν' c' i hk
  obtain ⟨j, hj, ht'⟩ := ht V hV ν' c' i hk hT
  obtain ⟨_, hj', hz⟩ := S'.part_ne_zero.mp hj
  rw [he]
  exact hm _ _ hr' (hj' ▸ hu j hz ht')

private theorem finite_labels_total (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (hc : R.Coherent) : S.FiniteLabels N R.total := by
  intro V hV b hb L P hP
  obtain ⟨r, hr, hpre⟩ := h.imaginary_preimage b hb
  obtain ⟨L', P', hP', hL⟩ := h.finite_levels V hV L P hP
  have hs := ha.finite_labels V (h.places.trans hV) r hr L' P' hP'
  let B (s : Inf' × K'.Character V) := {t : Inf × K.Character V |
    R.dest s.1 = t.1 ∧ SphericalTransfer R.satake s.2 t.2}
  have hfin (s : Inf' × K'.Character V) : (B s).Finite := by
    apply Set.Subsingleton.finite
    intro t ht u hu
    exact Prod.ext (ht.1.symm.trans hu.1) (ht.2.unique hu.2)
  apply (hs.biUnion fun s _ => hfin s).subset
  rintro ⟨ν, c⟩ ⟨hn, i, hi, hl, hp⟩
  obtain ⟨hsph, hinf, hz⟩ := S.part_ne_zero.mp hi
  obtain ⟨ν', c', hk⟩ := hc.witness hV hsph.1 hz
  obtain ⟨hr', he, ⟨d, hd, hsat⟩, _⟩ := h.labels V hV ν' c' i hk
  obtain ⟨j, hj, hl', hp'⟩ := hL ν' c' i hk hl hp
  have he' : R.dest ν' = ν := he.symm.trans hinf
  have hb' := hpre ν' ν (he' ▸ hr') hn
  exact Set.mem_iUnion₂.mpr ⟨(ν', c'), ⟨hb', j, hj, hl', hp'⟩, he', hd.unique hsph ▸ hsat⟩

private theorem finite_displayed (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (hc : R.Coherent) (hV : ram ⊆ V) (ν : Inf) (T : TestTypes (K.displayed D V)) :
    {i | R.total i ≠ 0 ∧ S.infinitesimal i = ν ∧ (S.rep i).UnramifiedOff K V ∧
      (S.rep i).TraceOnTypes (K.displayed D V).subtype T}.Finite := by
  apply ((h.finite_incidence ha hV ν T).image Prod.snd).subset
  rintro i ⟨hi, he, hu, ht⟩
  obtain ⟨ν', c', hk⟩ := hc.witness hV hu hi
  exact ⟨((ν', c'), i), ⟨(h.labels V hV ν' c' i hk).2.1.symm.trans he, hk, ht⟩, rfl⟩

private theorem finite_at_label_total (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (hc : R.Coherent) : S.FiniteAtLabel R.total := by
  intro V hV ν c T
  apply (h.finite_displayed ha hc hV ν T).subset
  rintro i ⟨hi, ht⟩
  obtain ⟨hs, he, hz⟩ := S.part_ne_zero.mp hi
  exact ⟨hz, he, hs.1, ht⟩

private theorem finite_at_types_total (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (hc : R.Coherent) : S.FiniteAtTypes R.total := by
  intro ν T
  obtain ⟨V, hV, _, hu⟩ := ((eventually_ge_atTop ram).and (adelicTypeLevel.{v} D K T)).exists
  obtain ⟨U, hU⟩ := TransferRows.displayed_types D K V T
  apply (h.finite_displayed ha hc hV ν U).subset
  rintro i ⟨hi, he, ht⟩
  refine ⟨hi, he, hu _ ht, ?_⟩
  obtain ⟨f, hf, hn⟩ := ht
  exact ⟨f, hU f hf, hn⟩

end Controls

end TransferRows

/-- Finiteness of the assembled representation before the convergence argument. -/
theorem adelicTransferBounds : AdelicTransferBoundsStatement.{v,w,v',w'} := by
  intro F _ _ G J _ _ _ _ _ _ D D' K K' ram ram' I I' S' S R N' N a ha h hc
  exact ⟨fun _ hV _ hi => hc.block_eq hV hi, fun _ hV => h.projection hc hV,
    fun _ hV => h.finite_incidence ha hV, h.hermitian_total ha, h.real_total ha,
    h.finite_labels_total ha hc, h.finite_at_label_total ha hc, h.finite_at_types_total ha hc⟩

end Langlands.Stabilization.Spectral
