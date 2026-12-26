import Langlands.Stabilization.Spectral.AdelicTransferRealization
import Langlands.Stabilization.Spectral.AdelicTransferBoundsProof
import Langlands.Stabilization.Spectral.AdelicTransferTraceProof
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Summing local transfer identities in infinitesimal fibres -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w'

namespace TransferRows

private theorem finite_regroup {X Y Z : Type*} (s : Set X) (Q : Y → Prop)
    (t : X → Y → Z → ℂ)
    (h : {p : (X × Y) × Z | p.1.1 ∈ s ∧ t p.1.1 p.1.2 p.2 ≠ 0}.Finite) :
    (∑' i, ∑' x, ∑' y, if x ∈ s ∧ Q y then t x y i else 0) =
      ∑' x : s, ∑' y, if Q y then ∑' i, t x.val y i else 0 := by
  let u (p : X × Y) (i : Z) := if p.1 ∈ s ∧ Q p.2 then t p.1 p.2 i else 0
  have hu : Summable (Function.uncurry u) := by
    apply summable_of_hasFiniteSupport
    apply h.subset
    rintro ⟨⟨x, y⟩, i⟩ hi
    change (if x ∈ s ∧ Q y then t x y i else 0) ≠ 0 at hi
    split at hi
    · next hx => exact ⟨hx.1, hi⟩
    · exact (hi rfl).elim
  calc
    _ = ∑' i, ∑' p, u p i := by
      apply tsum_congr
      intro i
      exact (hu.prod_symm.prod_factor i).tsum_prod.symm
    _ = ∑' p, ∑' i, u p i := hu.tsum_comm
    _ = ∑' x, ∑' y, ∑' i, u (x, y) i := hu.prod.tsum_prod
    _ = _ := by
      rw [tsum_subtype s (fun x => ∑' y, if Q y then ∑' i, t x y i else 0)]
      apply tsum_congr
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        apply tsum_congr
        intro y
        by_cases hy : Q y <;> simp [u, hx, hy]
      · simp [u, hx]

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {ram ram' : Finset (FinitePlace F)} {I : Type w} {I' : Type w'}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth
local notation "Inf'" => CanonicalInfinitesimalCharacter F J D'.smooth

variable {S' : AdelicSpectrum.{v',w'} D' K' ram' I'} {S : AdelicSpectrum.{v,w} D K ram I}
  {R : TransferRows S' S} {V : Finset (FinitePlace F)}
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
  {N : AdelicSpectralNorms D} {N' : AdelicSpectralNorms D'} {a : I' → ℂ}
  {A : D'.Stability} {M : TransferTests D K S' A} {f : D.Test} {g : D'.Test}

namespace Controls

private theorem coefficient_on_test (h : R.Controls N' N a) (hc : R.Coherent)
    (hV : ram ⊆ V) (hf : IsUnitOff K.L V f.val) (ν : Inf) (B : Set I) (Q : K'.Character V → Prop)
    (hQ : ∀ ν' c' i, R.coeff V ν' c' i ≠ 0 → (i ∈ B ↔ Q c')) (i : I) :
    B.indicator (S.infinitesimalPart R.total ν) i * (S.rep i).character f =
      ∑' ν', ∑' c', if ν' ∈ R.dest ⁻¹' {ν} ∧ Q c' then
        R.coeff V ν' c' i * (S.rep i).character f else 0 := by
  by_cases hn : (S.rep i).character f = 0
  · simp [hn]
  have hop : (S.rep i).integrated f ≠ 0 := by
    intro hz
    have h0 : (S.rep i).integrated f = (0 : ℂ) • (S.rep i).integrated f := by rwa [zero_smul]
    exact hn (((S.rep i).character_of_integrated_smul h0).trans (zero_mul _))
  have hu := (S.rep i).unramified_of_integrated_ne_zero hf hop
  have htag (ν' : Inf') (c' : K'.Character V) (hi : R.coeff V ν' c' i ≠ 0) :
      ν' ∈ R.dest ⁻¹' {ν} ∧ Q c' ↔ i ∈ B ∧ S.infinitesimal i = ν := by
    change R.dest ν' = ν ∧ Q c' ↔ _
    rw [(h.labels V hV ν' c' i hi).2.1, hQ ν' c' i hi, and_comm]
  by_cases hi : i ∈ B ∧ S.infinitesimal i = ν
  · rw [Set.indicator_of_mem hi.1, AdelicSpectrum.infinitesimalPart,
        Set.indicator_of_mem (show i ∈ {j | S.infinitesimal j = ν} from hi.2), total,
        ← tsum_mul_right]
    apply tsum_congr
    intro ν'
    rw [hc.block_eq hV hu, row, ← tsum_mul_right]
    apply tsum_congr
    intro c'
    by_cases hz : R.coeff V ν' c' i = 0
    · simp [hz]
    exact (ite_eq_left ((htag ν' c' hz).mpr hi)).symm
  have hz : B.indicator (S.infinitesimalPart R.total ν) i = 0 := by
    by_contra hne
    obtain ⟨hb, hv⟩ := Set.indicator_apply_ne_zero.mp hne
    exact hi ⟨hb, (S.infinitesimalPart_ne_zero.mp hv).1⟩
  have he (ν' : Inf') (c' : K'.Character V) : (if ν' ∈ R.dest ⁻¹' {ν} ∧ Q c' then
      R.coeff V ν' c' i * (S.rep i).character f else 0) = 0 := by
    by_cases h0 : R.coeff V ν' c' i = 0
    · simp [h0]
    exact ite_eq_right (mt (htag ν' c' h0).mp hi)
  simp only [hz, zero_mul, he, tsum_zero]

private theorem selected_sum (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a)
    (hc : R.Coherent) (hV : ram ⊆ V) (hf : IsUnitOff K.L V f.val)
    (hm : ∀ ν' c', (∑' i, R.coeff V ν' c' i * (S.rep i).character f) =
      S'.trace (S'.part a V ν' c') g)
    (ν : Inf) (B : Set I) (Q : K'.Character V → Prop)
    (hQ : ∀ ν' c' i, R.coeff V ν' c' i ≠ 0 → (i ∈ B ↔ Q c')) :
    (∑' i, B.indicator (S.infinitesimalPart R.total ν) i * (S.rep i).character f) =
      ∑' ν' : R.dest ⁻¹' {ν}, ∑' c', if Q c' then S'.trace (S'.part a V ν'.val c') g else 0 := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  obtain ⟨U, hU⟩ := TransferRows.displayed_types D K V T
  let t (ν' : Inf') (c' : K'.Character V) (i : I) := R.coeff V ν' c' i * (S.rep i).character f
  have hfin : {p : (Inf' × K'.Character V) × I | p.1.1 ∈ R.dest ⁻¹' {ν} ∧
      t p.1.1 p.1.2 p.2 ≠ 0}.Finite := by
    apply (h.finite_incidence ha hV ν U).subset
    rintro p ⟨hp, hn⟩
    obtain ⟨hi, hne⟩ := mul_ne_zero_iff.mp hn
    exact ⟨hp, hi, f, hU f ht, hne⟩
  refine (tsum_congr (h.coefficient_on_test hc hV hf ν B Q hQ)).trans ?_
  rw [finite_regroup _ Q t hfin]
  apply tsum_congr
  intro ν'
  apply tsum_congr
  intro c'
  simp only [t, hm]

/-- The individual local comparisons give both kinds of projected trace identities. -/
theorem trace_at_match (h : R.Controls N' N a) (ha : S'.IsSemiFinite N' a) (hc : R.Coherent)
    (hV : ram ⊆ V) (hfg : M.IsMatch V f g)
    (hm : ∀ ν' c', (∑' i, R.coeff V ν' c' i * (S.rep i).character f) =
      S'.trace (S'.part a V ν' c') g) (ν : Inf) :
    S.traceAt R.total ν f = (∑' ν' : R.dest ⁻¹' {ν}, S'.traceAt a ν'.val g) ∧
    ∀ c : K.Character V, S.trace (S.part R.total V ν c) f =
      ∑' ν' : R.dest ⁻¹' {ν}, ∑' c' : K'.Character V,
        if SphericalTransfer R.satake c' c then S'.trace (S'.part a V ν'.val c') g else 0 := by
  constructor
  · have he := h.selected_sum ha hc hV hfg.1 hm ν Set.univ (fun _ => True)
      (fun _ _ _ _ => iff_of_true (Set.mem_univ _) trivial)
    simp only [Set.indicator_univ, ↓reduceIte] at he
    refine he.trans (tsum_congr fun ν' => ?_)
    have hu := (adelicUnitSum S' N' a ha g).2 V (h.places.trans hV) hfg.2.1
    exact (hu.2.1 ν'.val).2.tsum_eq
  · intro c
    rw [S.trace_part]
    refine h.selected_sum ha hc hV hfg.1 hm ν {i | (S.rep i).HasSphericalLabel K V c}
      (fun c' => SphericalTransfer R.satake c' c) ?_
    intro ν' c' i hi
    obtain ⟨d, hd, ht⟩ := (h.labels V hV ν' c' i hi).2.2.1
    change (S.rep i).HasSphericalLabel K V c ↔ _
    exact ⟨fun hs => hd.unique hs ▸ ht, fun hs => ht.unique hs ▸ hd⟩

end Controls

end TransferRows

/-- Transfer of the stable semi-finite trace, including its projected trace formulas. -/
theorem adelicTransferRealization : AdelicTransferRealizationStatement.{v,w,v',w'} := by
  intro F _ _ G J _ _ _ _ _ _ D D' K K' ram ram' I I' S' S A M R N' N a ha h hc hm
  have hp := fun V hV f g (hfg : M.IsMatch V f g) =>
    h.trace_at_match ha.1 hc hV hfg (hm V hV f g hfg)
  have hs (f : D.Test) : HasSum (fun ν => S.traceAt R.total ν f) (M.transfer a f) := by
    have hx := adelicTransferTrace M N' a ha f
    obtain ⟨V, hV, g, hfg⟩ := ((eventually_ge_atTop ram).and hx.1).exists
    obtain ⟨T', ht'⟩ := (adelicTestTypes D' K').2.1 g
    have ha' := (ha.1.absolute T' g ht').of_norm.hasSum.tsum_fiberwise R.dest
    have he := funext fun ν => (hp V hV f g hfg ν).1
    rw [he, hx.2.2.2 g hfg.adelic]
    exact ha'
  obtain ⟨_, _, _, hh, hr, hl, hf, ht⟩ := adelicTransferBounds R N' N a ha.1 h hc
  exact ⟨⟨hh, hr, hl, hf, ht, fun _ f _ => (hs f).summable.norm⟩,
    funext fun f => (hs f).tsum_eq, hp⟩

end Langlands.Stabilization.Spectral
