import Langlands.Endoscopy.EllipticSL2.MixedProductExpansion
import Langlands.Endoscopy.EllipticSL2.TraceTests

/-! # What finite transferred tests detect on the elliptic torus -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
open Langlands.Global Langlands.Global.CompletionPadic

namespace Langlands.Endoscopy.EllipticSL2
set_option autoImplicit false

namespace FiniteSheets
variable {p : ℕ} [Fact p.Prime]

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact torus_t2 sl2_locallyCompact

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier
attribute [local instance] LocalFieldTopology.totallyDisconnectedSpace

variable {F : PadicField.{0} p} {d : F.Carrier} [Fact (¬ IsSquare d)] (N : Normalization F d)

theorem Normalization.transfer_eq_of_trace {z w : Torus d} (h : torusTrace z = torusTrace w)
    (f : Source F) : N.transfer f z = N.transfer f w := by
  rcases (torusTrace_eq_iff z w).mp h with rfl | rfl
  · rfl
  · exact N.transfer_inv f _

theorem Normalization.trace_separator (s : Finset F.Carrier) (z : Torus d) :
    ∃ f : Source F, N.transfer f z = 1 ∧
      ∀ w : Torus d, torusTrace w ∈ s → torusTrace w ≠ torusTrace z → N.transfer f w = 0 := by
  classical
  have hc := (s.erase (torusTrace z)).finite_toSet.isClosed
  obtain ⟨U, hU, ho, hz, hd⟩ := exists_compact_clopen (hc.isOpen_compl.mem_nhds
    (show torusTrace z ∈ (↑(s.erase (torusTrace z)) : Set F.Carrier)ᶜ from Finset.notMem_erase _ _))
  let g := traceTest d (Hecke.TestFunction.characteristic ho hU)
  obtain ⟨l, hl⟩ := N.exists_evenSource 0
  have he (w : Torus d) : N.transfer (l g) w = Hecke.TestFunction.characteristic ho hU (torusTrace w) := by
    rw [(hl g).2]
    change (g w + g w⁻¹) / 2 = _
    simp only [g, traceTest_apply, torusTrace_inv]
    ring
  refine ⟨l g, ?_, fun w hw hn => ?_⟩
  · simp [he, hz]
  · have hout : torusTrace w ∉ U := fun hin => hd hin (Finset.mem_erase.mpr ⟨hn, hw⟩)
    simp [he, hout]

end FiniteSheets

namespace RealSheets.ProductRows.Arithmetic.Mixed
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

section Detection
variable {X Z E : Type*} (t : X → Z) (V : E → X → ℂ) (hf : ∀ e, Function.FactorsThrough (V e) t)
  {b b' : X →₀ ℂ}

include hf in
theorem sum_eq_of_mapDomain (hb : b.mapDomain t = b'.mapDomain t) (e : E) :
    Finsupp.linearCombination ℂ (V e) b = Finsupp.linearCombination ℂ (V e) b' := by
  have he := congrArg (Finsupp.linearCombination ℂ (Function.extend t (V e) 0)) hb
  rwa [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
    (hf e).extend_comp] at he

include hf in
theorem mapDomain_eq_of_separation (good : E → Prop)
    (sep : ∀ (s : Finset X) (v : X), ∃ e, V e v = 1 ∧
      (∀ w ∈ s, t w ≠ t v → V e w = 0) ∧ good e)
    (he : ∀ e, good e → Finsupp.linearCombination ℂ (V e) b =
      Finsupp.linearCombination ℂ (V e) b') : b.mapDomain t = b'.mapDomain t := by
  classical
  apply Finsupp.ext
  intro k
  by_cases hk : k ∈ Set.range t
  · obtain ⟨v, rfl⟩ := hk
    obtain ⟨e, hv, hw, hg⟩ := sep (b.support ∪ b'.support) v
    have aux (m : X →₀ ℂ) (hm : m.support ⊆ b.support ∪ b'.support) :
        Finsupp.linearCombination ℂ (V e) m = m.mapDomain t (t v) := by
      rw [Finsupp.linearCombination_apply, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hs => ?_
      by_cases h : t w = t v
      · rw [h, Finsupp.single_eq_same, hf e h, hv, smul_eq_mul, mul_one]
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), hw w (hm hs) h, smul_zero]
    rw [← aux b Finset.subset_union_left, ← aux b' Finset.subset_union_right, he e hg]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hk, Finsupp.mapDomain_of_notMem_range _ _ hk]

end Detection

variable {K : Type} [Field K] [NumberField K] {d : K} {S : Finset (FinitePlace K)}
  {W : Set (Coordinates S)}

def finiteTrace (w : LocalRow d W) : Scalars S := fun v => torusTrace (w.val v)

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))] (N : Choices d S)

theorem finiteTransfer_factorsThrough (f : GroupTests S) :
    Function.FactorsThrough (fun w : LocalRow d W => finiteValue (finiteTransfer N f) w.val)
      finiteTrace := by
  intro z w h
  exact Finset.prod_congr rfl fun v _ =>
    (N v).transfer_eq_of_trace (z := z.val v) (w := w.val v) (congrFun h v) (f v)

theorem isolate_finiteTrace (s : Finset (LocalRow d W)) (w : LocalRow d W) :
    ∃ f : GroupTests S, finiteValue (finiteTransfer N f) w.val = 1 ∧
      ∀ z ∈ s, finiteTrace z ≠ finiteTrace w → finiteValue (finiteTransfer N f) z.val = 0 := by
  classical
  choose f hf hz using fun v : S => (N v).trace_separator (s.image fun z => finiteTrace z v) (w.val v)
  refine ⟨f, Finset.prod_eq_one (fun v _ => hf v), fun z h hn => ?_⟩
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ v) (hz v (z.val v) (Finset.mem_image_of_mem _ h) hv)

def transferredMass (c : LocalRow d W →₀ ℂ) (f : GroupTests S) : ℂ :=
  mass c (finiteTransfer N f)

theorem transferredMass_eq_iff {c c' : LocalRow d W →₀ ℂ} :
    transferredMass N c = transferredMass N c' ↔ c.mapDomain finiteTrace = c'.mapDomain finiteTrace := by
  let V := fun f (w : LocalRow d W) => finiteValue (finiteTransfer N f) w.val
  constructor
  · intro h
    refine mapDomain_eq_of_separation finiteTrace V (finiteTransfer_factorsThrough N) (fun _ => True)
      (fun s w => ?_) (fun f _ => congrFun h f)
    obtain ⟨f, hf, hz⟩ := isolate_finiteTrace N s w
    exact ⟨f, hf, hz, trivial⟩
  · intro h
    exact funext (sum_eq_of_mapDomain finiteTrace V (finiteTransfer_factorsThrough N) h)

end RealSheets.ProductRows.Arithmetic.Mixed
end Langlands.Endoscopy.EllipticSL2
