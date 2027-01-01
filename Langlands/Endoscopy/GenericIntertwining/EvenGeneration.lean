import Langlands.Endoscopy.GenericIntertwining.EvenCompactSpan
import Langlands.Endoscopy.GenericIntertwining.EvenBlockDiagonal
import Langlands.Endoscopy.Classical.TitsEvenFullClassificationProof

/-! # Generation for connected and full even orthogonal Levis -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration

open ClassicalTits Even Even.Geometry LocalFactor.PadicAbelian
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints Classical

universe u v
attribute [local instance] SplitBC.padic_charZero
variable {m : ℕ} {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}
  (hr : r ^ 2 = algebraMap F.Carrier K d.val)

theorem even_wing (s : StandardFlag m d) (c : Cuts m)
    (w : {w : F.Carrier // w ^ 2 = d.val}) (hc : chartCuts s = c.finish)
    (ht : turn s r = turn (⟨c, some w⟩ : StandardFlag m d) r)
    (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π) :
    TorusGeneration (frame m d r hr) (level s r)
      (standardParabolic F (⟨c, some w⟩ : StandardFlag m d)).M (unitMap K π) := by
  obtain ⟨e, he⟩ := (Tempered.evenLeviTopologyStatement F m d).2 c w
  apply of_surjective e.toMulEquiv.toMonoidHom e.surjective
  refine blocks (r := c.finish.width) _ F.canonicalTopologicalData.ordUnits
    (compact_kernel F _) π hp ?_ ?_
  · intro k
    exact e.continuous.comp ((continuous_mulSingle k).comp (continuous_scalar _))
  · intro k
    have h := evenAxis_mem F s r hc k
    rw [ht] at h
    exact ⟨_, h, read_even_wing F hr c w he k π⟩

theorem even_block (c : Cuts m) (h : ¬ (c.last = m ∧ IsSquare d.val))
    (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π) :
    let s : StandardFlag m d := ⟨c, none⟩
    TorusGeneration (frame m d r hr) (level s r) (standardParabolic F s).M (unitMap K π) := by
  let s : StandardFlag m d := ⟨c, none⟩
  obtain ⟨e, he⟩ := (Tempered.evenLeviTopologyStatement F m d).1 s (.inl rfl)
  refine residual (r := c.width) F e π hp ?_ (compactSpan.even F (m - c.last) ?_)
  · intro k
    have hc : chartCuts s = c.widen := by simp [chartCuts, s, show ¬ (IsSquare d.val ∧
      c.last = m) from fun z => h z.symm]
    have hm := evenAxis_mem F s r hc k
    have ht : turn s r = Signed.identity _ := by simp [turn, s, Turned]
    rw [ht, Signed.act_identity] at hm
    exact ⟨_, hm, read_even_block F hr c he k π⟩
  · by_cases hl : c.last = m
    · right
      intro z hz
      exact h ⟨hl, z, by rw [← sq, hz]⟩
    · exact .inl (Nat.sub_pos_of_lt (lt_of_le_of_ne (SplitBC.last_le c) hl))

/-- The split plane left after the last cut is treated as one more GL block. -/
theorem even (s : StandardFlag m d) (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π) :
    TorusGeneration (frame m d r hr) (level s r) (standardParabolic F s).M (unitMap K π) := by
  rcases s with ⟨c, _ | w⟩
  · by_cases h : c.last = m ∧ IsSquare d.val
    · obtain ⟨z, hz⟩ := (Geometry.sq_iff hr).mp h.2
      let w : {w : F.Carrier // w ^ 2 = d.val} := ⟨z, (algebraMap F.Carrier K).injective
        (by rw [map_pow, hz, hr])⟩
      rw [← wing_same F c h.1 w]
      refine even_wing F hr ⟨c, none⟩ c w ?_ ?_ π hp
      · simp [chartCuts, h.1, h.2]
      rw [RootChange.turn_of_eq (root_ne_zero hr) (show algebraMap F.Carrier K w.val = r from hz)]
      simp [turn, Turned]
    · exact even_block F hr c h π hp
  · exact even_wing F hr ⟨c, some w⟩ c w (by simp [chartCuts]) rfl π hp

theorem even_uniformizer (s : StandardFlag m d) :
    TorusGeneration (frame m d r hr) (level s r) (standardParabolic F s).M
      (unitMap K (uniformizerUnit F.canonicalTopologicalData)) := by
  apply even
  rw [uniformizerUnit_ord]
  exact zero_lt_one

/-- Inclusion of the connected Levi in the full flag Levi, including the
case of a wing after the last cut. -/
def evenLeviInclusion (s : StandardFlag m d) : (standardParabolic F s).M →* fullM s where
  toFun g := ⟨FullTransport.incl F g.val, by
    change g.val ∈ (standardParabolic F (stableFlag s)).M
    rw [FullTransport.special_levi F s]
    exact g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evenLeviInclusion_continuous (s : StandardFlag m d) :
    Continuous (evenLeviInclusion F s) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_subtype_val

theorem evenLeviInclusion_square (s : StandardFlag m d) (g : fullM s) :
    ∃ x, evenLeviInclusion F s x = g ^ 2 := by
  have hh : g.val * g.val ∈ special m d := by
    by_cases h : g.val ∈ special m d
    · exact (special m d).mul_mem h h
    · exact FullTransport.two_neg F h h
  let y : points m d := ⟨(g.val * g.val).val, hh⟩
  have hy : y ∈ (standardParabolic F s).M := by
    rw [← FullTransport.special_levi F s]
    exact (fullM s).mul_mem g.property g.property
  exact ⟨⟨y, hy⟩, (sq g).symm⟩

/-- Squaring suffices to return to the connected Levi. -/
theorem even_full (s : StandardFlag m d) (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π) :
    TorusGeneration (fullFrame m d r hr) (fullLevel s r) (fullM s) (unitMap K π) := by
  let f := evenLeviInclusion F s
  have h : tests (frame m d r hr) (level s r) (standardParabolic F s).M (unitMap K π) ≤
      (tests (fullFrame m d r hr) (fullLevel s r) (fullM s) (unitMap K π)).comap f := by
    rw [tests, Subgroup.closure_le]
    rintro g (⟨V, hv, hg⟩ | ⟨y, hy, hg⟩)
    · exact compact (V := V.map f) (hv.image (evenLeviInclusion_continuous F s)) ⟨g, hg, rfl⟩
    · exact central (y := y) hy hg
  intro g
  obtain ⟨x, hx⟩ := evenLeviInclusion_square F s g
  obtain ⟨a, ha, hxa⟩ := even F hr s π hp x
  refine ⟨2 * a, mul_ne_zero two_ne_zero ha, ?_⟩
  rw [pow_mul, ← hx, ← map_pow]
  exact h hxa

theorem even_full_uniformizer (s : StandardFlag m d) :
    TorusGeneration (fullFrame m d r hr) (fullLevel s r) (fullM s)
      (unitMap K (uniformizerUnit F.canonicalTopologicalData)) := by
  apply even_full
  rw [uniformizerUnit_ord]
  exact zero_lt_one

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration
