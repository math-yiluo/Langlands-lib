import Langlands.Endoscopy.CoTempered.LeviMeasure
import Langlands.Endoscopy.CoTempered.FlagLiftProducts
import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnProof

/-! # Simultaneous comparison of the six flag integrals at imaginary parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Filter _root_.Topology MeasureTheory

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {b : ℕ+} {k : ℕ}

namespace Mixed

/-- Exclusion of the zero set of one entire function that is nonzero
somewhere on the full parameter space. -/
def OffZeros (P : Parameters b k → Prop) : Prop :=
  ∃ d : Parameters b k → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
    ∀ p, d p ≠ 0 → P p

namespace OffZeros
variable {P Q : Parameters b k → Prop}

theorem and (h : OffZeros P) (h' : OffZeros Q) :
    OffZeros (fun p => P p ∧ Q p) := by
  obtain ⟨d,hd,⟨x,hx⟩,he⟩ := h
  obtain ⟨c,hc,⟨y,hy⟩,hf⟩ := h'
  refine ⟨d * c, hd.mul hc, ?_, ?_⟩
  · by_contra! hz
    apply hy
    refine hc.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x) ?_ (Set.mem_univ y)
    filter_upwards [((hd x (Set.mem_univ x)).continuousAt.eventually_ne hx)] with p hp
    exact (mul_eq_zero.mp (hz p)).resolve_left hp
  · intro p hp
    have h := mul_ne_zero_iff.mp hp
    exact ⟨he p h.1, hf p h.2⟩

theorem imp (h : OffZeros P) (f : ∀ p, P p → Q p) : OffZeros Q := by
  obtain ⟨d,hd,hn,he⟩ := h
  exact ⟨d,hd,hn,fun p hp => f p (he p hp)⟩

end OffZeros
end Mixed

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  {A B : Series.{g,r,0} (Parameters b k) K}

namespace Series.IntegralData

/-- Input for one arrow, before passing to the imaginary locus. The
normalization on the same Levi is tested in the convergence chamber. -/
structure Chamber (I : A.IntegralData B) where
  S : Set (LeviParabolic A.D.M)
  source : A.D.toLevi ∈ S
  target : I.change.w.pullback ∈ S
  J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p)
  meromorphic : SameLeviFamily.MeromorphicOn K.toSubgroup S A.mixedRep J
  κ : Parameters b k → ℂ
  entire : AnalyticOnNhd ℂ κ Set.univ
  c : Parameters b k → ℂ
  closed : IsClosed (A.D.M : Set G)
  [meas : MeasurableSpace (WeylQuotient A.D.N I.change.w.pullback.N 1)]
  [borel : BorelSpace (WeylQuotient A.D.N I.change.w.pullback.N 1)]
  μ : Measure (WeylQuotient A.D.N I.change.w.pullback.N 1)
  integral : ∀ᶠ p in 𝓝 I.x, ∀ h : A.χ p ∈ I.Ω,
    (I.J ⟨A.χ p,h⟩).MatchesMeasure μ (I.scalar ⟨_,h⟩) (κ p) (c p) (J p)

namespace Chamber
variable {I : A.IntegralData B} (H : Chamber I)

def value (p : Parameters b k) : WeylValue (A.induced p) (B.induced p) :=
  I.change.value H.J H.κ p

theorem regular : OffZeros (fun p => I.arrow p = (H.value p).op) := by
  let := H.meas
  let := H.borel
  have hc : OffZeros (fun p => I.rational.den p ≠ 0 → I.arrow p = (H.value p).op) :=
    I.weyl_value_of_measure H.J H.κ H.c H.source H.target H.meromorphic H.entire H.closed
      H.μ H.integral
  have hd : OffZeros (fun p => I.rational.den p ≠ 0) :=
    ⟨I.rational.den, I.rational.analytic, ⟨I.x, I.den_ne I.x I.chamber.self_of_nhds⟩, fun _ => id⟩
  exact (hc.and hd).imp fun _ h => h.1 h.2

end Chamber
end Series.IntegralData

namespace Mixed.IntegralDiagram
variable (Y : IntegralDiagram.{g,r} b k K)

structure Chambers where
  a : Y.reorder.Chamber
  b₀ : Y.long.Chamber
  c : Y.bottom.Chamber
  s : Y.sorted.Chamber
  a' : Y.reorder'.Chamber
  b' : Y.long'.Chamber

namespace Chambers
variable {Y} (H : Chambers Y)

def Agrees (p : Parameters b k) : Prop :=
  Y.reorder.arrow p = (H.a.value p).op ∧ Y.long.arrow p = (H.b₀.value p).op ∧
  Y.bottom.arrow p = (H.c.value p).op ∧ Y.sorted.arrow p = (H.s.value p).op ∧
  Y.reorder'.arrow p = (H.a'.value p).op ∧ Y.long'.arrow p = (H.b'.value p).op

theorem regular : OffZeros H.Agrees :=
  H.a.regular.and (H.b₀.regular.and (H.c.regular.and
    (H.s.regular.and (H.a'.regular.and H.b'.regular))))

/-- Agreement of the *data* of the six Weyl values with the values
assigned by one system. The two horizontal labels coincide. -/
structure Coordinates (p : Parameters b k) (V : Type r) [AddCommGroup V] [Module ℂ V] where
  system : FlagLiftProducts.System G V
  g : G
  κ : ℂˣ
  left : system.allowed (Y.P₂.induced p) (Y.P₁.induced p) 1
  lower : system.allowed (Y.P₁.induced p) (Y.P₀.induced p) 1
  base : system.allowed (Y.P₀.induced p) (Y.wP₀.induced p) g
  top : system.allowed (Y.P₂.induced p) ((Y.P₂.translate Y.w₂).induced p) g
  right : system.allowed ((Y.P₂.translate Y.w₂).induced p) (Y.wP₁.induced p) 1
  lower' : system.allowed (Y.wP₁.induced p) (Y.wP₀.induced p) 1
  left_eq : H.a.value p = (system.move left).weyl 1
  lower_eq : H.b₀.value p = (system.move lower).weyl 1
  base_eq : H.c.value p = (system.move base).weyl κ
  top_eq : H.s.value p = (system.move top).weyl κ
  right_eq : H.a'.value p = (system.move right).weyl 1
  lower'_eq : H.b'.value p = (system.move lower').weyl 1

variable {V : Type r} [AddCommGroup V] [Module ℂ V]
  {e : Fin k → ℝ} (M : Y.upper.MatrixFactors e)

/-- The six initial chambers may be disjoint. Their identities extend
independently, and only the exceptional functions are multiplied. -/
theorem imaginary
    (h : OffZeros (fun p => (∀ i, (p i).re = 0) → M.denominator p ≠ 0 →
      Nonempty (H.Coordinates p V))) :
    ∃ d, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧ M.Imaginary (G × ℂˣ) d := by
  obtain ⟨d,hd,hn,hc⟩ := H.regular.and h
  refine ⟨d,hd,hn,?_⟩
  intro p hp he hm
  obtain ⟨⟨a,b₁,c,s,a',b'⟩,h₀⟩ := hc p he
  obtain ⟨L⟩ := h₀ hp hm
  refine ⟨1,1,(L.g,L.κ),Commute.one_right _,L.system.weylSystem,
    ⟨L.left,?_⟩,⟨L.lower,?_⟩,⟨L.base,?_⟩,?_,⟨L.right,?_⟩,⟨L.lower',?_⟩⟩
  · exact a.trans (congrArg WeylValue.op L.left_eq)
  · exact b₁.trans (congrArg WeylValue.op L.lower_eq)
  · exact c.trans (congrArg WeylValue.op L.base_eq)
  · rw [inv_one, one_mul, mul_one]
    exact ⟨L.top, s.trans (congrArg WeylValue.op L.top_eq)⟩
  · exact a'.trans (congrArg WeylValue.op L.right_eq)
  · exact b'.trans (congrArg WeylValue.op L.lower'_eq)

include H in
/-- Equality on the full parameter space away from the matrix
denominators, even at zeros of the auxiliary comparison functions. -/
theorem paths (h : OffZeros (fun p => (∀ i, (p i).re = 0) → M.denominator p ≠ 0 →
      Nonempty (H.Coordinates p V))) (p : Parameters b k) (hp : M.denominator p ≠ 0) :
    (Y.upper.rectangle p).leftPath = (Y.upper.rectangle p).rightPath := by
  obtain ⟨d,hd,hn,hi⟩ := H.imaginary M h
  let R := M.presentation
  obtain ⟨hr, hl, hs, hr', hl'⟩ := R.five
  have hleft := R.bottom.comp (hl.comp hr Y.upper.models.admOne) Y.upper.models.admZero
  have hright := hl'.comp (hr'.comp hs Y.upper.models.admTwo') Y.upper.models.admOne'
  rw [M.denominator_eq] at hp
  have h₀ := left_ne_zero_of_mul hp
  apply hleft.eq_of_imaginary hright
    ((R.entire.mul R.entire).mul (R.entire.mul (poles_entire _)))
    ((R.entire.mul R.entire).mul R.entire) hd hn _
    _ (mul_ne_zero (mul_ne_zero h₀ h₀) hp) (mul_ne_zero (mul_ne_zero h₀ h₀) h₀)
  intro q hq hdq hd₁ _
  exact (Classical.choice (M.products hi q hq hdq (right_ne_zero_of_mul hd₁))).paths
    normalizedProductOn

include H in
theorem punctured (h : OffZeros (fun p => (∀ i, (p i).re = 0) → M.denominator p ≠ 0 →
      Nonempty (H.Coordinates p V))) (J : Y.upper.Images e) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (J.diagram.compact.fiber s).Upper (J.bottom s) := by
  obtain ⟨d,hd,hn,hi⟩ := H.imaginary M h
  exact M.presentation.upper_of_four J normalizedProductOn hd hn (M.products hi)

end Chambers
end Mixed.IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram
