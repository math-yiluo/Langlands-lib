import Langlands.Endoscopy.GlobalPacket.Epsilon
import Langlands.Global.Factors.CuspidalPairCompletedEquationTransfer
import Langlands.Global.Factors.CuspidalPairFunctionalEquationStatement

/-! # The root number from completed GL pair data -/

noncomputable section
open scoped Classical NNReal Topology
namespace Langlands.Endoscopy.GlobalPacket
open NumberField.InfinitePlace Langlands.Global Langlands.Automorphic
open CuspidalPairFunctionalEquation HeckeFunctionalEquation CuspidalPairPoles
open Langlands.LocalFactor.Archimedean
open Filter

universe u q
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c} {m n : ℕ+}

/-- A single additive character for the collection of GL pairs. -/
structure AdditiveData (E : Type u) [Field E] [NumberField E] where
  ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)
  nontrivial : ∃ x : Adeles E, ψ x ≠ 1
  trivial : ∀ x : E, ψ (diagonal E x) = 1
  aR : {v : InfinitePlace E // v.IsReal} → ℝˣ
  aC : {v : InfinitePlace E // v.IsComplex} → ℂˣ
  real : ∀ v, IsRealAdditiveComponent ψ v.val v.property (aR v)
  complex : ∀ v, IsComplexAdditiveComponent ψ v.val v.property (aC v)

/-- Present a given fixed class and its actual contragredient. -/
structure Presentation (x : FixedClass c m) where
  T : CuspidalOperatorRealization E (m.val - 1)
  represents : T.isoClass = x.val
  Td : CuspidalOperatorRealization E (m.val - 1)
  dual : OperatorRealization.IsContragredientOf Td.realization T.realization
  P : CuspidalSpectralPresentation.{u,q} T
  Pd : CuspidalSpectralPresentation.{u,q} Td
  h : HasIrreducibleAdmissibleComponents P
  hd : HasIrreducibleAdmissibleComponents Pd
  dR : {v : InfinitePlace E // v.IsReal} → List RealBlock
  dC : {v : InfinitePlace E // v.IsComplex} → List ComplexCharacterData
  real : ∀ v, OperatorRealization.HasRealPlaceParameter T.realization v (dR v)
  complex : ∀ v, OperatorRealization.HasComplexPlaceParameter T.realization v (dC v)

variable {x : FixedClass c m} {y : FixedClass c n} {A : AdditiveData E}

/-- The localized Rankin–Selberg choices, with the exceptional set on which
finite epsilon factors can differ from one. -/
structure PairData (A : AdditiveData E) (x : FixedClass c m) (y : FixedClass c n) where
  X : Presentation.{u,q} x
  Y : Presentation.{u,q} y
  choice : FinitePairFactorChoice A.ψ X.P Y.P X.Pd Y.Pd X.h Y.h X.hd Y.hd
  S : Finset (FinitePlace E)
  outside : choice.IsUnramifiedOutside S

namespace PairData
variable (B : PairData A x y)

def infinity (w : InfinitePlace E) (t : ℂ) : ℂ :=
  if hw : w.IsReal then
    let v := (⟨w,hw⟩ : {v : InfinitePlace E // v.IsReal})
    (realPairEpsilon (B.X.dR v) (B.Y.dR v) (A.aR v) (NNReal.sqrt ‖(A.aR v : ℝ)‖₊)
      (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr (A.aR v).ne_zero)) t : ℂ)
  else
    let v := (⟨w,not_isReal_iff_isComplex.mp hw⟩ : {v : InfinitePlace E // v.IsComplex})
    (complexPairEpsilon (B.X.dC v) (B.Y.dC v) (A.aC v) ‖(A.aC v : ℂ)‖₊
      (nnnorm_pos.mpr (A.aC v).ne_zero) t : ℂ)

theorem infinity_prod (t : ℂ) :
    (∏ v, B.infinity v t) =
      archimedeanPairEpsilonProduct B.X.dR B.Y.dR B.X.dC B.Y.dC A.aR A.aC t := by
  unfold archimedeanPairEpsilonProduct
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => IsReal v)]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [infinity, dite_eq_left v.property]
  · rw [← (Equiv.subtypeEquivRight (fun w => not_isReal_iff_isComplex (w := w))).symm.prod_comp]
    refine Finset.prod_congr rfl fun v _ => ?_
    change B.infinity v.val t = _
    rw [infinity, dite_eq_right (not_isReal_iff_isComplex.mpr v.property)]

def value (t : ℂ) : Place E → ℂ := Sum.elim (fun w => B.infinity w t)
  (fun w => B.choice.finiteEpsilon w t)

theorem support (t : ℂ) : Function.mulSupport (B.value t) ⊆
    (↑((Finset.univ : Finset (InfinitePlace E)).disjSum B.S) : Set (Place E)) := by
  rintro (v | v) hv
  · simp
  · apply Finset.inr_mem_disjSum.mpr
    by_contra he
    apply hv
    change B.choice.finiteEpsilon v t = 1
    simp [FinitePairFactorChoice.finiteEpsilon, (B.outside v he).2.2]

theorem product (t : ℂ) : (∏ᶠ w, B.value t w) =
    completedPairEpsilonProduct B.choice B.S B.X.dR B.Y.dR B.X.dC B.Y.dC A.aR A.aC t := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (B.support t), Finset.prod_disjSum, mul_comm,
    completedPairEpsilonProduct, ← B.infinity_prod]
  rfl

def completed (t : ℂ) : ℂ :=
  completedPairEpsilonProduct B.choice B.S B.X.dR B.Y.dR B.X.dC B.Y.dC A.aR A.aC t

theorem continuousAt_completed (t : ℂ) : ContinuousAt B.completed t :=
  (analyticAt_and_ne_zero_completedPairEpsilonProduct
    B.choice B.S B.X.dR B.Y.dR B.X.dC B.Y.dC A.aR A.aC t).1.continuousAt

/-- Cancel the completed L-function off the center, before taking the central
value of the epsilon product. The two equations may use different data. -/
theorem reciprocal {x' : FixedClass c m} {y' : FixedClass c n} (B' : PairData A x' y')
    (Λ Λd : ℂ → ℂ)
    (ne : ∀ᶠ t in 𝓝[≠] (1 / 2 : ℂ), Λ t ≠ 0)
    (fe : ∀ᶠ t in codiscrete ℂ, Λ t = B.completed t * Λd (1 - t))
    (fed : ∀ᶠ t in codiscrete ℂ, Λd t = B'.completed t * Λ (1 - t)) :
    B.completed (1 / 2) * B'.completed (1 / 2) = 1 := by
  let a : ℂ := 1 / 2
  have ha : 1 - a = a := by unfold a; ring
  have hc : Tendsto (fun t : ℂ => 1 - t) (𝓝[≠] a) (𝓝 a) := by
    have hid : Tendsto (fun t => t) (𝓝[≠] a) (𝓝 a) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [ha] using (tendsto_const_nhds (x := (1 : ℂ))).sub hid
  have hr : Tendsto (fun t : ℂ => 1 - t) (𝓝[≠] a) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ a at ht
    change 1 - t ≠ a
    exact fun h => ht (sub_right_injective (h.trans ha.symm))
  have he : (fun t => B.completed t * B'.completed (1 - t)) =ᶠ[𝓝[≠] a] fun _ => 1 := by
    filter_upwards [ne, fe.filter_mono (nhdsNE_le_codiscrete a),
      hr.eventually (fed.filter_mono (nhdsNE_le_codiscrete a))] with t ht h h'
    apply mul_right_cancel₀ ht
    change Λd (1 - t) = B'.completed (1 - t) * Λ (1 - (1 - t)) at h'
    rw [sub_sub_cancel] at h'
    rw [one_mul, mul_assoc, ← h', ← h]
  exact tendsto_nhds_unique (((B.continuousAt_completed a).continuousWithinAt.tendsto.mul
    ((B'.continuousAt_completed a).tendsto.comp hc)).congr' he) tendsto_const_nhds

end PairData

namespace PairFactors

/-- An ordered pair of labels is needed if it occurs on two distinct blocks.
Their Arthur lengths need not agree. -/
def Used (s : Blocks c) (x : FixedClass c m) (y : FixedClass c n) : Prop :=
  ∃ i j : s.Index, i ≠ j ∧
    (⟨i.val.m,i.val.label⟩ : Σ r, FixedClass c r) = ⟨m,x⟩ ∧
    (⟨j.val.m,j.val.label⟩ : Σ r, FixedClass c r) = ⟨n,y⟩

theorem used {i j : s.Index} (h : i ≠ j) : Used s i.val.label j.val.label :=
  ⟨i,j,h,rfl,rfl⟩

variable (b : ∀ {m n} (x : FixedClass c m) (y : FixedClass c n),
  Used s x y → PairData.{u,q} A x y)

/-- A value is requested only once per pair of classes, even if several
pairs of Arthur lengths occur. The extension by one is unused on distinct blocks. -/
def ofGL : PairFactors s where
  value w _ _ x y := if h : Used s x y then (b x y h).value (1 / 2) w else 1
  finite i j hij := by
    simp only [dite_eq_left (used hij)]
    exact (Finset.finite_toSet _).subset ((b _ _ (used hij)).support _)

theorem root_ofGL {i j : s.Index} (h : i ≠ j) :
    let B := b _ _ (used h)
    (ofGL b).root i j =
      completedPairEpsilonProduct B.choice B.S B.X.dR B.Y.dR B.X.dC B.Y.dC A.aR A.aC (1 / 2) := by
  simp only [root, ofGL, dite_eq_left (used h)]
  exact (b _ _ (used h)).product _

/-- Sufficient GL hypotheses after identifying the dual completed L-function
with the original one by the permutation of places induced by conjugation. -/
theorem signs_of_equations (Λ : s.Index → s.Index → ℂ → ℂ)
    (swap : ∀ (i j : s.Index) (h : i ≠ j) (w : Place E),
      (b _ _ (used h)).value (1 / 2) w = (b _ _ (used h.symm)).value (1 / 2) w)
    (ne : ∀ i j, i ≠ j → ∀ᶠ t in 𝓝[≠] (1 / 2 : ℂ), Λ i j t ≠ 0)
    (fe : ∀ (i j : s.Index) (h : i ≠ j), ∀ᶠ t in codiscrete ℂ,
      Λ i j t = (b _ _ (used h)).completed t * Λ i j (1 - t)) :
    (ofGL b).Signs := by
  constructor
  · intro i j h
    simp only [root, ofGL, dite_eq_left (used h), dite_eq_left (used h.symm)]
    exact finprod_congr (swap i j h)
  · intro i j h
    rw [sq, root_ofGL b h]
    exact (b _ _ (used h)).reciprocal (b _ _ (used h)) _ _ (ne i j h) (fe i j h) (fe i j h)

end PairFactors
end Langlands.Endoscopy.GlobalPacket
