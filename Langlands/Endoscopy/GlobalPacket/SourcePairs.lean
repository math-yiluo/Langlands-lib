import Langlands.Endoscopy.GlobalPacket.PairData
import Langlands.Endoscopy.GlobalPacket.Convention
import Langlands.Endoscopy.GlobalPacket.Unitary
import Langlands.Global.AdelicFunctoriality.Trace

/-! # Completed pair inputs for the adjoint sign -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology NumberField
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global AdelicFunctoriality CuspidalPairFunctionalEquation CuspidalPairPoles
open Langlands.Automorphic Langlands.LocalFactor.Archimedean Filter
open PairFactors

universe u f q
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s t : Blocks c} {m n : ℕ+} {A : AdditiveData E}

/-- Both the original and the dual Euler products continue to the same function.
The dual identification is an analytic input, independent of any packet. -/
structure PairData.Reflection {x : FixedClass c m} {y : FixedClass c n}
    (B : PairData A x y) where
  dR : {v : InfinitePlace E // v.IsReal} → List RealBlock
  dR' : {v : InfinitePlace E // v.IsReal} → List RealBlock
  dC : {v : InfinitePlace E // v.IsComplex} → List ComplexCharacterData
  dC' : {v : InfinitePlace E // v.IsComplex} → List ComplexCharacterData
  real : ∀ v, OperatorRealization.HasRealPlaceParameter B.X.Td.realization v (dR v)
  real' : ∀ v, OperatorRealization.HasRealPlaceParameter B.Y.Td.realization v (dR' v)
  complex : ∀ v, OperatorRealization.HasComplexPlaceParameter B.X.Td.realization v (dC v)
  complex' : ∀ v, OperatorRealization.HasComplexPlaceParameter B.Y.Td.realization v (dC' v)
  Λ : ℂ → ℂ
  meromorphic : Meromorphic Λ
  ne : ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), Λ z ≠ 0
  original : (FinitePairLChoice.ofFactorChoice B.choice).IsCompletedLFunction
    (archimedeanPairProduct B.X.dR B.Y.dR B.X.dC B.Y.dC) Λ
  dualChoice : FinitePairLChoice B.X.Pd B.Y.Pd B.X.hd B.Y.hd
  dual : dualChoice.IsCompletedLFunction (archimedeanPairProduct dR dR' dC dC') Λ
  equation : B.choice.CompletedEquationHolds B.S
    (archimedeanPairProduct B.X.dR B.Y.dR B.X.dC B.Y.dC)
    (archimedeanPairProduct dR dR' dC dC')
    (archimedeanPairEpsilonProduct B.X.dR B.Y.dR B.X.dC B.Y.dC A.aR A.aC)

theorem PairData.Reflection.square {x : FixedClass c m} {y : FixedClass c n}
    {B : PairData A x y} (h : B.Reflection) : B.completed (1 / 2) ^ 2 = 1 := by
  have fe := completedEquation_of_certifiedChoices
    (FinitePairLChoice.ofFactorChoice B.choice) h.dualChoice B.choice B.S
    B.X.dR B.Y.dR h.dR h.dR' B.X.dC B.Y.dC h.dC h.dC' A.aR A.aC
    h.meromorphic h.meromorphic h.original h.dual h.equation
  rw [sq]
  exact B.reciprocal B h.Λ h.Λ h.ne fe fe

/-- Use the actual arithmetic pullback on the second GL label. The support test
is made on the original indices, before changing the second argument. -/
structure SourcePairs (A : AdditiveData E) (s : Blocks c) where
  second : ∀ {n : ℕ+}, FixedClass c n → FixedClass c n
  pull : ∀ {n : ℕ+} (y : FixedClass c n), (second y).val = y.val.arithmeticComap c
  pair : ∀ {m n : ℕ+} (x : FixedClass c m) (y : FixedClass c n),
    Used s x y → PairData.{u,q} A x (second y)

namespace SourcePairs
variable (B : SourcePairs A s)

theorem second_dual (hc : c.trans c = RingEquiv.refl E) (y : FixedClass c n) :
    (B.second y).val.IsContragredientOf y.val := by
  have h := (B.second y).property.2
  rw [B.pull, ← CuspidalOperatorRealization.IsoClass.arithmeticComap_trans, hc,
    CuspidalOperatorRealization.IsoClass.arithmeticComap_refl] at h
  rw [B.pull]
  exact h

/-- On the ordinary side no label changes. -/
def ordinary {s : Blocks (RingEquiv.refl E)}
    (b : ∀ {m n} (x : FixedClass (RingEquiv.refl E) m) (y : FixedClass (RingEquiv.refl E) n),
      Used s x y → PairData.{u,q} A x y) : SourcePairs.{u,q} A s where
  second y := y
  pull y := (CuspidalOperatorRealization.IsoClass.arithmeticComap_refl y.val).symm
  pair := b

def factors : PairFactors s where
  value w _ _ x y := if h : Used s x y then (B.pair x y h).value (1 / 2) w else 1
  finite i j hij := by
    simp only [dite_eq_left (used hij)]
    exact (Finset.finite_toSet _).subset ((B.pair _ _ (used hij)).support _)

theorem ordinary_factors {s : Blocks (RingEquiv.refl E)}
    (b : ∀ {m n} (x : FixedClass (RingEquiv.refl E) m) (y : FixedClass (RingEquiv.refl E) n),
      Used s x y → PairData.{u,q} A x y) : (ordinary b).factors = ofGL b := rfl

theorem root {i j : s.Index} (h : i ≠ j) :
    B.factors.root i j = (B.pair _ _ (used h)).completed (1 / 2) := by
  simp only [PairFactors.root, factors, dite_eq_left (used h)]
  exact (B.pair _ _ (used h)).product _

def places (c : E ≃+* E) : Place E ≃ Place E :=
  Equiv.sumCongr (infinitePlaceEquiv c) (finitePlaceEquiv c)

/-- Interchange after simultaneous transport, including the additive data. -/
structure Laws : Prop where
  interchange : ∀ (i j : s.Index) (h : i ≠ j) (w : Place E),
    (B.pair _ _ (used h)).value (1 / 2) w =
      (B.pair _ _ (used h.symm)).value (1 / 2) (places c w)
  reflection : ∀ (i j : s.Index) (h : i ≠ j), Nonempty (B.pair _ _ (used h)).Reflection

/-- At either kind of split place the two factors together give both
orientations of the mixed pair at the chosen place. -/
theorem split (law : B.Laws) {i j : s.Index} (h : i ≠ j) (w : Place E)
    (hw : places c w ≠ w) :
    (∏ u ∈ ({w, places c w} : Finset (Place E)), B.factors.value u i.val.label j.val.label) =
      (B.pair _ _ (used h)).value (1 / 2) w * (B.pair _ _ (used h.symm)).value (1 / 2) w := by
  rw [Finset.prod_insert (by simpa using hw.symm), Finset.prod_singleton]
  simp only [factors, dite_eq_left (used h)]
  rw [law.interchange j i h.symm w]

theorem signs (law : B.Laws) : B.factors.Signs := by
  constructor
  · intro i j h
    unfold PairFactors.root
    rw [← finprod_comp_equiv (places c) (f := fun w => B.factors.value w j.val.label i.val.label)]
    apply finprod_congr
    intro w
    simpa only [factors, dite_eq_left (used h), dite_eq_left (used h.symm)] using
      law.interchange i j h w
  · intro i j h
    rw [B.root h]
    exact (law.reflection i j h).some.square

/-- Local transport to a simultaneous dual matching suffices for the global
comparison in `Matching.selected`, `Matching.selectedSp` and `Matching.selectedEven`. -/
theorem matched (law : B.Laws) (C : SourcePairs A t) (M : Matching s t)
    (transport : ∀ i j : s.Index, i ≠ j → ∀ w,
      B.factors.value w i.val.label j.val.label =
        C.factors.value (places c w) (M.index i).val.label (M.index j).val.label)
    (i j : s.Index) (h : i ≠ j) :
    B.factors.root i j * C.factors.root (M.index i) (M.index j) = 1 := by
  have he : B.factors.root i j = C.factors.root (M.index i) (M.index j) := by
    unfold PairFactors.root
    rw [← finprod_comp_equiv (places c) (f := fun w =>
      C.factors.value w (M.index i).val.label (M.index j).val.label)]
    exact finprod_congr (transport i j h)
  rw [← he, ← sq, (B.signs law).square i j h]

end SourcePairs

namespace Unitary.Datum
variable {F : Type f} [Field F] [NumberField F] [Algebra F E] (d : Datum F E)

omit [CompactSpace (AdeleQuotient E)] in
theorem conj_sq : d.conj.toRingEquiv.trans d.conj.toRingEquiv = RingEquiv.refl E := by
  let : Algebra.IsQuadraticExtension F E := ⟨d.quadratic⟩
  have h := pow_card_eq_one' (x := d.conj)
  rw [IsGalois.card_aut_eq_finrank, d.quadratic, sq] at h
  exact congrArg AlgEquiv.toRingEquiv h

/-- The base character and its pullback are the ones used for the adjoint
and completed pair factors respectively. -/
structure Traced (A₀ : AdditiveData F) (A : AdditiveData E) : Prop where
  trace : ∀ a : Adeles E, A.ψ a = A₀.ψ (adeleTrace a)
  invariant : ∀ a : Adeles E, adeleTrace (K := F) (adeleEquiv d.conj.toRingEquiv a) = adeleTrace a

omit [CompactSpace (AdeleQuotient E)] in
theorem Traced.conjugate {d : Datum F E} {A₀ : AdditiveData F} (h : d.Traced A₀ A)
    (a : Adeles E) : A.ψ (adeleEquiv d.conj.toRingEquiv a) = A.ψ a := by
  rw [h.trace, h.invariant, ← h.trace]

omit [CompactSpace (AdeleQuotient E)] in
/-- The opposite slots of the embedding twist cancel in the mixed tensor. -/
theorem cancel_twist (a : IdeleClasses E) :
    d.χ a * (HeckeCharacter.comap d.conj.toRingEquiv d.χ) a = 1 := by
  rw [d.dual]
  exact mul_inv_cancel _

omit [CompactSpace (AdeleQuotient E)] in
theorem infinite_opposite (w : InfinitePlace E)
    (x : (InfiniteCompletion E (infinitePlaceEquiv d.conj.toRingEquiv w))ˣ) :
    d.χ.infiniteComponent w
      (Units.mapEquiv (infiniteCompletionEquiv d.conj.toRingEquiv w).toMulEquiv x) =
      (d.χ.infiniteComponent (infinitePlaceEquiv d.conj.toRingEquiv w) x)⁻¹ := by
  rw [← HeckeCharacter.comap_infiniteComponent, d.dual, HeckeCharacter.infiniteComponent_inv]
  rfl

theorem split_pair {s : Blocks d.conj.toRingEquiv} (B : SourcePairs A s) (law : B.Laws)
    {i j : s.Index} (h : i ≠ j) {p : FinitePlace F} {w : FinitePlace E} (hw : d.Split p w) :
    (∏ u ∈ ({w, finitePlaceEquiv d.conj.toRingEquiv w} : Finset (FinitePlace E)),
      B.factors.value (.inr u) i.val.label j.val.label) =
      (B.pair _ _ (used h)).value (1 / 2) (.inr w) *
      (B.pair _ _ (used h.symm)).value (1 / 2) (.inr w) := by
  have ne : SourcePairs.places d.conj.toRingEquiv (.inr w) ≠ .inr w :=
    fun e => hw.2.2 (Sum.inr.inj e)
  have e := B.split law h (.inr w) ne
  rw [Finset.prod_insert (by simpa using ne.symm), Finset.prod_singleton] at e
  rw [Finset.prod_insert (by simpa using hw.2.2.symm), Finset.prod_singleton]
  exact e

end Unitary.Datum
end Langlands.Endoscopy.GlobalPacket
