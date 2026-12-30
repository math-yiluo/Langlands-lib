import Langlands.Stabilization.Descent.NonstandardStableScale
import Langlands.Stabilization.Descent.NonstandardInduction

/-! # Normalizing the least root scale of a nonstandard comparison -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Endoscopy.Weighted
open scoped Local Classical

universe u v w t r a x y b z h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {T : Triple A B}

namespace Presentation

/-- Change only the nonstandard map, keeping the groups, pins, charts,
specialization isomorphisms and Haar coordinates. -/
structure Rescaling (R : Presentation.{d} T V) where
  q : ℚ
  pos : 0 < q
  unit : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q
  globalTriple : Triple A B
  scaled : Scaled T globalTriple q
  triple : ∀ v, Triple (R.P v) (R.Q v)
  place : ∀ v, Scaled (R.D.triple v) (triple v) q
  specialize : ∀ v, ∃ s : Specialization globalTriple (triple v),
    s.first.group = R.C.identify v ∧ s.second.group = R.E.identify v

namespace Rescaling

variable {R : Presentation.{d} T V} (X : R.Rescaling)

def Normalized : Prop :=
  (∀ i, 1 ≤ X.globalTriple.b i) ∧
  (if Nonempty B.datum.I then ∃ i, X.globalTriple.b i = 1 else X.q = 1)

abbrev RowsExist := ∀ v, Data (X.triple v) (R.D.dg v) (R.D.dh v)

def comparison (e : X.RowsExist) : Comparison R.P R.Q :=
  ⟨X.triple, R.D.dg, R.D.dh, e⟩

def rebuild (e : X.RowsExist) (l : (X.comparison e).LocalConditions) :
    Presentation.{d} X.globalTriple V where
  U := R.U
  W := R.W
  P := R.P
  Q := R.Q
  C := R.C
  E := R.E
  D := X.comparison e
  specialize := X.specialize
  localData := l
  source := R.source
  target := R.target

/-- Geometric and transfer inputs on the second group. -/
def Geometric : Prop :=
  ∃ p : Scale.Pairs R.W.system, (∀ i : R.W.system.Inner, R.W.system.StableBelow i.val) ∧
    Scale.Transfers p X.q⁻¹ (inv_ne_zero X.pos.ne') ∧ Scale.Expanded p X.q ∧ R.E.Paired p X.q

end Rescaling
end Presentation

/-- Reduction to the normalized root scale in a fixed pair of chambers.
The auxiliary calculation may be made on the rescaled presentation. -/
def NonstandardNormalizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B)
    (V : Finset (Place F)), GoodPlaces T V → ∀ R : Presentation.{d} T V,
    (∃ X : R.Rescaling, X.Normalized) ∧
    (∀ X Y : R.Rescaling, X.Normalized → Y.Normalized → X.q = Y.q) ∧
    ∀ X : R.Rescaling, GoodPlaces X.globalTriple V ∧ inductionBound X.globalTriple = inductionBound T ∧
      ∀ k m : ℕ, (∀ v, RegularDimensions (R.Q v) k m) → ∀ e : X.RowsExist,
      (∀ v, (R.D.first v).space.kernel = ((X.comparison e).first v).space.kernel) ∧
      (∀ H, FiniteSlices R.D.first H ↔ FiniteSlices (X.comparison e).first H) ∧
      ∃ l : (X.comparison e).LocalConditions, X.Geometric →
        (R.Conclusion ↔ (X.rebuild e l).Conclusion) ∧
        ∀ M : Presentations.{d}, M.Below (inductionBound T) →
          (X.rebuild e l).AuxiliaryData.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
            M → R.Conclusion

end Langlands.Stabilization.Descent.Nonstandard
