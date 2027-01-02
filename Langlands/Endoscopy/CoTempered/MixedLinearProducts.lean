import Langlands.Endoscopy.CoTempered.MixedTwoStages
import Langlands.Endoscopy.CoTempered.StarSegmentCuts

/-! # The two GL products used at the mixed endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GeneralLinear PadicField.TopologicalData MixedTwoStages StarLinearSegment
universe u r
namespace MixedLinearProducts

/-- The ordinary binary shape with the specified expression for the total. -/
def shape {a b l : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a + b = l) : BlockShape l where
  length := 2
  size := Fin.cases a (fun _ => b)
  positive := Fin.cases ha (fun _ => hb)
  sum_eq := by simpa [Fin.sum_univ_succ] using e

/-- The upper parabolic in the indicated total degree with the two diagonal
blocks in order and the positive half character. -/
def block {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    {a b l : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a + b = l) :
    letI := T.topology
    Block F.Carrier a b l :=
  letI := T.topology
  let B := shape ha hb e
  { J := B.parabolic F.Carrier
    coord := {
      toFun := fun z => (B.leviProjection F.Carrier z (0 : Fin 2),
        B.leviProjection F.Carrier z (1 : Fin 2))
      map_one' := by simp; rfl
      map_mul' := by intro x y; simp; rfl }
    half := T.parabolicHalfModulus B }

end MixedLinearProducts
open MixedLinearProducts

/-- Split off the high endpoint, and commute the negative segment with
the interior obtained by deleting its lowest member. The given models
may express their ranks in different but equal forms. -/
def MixedLinearProductsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    (∀ (Δ : Segment.{max u r,u} T) (hd : 1 < Δ.length) {l a b : ℕ}
      (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear l F.Carrier))
      (P : SmoothRep.{0,u,max u r} ℂ (GeneralLinear a F.Carrier))
      (Y : SmoothRep.{0,u,max u r} ℂ (GeneralLinear b F.Carrier)),
      Realizes T Δ S → Realizes T (T.singletonSegment Δ.last) P →
      Realizes T (Δ.initial (Δ.length-1) (by omega)) Y →
      letI := T.generalLinearTopologicalGroup l
      ∃ (ha : 0 < a) (hb : 0 < b) (e : a + b = l),
        ∃ i : S.representation.IntertwiningMap
          (Block.product.{r,u} (block T ha hb e) P Y).representation, Function.Injective i) ∧
    ∀ (Γ : Segment.{max u r,u} T) (h : 1 < Γ.length) {a b : ℕ}
      (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear a F.Carrier))
      (Y : SmoothRep.{0,u,max u r} ℂ (GeneralLinear b F.Carrier)),
      Realizes T (Γ.terminal 1 h) S → Realizes T Γ Y →
      letI := T.generalLinearTopologicalGroup (a+b)
      ∃ (ha : 0 < a) (hb : 0 < b),
        Nonempty ((Block.product.{r,u} (block T ha hb rfl) S Y).representation.Equiv
          (Block.product.{r,u} (block T hb ha (Nat.add_comm b a)) Y S).representation)

#check MixedLinearProductsStatement
end Langlands.Endoscopy.CoTempered
