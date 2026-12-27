import Langlands.Endoscopy.Weighted.ChamberCells
import Langlands.Endoscopy.Weighted.TruncatedClassCount
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Twisted groupoid counts on chamber cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory GroupoidCardinality GMFamily
open scoped Classical
universe x y t u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A finite groupoid with representatives grouped into fibres over `I`. -/
structure PointFibres (I : Type t) where
  C : Type x
  [category : Category.{y} C]
  finite : IsFinite C
  J : I → Type x
  [fintype : ∀ i, Fintype (J i)]
  rep : ∀ i, J i → C
  complete : Function.Bijective fun p : Σ i, J i => toSkeleton (rep p.1 p.2)

namespace PointFibres
attribute [instance] category fintype
variable {I : Type t} (D : PointFibres.{x,y} I)

/-- The cardinality with one unit of weight on each object. -/
def card : ℂ := weightedCard D.finite ⟨fun _ => 1, fun _ => rfl⟩

def mass (i : I) : ℂ := ∑ j : D.J i, (1 : ℂ) / Nat.card (D.rep i j ⟶ D.rep i j)

theorem card_eq_sum [Fintype I] : D.card = ∑ i, D.mass i := by
  unfold card
  rw [weightedCard_eq_sum D.finite _ (fun p : Σ i, D.J i => D.rep p.1 p.2) D.complete,
    Fintype.sum_sigma]
  rfl

end PointFibres

namespace HeightBlock.ChamberCells
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a}
  (A : B.ChamberCells R) (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(a ⊓ Lᗮ))
  {S : Type*} [AddCommGroup S] (i : B.C → S) (χ : AddChar S ℂ) (b : ℂ) (q r : ℕ)
  (ξ : ↥(a ⊓ Lᗮ)) (l : S)

/-- Lattice translates of the parameter landing in the sampled face body. -/
abbrev Hits (c : B.C) (j : A.I c) :=
  Truncation.Hit Γ (B.faceBody R L Q c (A.sample c j)) ξ

/-- Indices surviving the class constraint and the truncation. -/
abbrev Index := Σ c : {c // i c = -l}, Σ j : A.I c.val, A.Hits L Q Γ ξ c.val j

/-- The common mass of the residual groupoid for any hit in this cell. -/
def residual (c : B.C) (j : A.I c) : ℂ := χ (-i c) * (b * (q : ℂ) ^ r * A.mass c j)

variable {L Q Γ i χ b q r ξ l} [DiscreteTopology Γ]

instance hitsFintype (c : B.C) (j : A.I c) : Fintype (A.Hits L Q Γ ξ c j) := by
  letI := Truncation.finite_hit Γ (K := B.faceBody R L Q c (A.sample c j))
    ((Set.finite_range _).isCompact_convexHull ℝ) ξ
  exact Fintype.ofFinite _

theorem sum_residual {P : parabolics R a} (h : B.IntegralBase P L Γ)
    (Q : Finset E) (i : B.C → S) (χ : AddChar S ℂ) (b : ℂ) (q r : ℕ)
    (ξ : ↥(a ⊓ Lᗮ)) (l : S) :
    ∑ p : A.Index L Q Γ i ξ l, A.residual i χ b q r p.1.val p.2.1 =
      ∑ c, if i c = -l then B.truncatedMass R L Q Γ i χ b q r c ξ else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun c => i c = -l) (by simp) _,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_sigma, truncatedMass, A.truncatedFace h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ _ : A.Hits L Q Γ ξ c.val j, A.residual i χ b q r c.val j = _
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  unfold residual Hits
  ring

variable (L Q Γ i χ b q r ξ) [Fintype S]

/-- Character traces evaluated on each twist count a finite groupoid with
specified residual masses over the hit indices. -/
structure TwistedPoints where
  trace : AddChar S ℂ → ℂ
  fibres : ∀ l, PointFibres.{x,y} (A.Index L Q Γ i ξ l)
  count : ∀ l, ∑ ψ : AddChar S ℂ, ψ l * trace ψ = (fibres l).card
  mass : ∀ l p, (fibres l).mass p = A.residual i χ b q r p.1.val p.2.1

variable {A L Q Γ i χ b q r ξ}

theorem TwistedPoints.spectrum {P : parabolics R a} (h : B.IntegralBase P L Γ)
    (D : A.TwistedPoints L Q Γ i χ b q r ξ) :
    ClassSpectrum i (fun c => B.truncatedMass R L Q Γ i χ b q r c ξ) χ (D.trace χ) := by
  refine ⟨D.trace, rfl, fun l => ?_⟩
  rw [D.count, PointFibres.card_eq_sum, ← A.sum_residual h]
  exact Finset.sum_congr rfl fun p _ => D.mass l p

end HeightBlock.ChamberCells
end Langlands.Endoscopy.Weighted
