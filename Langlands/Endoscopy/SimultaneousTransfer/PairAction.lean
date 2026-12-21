import Langlands.Endoscopy.SimultaneousTransfer.LeviMatching
import Langlands.Endoscopy.SimultaneousTransfer.TransitionRows

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace LeviMatching

variable {F : Type u} [Field F] {G M H K J V : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}
  {N : NormData α θ} {n : NormData β σ} {D : Source α} {R : Source β}
  {S : Stable E} {T : Stable B} (L : LeviCoordinates α β) (W : AuxiliaryLevi E B)
  (A : Factors N D S) (a : Factors n R T)

variable (C : Transition T T) (I : ChartIso σ σ) (g : rationalPoints G)
  (k : Equiv.Perm (rationalPoints M))

/-- The normalizer carries the first matching pair to the second over
paired lifts on the endoscopic side. -/
def Moves (x y : n.Pairs B) : Prop :=
  I.paired B B x.val.1 y.val.1 ∧ k x.val.2 = y.val.2

/-- Compatibility with an automorphism of a Levi pair, in the convention
that the image of the source point is obtained by conjugating by `g` on the left. -/
structure PairAction : Prop where
  normalizes : ∀ x, L.chart.j (k x) = (rationalTwist α).conj g⁻¹ (L.chart.j x)
  common : ∀ p q, I.paired B B p q → q ∈ W.commonRows N n → p ∈ W.commonRows N n
  locus : ∀ p q, I.paired B B p q → q ∈ W.commonRows N n →
    ∀ x, x ∈ n.locus B p ↔ k x ∈ n.locus B q
  relative : ∀ x y, Moves I k (n := n) (B := B) x y → ∀ r z, Moves I k r z →
    a.relative.relative y z = C.weight x.val.1.val y.val.1.val *
      (C.weight r.val.1.val z.val.1.val)⁻¹ * a.relative.relative x r
  anchor : (∃ x y, Moves I k (n := n) (B := B) x y) →
    ∃ x y, Moves I k x y ∧ a.Δ y = C.weight x.val.1.val y.val.1.val * (D.ω g)⁻¹ * a.Δ x

variable {L W A a C I g k}

namespace PairAction

private theorem cancelRatio (w v x y u : ℂˣ) :
    w * v⁻¹ * (x * y⁻¹) = w * u * x * (v * u * y)⁻¹ := by
  rw [mul_inv, mul_inv]
  symm
  calc
    _ = w * v⁻¹ * (x * y⁻¹) * (u * u⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, mul_one]

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] [LocallyOfFiniteType H.X.hom] in
theorem factor (h : PairAction L W (N := N) (D := D) a C I g k) {x y : n.Pairs B}
    (xy : Moves I k x y) :
    a.Δ y = C.weight x.val.1.val y.val.1.val * (D.ω g)⁻¹ * a.Δ x := by
  obtain ⟨r, z, rz, eq⟩ := h.anchor ⟨x, y, xy⟩
  have e := h.relative x y xy r z rz
  rw [← a.ratio, ← a.ratio, eq] at e
  apply mul_right_cancel (b := (C.weight r.val.1.val z.val.1.val * (D.ω g)⁻¹ * a.Δ r)⁻¹)
  exact e.trans (cancelRatio _ _ _ _ _)

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
private theorem conjLaw (δ : Regular φ) (t x : rationalPoints G) :
    N.extend E A.Δ δ ((rationalTwist α).conj t x) = (D.ω t : ℂ) * N.extend E A.Δ δ x := by
  have diagonal : geometricConjugate φ (E.includeCenter 1 * δ.val) δ.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  simpa only [map_one, inv_one, Units.val_one, one_mul] using A.law δ δ 1 diagonal t x

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
private theorem onLevi (h : PairAction L W (N := N) (D := D) a C I g k)
    (compat : Compatible L W A a) {p q : W.up.regular} (pq : I.paired B B p.val q.val)
    {x : rationalPoints M} (hx : x ∈ n.locus B p.val) (hy : k x ∈ n.locus B q.val)
    (hx' : L.chart.j x ∈ N.locus E (W.up.ambient p))
    (hy' : L.chart.j (k x) ∈ N.locus E (W.up.ambient q)) :
    N.extend E A.Δ (W.up.ambient q) (L.chart.j x) =
      (C.weight p.val.val q.val.val : ℂ) * N.extend E A.Δ (W.up.ambient p) (L.chart.j x) := by
  let u : n.Pairs B := ⟨(p.val, x), hx⟩
  let v : n.Pairs B := ⟨(q.val, k x), hy⟩
  let u' : N.Pairs E := ⟨(W.up.ambient p, L.chart.j x), hx'⟩
  let v' : N.Pairs E := ⟨(W.up.ambient q, L.chart.j (k x)), hy'⟩
  have e : A.Δ v' = C.weight p.val.val q.val.val * (D.ω g)⁻¹ * A.Δ u' := by
    rw [← compat.agree (p := u) (q := u') ⟨rfl, rfl⟩,
      ← compat.agree (p := v) (q := v') ⟨rfl, rfl⟩]
    exact h.factor (x := u) (y := v) ⟨pq, rfl⟩
  have eq : N.extend E A.Δ (W.up.ambient q) (L.chart.j (k x)) =
      (C.weight p.val.val q.val.val : ℂ) * ((D.ω g)⁻¹ : ℂˣ).val *
      N.extend E A.Δ (W.up.ambient p) (L.chart.j x) := by
    unfold NormData.extend
    rw [dite_eq_left hy', dite_eq_left hx']
    exact congrArg Units.val e
  rw [h.normalizes, conjLaw, map_inv] at eq
  apply mul_left_cancel₀ (Units.ne_zero ((D.ω g)⁻¹))
  exact eq.trans (by ring)

variable [CharZero F]

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
/-- Orbit descent and the character law promote the identity on the
Levi to an identity at the same source point in the two ambient rows. -/
theorem ambient (h : PairAction L W (N := N) (D := D) a C I g k)
    (compat : Compatible L W A a) (unique : NormClassStatement.{u})
    (descent : LeviClassDescentStatement.{u}) {p q : W.up.regular}
    (pq : I.paired B B p.val q.val)
    (hp : p.val ∈ n.rows B) (hp' : W.up.ambient p ∈ N.rows E)
    (hq : q.val ∈ n.rows B) (hq' : W.up.ambient q ∈ N.rows E) (y : rationalPoints G) :
    N.extend E A.Δ (W.up.ambient q) y =
      (C.weight p.val.val q.val.val : ℂ) * N.extend E A.Δ (W.up.ambient p) y := by
  have first := compat.classes unique descent p hp hp'
  have second := compat.classes unique descent q hq hq'
  have move := h.locus _ _ pq ⟨hq, q.property, hq'⟩
  have orbit (x : rationalPoints M) (hx : x ∈ n.locus B p.val)
      (t : rationalPoints G) (eq : (rationalTwist α).conj t (L.chart.j x) = y) :
      N.extend E A.Δ (W.up.ambient q) y =
        (C.weight p.val.val q.val.val : ℂ) * N.extend E A.Δ (W.up.ambient p) y := by
    have hy := (move x).mp hx
    rw [← eq, conjLaw, conjLaw, h.onLevi compat pq hx hy (first.image x hx) (second.image _ hy)]
    ring
  by_cases hy : y ∈ N.locus E (W.up.ambient p)
  · obtain ⟨x, hx, t, _, eq⟩ := first.covers _ hy
    exact orbit x hx t eq
  by_cases hz : y ∈ N.locus E (W.up.ambient q)
  · obtain ⟨z, hZ, t, _, eq⟩ := second.covers _ hz
    obtain ⟨x, rfl⟩ := k.surjective z
    rw [h.normalizes, ← TwistedSpace.conj_mul] at eq
    exact orbit x ((move x).mpr hZ) _ eq
  simp only [NormData.extend, dite_eq_right hy, dite_eq_right hz, mul_zero]

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] [CharZero F] in
private theorem nonzero (δ : Regular φ) (x : rationalPoints G) :
    N.extend E A.Δ δ x ≠ 0 ↔ x ∈ N.locus E δ := by
  by_cases hx : x ∈ N.locus E δ
  · rw [NormData.extend, dite_eq_left hx]
    exact iff_of_true (Units.ne_zero _) hx
  rw [NormData.extend, dite_eq_right hx]
  exact iff_of_false (not_not.mpr rfl) hx

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
theorem coeff (h : PairAction L W (N := N) (D := D) a C I g k)
    (compat : Compatible L W A a) (unique : NormClassStatement.{u})
    (descent : LeviClassDescentStatement.{u}) {p q : W.up.regular}
    (pq : I.paired B B p.val q.val)
    (hp : p.val ∈ n.rows B) (hp' : W.up.ambient p ∈ N.rows E)
    (hq : q.val ∈ n.rows B) (hq' : W.up.ambient q ∈ N.rows E)
    (U : N.Representatives E (W.up.ambient p)) (V' : N.Representatives E (W.up.ambient q)) :
    A.coeff (W.up.ambient q) (NormData.consistent V') =
      (C.weight p.val.val q.val.val : ℂ) • A.coeff (W.up.ambient p) (NormData.consistent U) := by
  have eq := h.ambient compat unique descent pq hp hp' hq hq'
  have same : N.locus E (W.up.ambient p) = N.locus E (W.up.ambient q) := by
    ext y
    rw [← nonzero (A := A), ← nonzero (A := A) (W.up.ambient q), eq y]
    simp only [ne_eq, mul_eq_zero, Units.ne_zero, false_or]
  unfold Factors.coeff
  rw [NormData.consistent_eq U V' same, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, smul_eq_mul, eq]
  congr 1
  ring

variable (d : D.Converges) (s : S.Converges) (m : R.Converges) (t : T.Converges)
  (P : ∀ δ : N.rows E, N.Representatives E δ.val)
  (Q : ∀ δ : n.rows B, n.Representatives B δ.val)

/-- Comparison for the composite of stable restriction and a pair automorphism. -/
theorem restricts (h : PairAction L W (N := N) (D := D) a C I g k)
    (compat : Compatible L W A a) (r : SourceRestriction L D R)
    (coh : D.Coherent) (cohT : T.Coherent) (tor : T.TorusMeasures)
    (unique : NormClassStatement.{u}) (descent : LeviClassDescentStatement.{u})
    (full : LeviCentralizerStatement.{u}) (disc : DiscriminantConjugacyStatement.{u})
    (law : OrbitalCharacterStatement.{u,u}) (lc : StableLocalStatement.{u})
    (dense : CommonDensityStatement.{u}) (density : TransitionDensityStatement.{u})
    (c : (D.tests d).Q →ₗ[ℂ] (R.tests m).Q) (b : (S.tests s).Q →ₗ[ℂ] (T.tests t).Q)
    (cs : ∀ (p : L.regular) x, (R.tests m).eval p.val (c x) = (D.tests d).eval (L.ambient p) x)
    (bs : ∀ (p : W.up.regular) x,
      (T.tests t).eval p.val (b x) = (S.tests s).eval (W.up.ambient p) x)
    (e : (T.tests t).Q ≃ₗ[ℂ] (T.tests t).Q)
    (ev : ∀ p q, I.paired B B p q → ∀ x,
      (T.tests t).eval q (e x) = (C.weight p.val q.val : ℂ) * (T.tests t).eval p x) :
    (A.rows d s P).Restricts (a.matching m t Q) c (e.toLinearMap.comp b) := by
  let U := interior {q | ∃ p, I.paired B B p q}
  have du : Dense U := (density K V K V σ ψ σ ψ B B I).2
  let Z := W.commonRows N n ∩ U
  refine ⟨{q | q.val ∈ Z}, ?_, ?_⟩
  · intro x y he
    have hd := dense G M H K J V α β θ φ σ ψ E B W N n D.reductive R.reductive
      D.finiteOrder R.finiteOrder
    exact Stable.eq_of_dense t lc cohT tor (hd.inter_of_isOpen_right du isOpen_interior)
      fun q hq => he ⟨q, hq.1.1⟩ hq
  · intro ε hε
    change ε.val ∈ Z at hε
    have sub : U ⊆ {z | ∃ p, I.paired B B p z} := interior_subset
    obtain ⟨u, hu⟩ := sub hε.2
    obtain ⟨hp, rp, hp'⟩ := h.common _ _ hu hε.1
    obtain ⟨hq, rq, hq'⟩ := hε.1
    let p : W.up.regular := ⟨u, rp⟩
    let q : W.up.regular := ⟨ε.val, rq⟩
    let δ : N.rows E := ⟨W.up.ambient p, hp'⟩
    let δq : N.rows E := ⟨W.up.ambient q, hq'⟩
    have wt := h.coeff compat unique descent (p := p) (q := q) hu hp hp' hq hq' (P δ) (P δq)
    obtain ⟨w, hw, eq⟩ := compat.sourceRow d m r coh unique descent full disc law c cs q hq hq'
      (NormData.consistent (P δq)) (Q ε)
    rw [wt, Finsupp.support_smul_eq (Units.ne_zero _)] at hw
    rw [wt, map_smul] at eq
    refine ⟨δ, (C.weight u.val ε.val.val : ℂ), w, ?_, hw, eq⟩
    intro x
    exact (ev u ε.val hu (b x)).trans (congrArg (fun z => (C.weight u.val ε.val.val : ℂ) * z)
      (bs p x))

end PairAction
end LeviMatching
end Langlands.Endoscopy.SimultaneousTransfer
