import Langlands.Stabilization.Descent.DescentBoundary
import Langlands.Stabilization.Descent.DescentReverse
import Langlands.Stabilization.TwistedElliptic.GeometricCharacter

/-! # Exactness at the three-factor quotient from the representative formulas -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic DescentDiagonal DescentInclusion DescentFirst
  DescentSquare

universe u v

namespace DescentDiagram

variable {B₁ B₂ B₃ Q U : Type u} [CommGroup B₁] [CommGroup B₂] [CommGroup B₃]
  [CommGroup Q] [CommGroup U] [TopologicalSpace B₁] [TopologicalSpace B₂]
  [TopologicalSpace B₃] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (R : DescentDiagram B₁ B₂ B₃) {X : Type v}

/-- Local paths for each pair and local lifts for each representative,
with a common reduction to the relative group. -/
def LocalFormulas (a : B₁ →ₜ* Q) (b : B₂ →ₜ* Q) (c : B₃ →ₜ* Q)
    (triple : X → B₁ × B₂ × B₃) (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (V : Type u) :
    Prop :=
  ∃ (M : V → DescentSquare.{u}) (K : ∀ v, Subgroup (M v).target.H0)
    (P : ∀ v, (M v).Ambient) (E : CoeffComplex Γ)
    (diag : E.H0 →* Adeles M K) (reduce : Adeles M K →* Q),
    (∀ t, reduce (diag t) = 1) ∧
    (∀ i, Via M reduce (fun v => (M v).U)
      (fun v t => (M v).q1.onH0 ((M v).left12.onH0 t))
      (fun v t => (M v).q2.onH0 ((M v).inc.onH0 t)) (a (R.l12 i)) (b (R.r12 i))) ∧
    (∀ j, Via M reduce (fun v => (M v).V)
      (fun v t => (M v).q1.onH0 ((M v).left13.onH0 t))
      (fun v t => (M v).q3.onH0 ((M v).incSharp.onH0 t)) (a (R.l13 j)) (c (R.r13 j))) ∧
    (∀ k, Via M reduce (fun v => (M v).X)
      (fun v t => (M v).q2.onH0 t)
      (fun v t => (M v).q3.onH0 ((M v).sharp.onH0 t)) (b (R.l23 k)) (c (R.r23 k))) ∧
    ∀ r, ∃ (d₁ d₂ d₃ : Adeles M K) (g : E.H0),
      a (triple r).1 = reduce d₁ ∧ b (triple r).2.1 = reduce d₂ ∧
        c (triple r).2.2 = reduce d₃ ∧ Components M P d₁ d₂ d₃ (diag g)

/-- Both descended maps, the exactness assertion, and the image and
open mapping statements needed to descend a continuous character. -/
def ExactDescent (a : B₁ →ₜ* Q) (b : B₂ →ₜ* Q) (c : B₃ →ₜ* Q)
    (cls : X → U) (triple : X → B₁ × B₂ × B₃) : Prop :=
  ∃! m : (U →* R.Infinity) × (R.Infinity →ₜ* Q),
    (∀ r, m.1 (cls r) = R.project (triple r)) ∧
    (∀ x, m.2 (R.project x) = combine a b c x) ∧
    m.1.range = m.2.toMonoidHom.ker ∧
    m.2.toMonoidHom.range = imageGroup a b c ∧
    (∀ [SigmaCompactSpace (B₁ × B₂ × B₃)] [T2Space Q] [BaireSpace Q],
      IsOpen (imageGroup a b c : Set Q) → IsOpenMap m.2)

end DescentDiagram

open DescentDiagram

local instance {Γ S H : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group H]
    [MulDistribMulAction Γ S] [MulDistribMulAction Γ H] {E : CoeffComplex Γ}
    [Subsingleton E.A] {P : DescentCover E S H} {V : Type u} (A : DescentAdelic P V) :
    CommGroup A.Q₂ := inferInstance

/-- Conditional form of the construction in VII.7.6 and the image lemma
of VII.7.7, starting from representatives and the maps on the three factors. -/
def DescentExactStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I H S : Type u) [Group I] [Group H]
    [Group S] [MulDistribMulAction (Gal F) I] [MulDistribMulAction (Gal F) H]
    [MulDistribMulAction (Gal F) S] (D : DescentInclusion (Gal F) I H)
    (π : Geom G →* I) (e : TorusPoints T →* Points G)
    (E : CoeffComplex (Gal F)) [Subsingleton E.A] (P : DescentCover E S H)
    (V : Type u) (A : DescentAdelic P V) (L : V → Place e)
    (K : ∀ v, Set (A.place v).H) (W : V → Type u) [∀ v, CommGroup (W v)]
    (κ : ∀ v, K v → W v) (U Q : Type u) [CommGroup U] [CommGroup Q]
    (C : A.Representatives.{u,v} U (Adelic.First T) (∀ v, W v))
    (compact : C.X → ∀ v, K v) (R : DescentDiagram (Adelic.First T) A.Q₂ (∀ v, W v))
    [TopologicalSpace (Adelic.First T)] [TopologicalSpace A.Q₂] [∀ v, TopologicalSpace (W v)]
    [TopologicalSpace Q] [IsTopologicalGroup (Adelic.First T)] [IsTopologicalGroup A.Q₂]
    [∀ v, IsTopologicalGroup (W v)] [IsTopologicalGroup Q]
    (a : Adelic.First T →ₜ* Q) (b : A.Q₂ →ₜ* Q) (c : (∀ v, W v) →ₜ* Q),
    (∀ r s, C.cls r = C.cls s → Relation.EqvGen (C.Change R) r s) →
    (∀ r s, ∃ t, C.cls t = C.cls r * C.cls s ∧ C.first t = C.first r * C.first s ∧
      C.third t = C.third r * C.third s ∧ (C.lifts r).Product (C.lifts s) (C.lifts t)) →
    R.LocalFormulas a b c C.triple (Gal F) V →
    (∀ (σ : Gal F) x, π (σ • x) = σ • π x) → (Subgroup.center I).comap π ≤ Subgroup.center (Geom G) →
    Function.Injective e → (∀ (σ : Gal F) x, e (σ • x) = σ • e x) →
    DescentDiagonal.center G ≤ Subgroup.center (Points G) →
    DescentDiagonal.center G ≤ (Adelic.diagonal T.toGrp).range.map e →
    Function.Injective (fun t v => (L v).restrict t) →
    (∀ r v, C.third r v = κ v (compact r v)) →
    (∀ q, combine a b c q = 1 →
      ∃ (k : ∀ v, K v) (r : C.X), (∀ v, κ v (k v) = q.2.2 v) ∧ compact r = k ∧
        DescentReverse.Lifts D π e L (fun v => (k v).val) (C.lifts r) (C.first r) q.1 q.2.1) →
    R.ExactDescent a b c C.cls C.triple

end Langlands.Stabilization.Descent
