import Langlands.AlgebraicGeometry.NormalizationMonodromy
import Langlands.AlgebraicGeometry.EquivariantNormalization
import Langlands.AlgebraicGeometry.RadicialStratification
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Specialization of marked monodromy and inertia on normalization strata -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

variable {k : Type u} [Field k] {X A Y N : Scheme.{u}}
  {x : X ⟶ Spec (CommRingCat.of k)} {a : A ⟶ Spec (CommRingCat.of k)}

/-- A family of covers with a group action over the product, a torsor
open and a section in that open above a fixed rational point of the curve.
The order condition concerns only elements admitting a geometric fixed point. -/
structure MarkedCoverFamily (q : Y ⟶ pullback a x) (G : Type v) [Group G] where
  action : G →* Aut (Over.mk q)
  regular : (pullback a x).Opens
  etale : Etale (q ∣_ regular)
  torsor : ∀ (K : Type u) [Field K] [IsAlgClosed K] (c d : Spec (CommRingCat.of K) ⟶ Y),
    c ≫ q = d ≫ q → Set.range (c ≫ q) ⊆ (regular : Set ↥(pullback a x)) →
      ∃! g : G, d = c ≫ (action g).asIso.hom.left
  tame : ∀ g : G, HasGeometricFixedPointIn (action g).asIso.hom.left Set.univ →
    ∃ n : ℕ, 0 < n ∧ g ^ n = 1 ∧ IsUnit (n : k)
  point : Spec (CommRingCat.of k) ⟶ X
  rational : point ≫ x = 𝟙 _
  mark : A ⟶ Y
  section_eq : mark ≫ q ≫ pullback.fst a x = 𝟙 A
  constant : mark ≫ q ≫ pullback.snd a x = a ≫ point
  mem : Set.range (mark ≫ q) ⊆ (regular : Set ↥(pullback a x))

namespace MarkedCoverFamily

variable {q : Y ⟶ pullback a x} {G : Type v} [Group G] (D : MarkedCoverFamily q G)

/-- The same group action viewed over the parameter space. -/
def parameterAction : G →* Aut (Over.mk (q ≫ pullback.fst a x)) :=
  ((Over.map (pullback.fst a x)).mapAut (Over.mk q)).comp D.action

/-- A section upstairs lifting the marked point. -/
def IsLift {p : N ⟶ A} (M : EquivariantNormalizationFamily D.parameterAction p)
    (b : N ⟶ M.family.Z) : Prop :=
  b ≫ M.family.proj = 𝟙 N ∧ b ≫ M.family.toFamily = p ≫ D.mark

end MarkedCoverFamily

/-- In a family over an algebraically closed field, a simultaneous
normalization after a finite radicial change on strata gives a unique lift
of the mark. The pairs on all geometric fibres come from a monotone
function on the frontier poset, with closed lower loci and locally closed
exact loci. -/
def StratifiedMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X A Y N : Scheme.{u})
    (x : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 x]
    [GeometricallyConnected x], StacksIsProjective x →
    ∀ (a : A ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
      (q : Y ⟶ pullback a x) [IsFinite q] [Flat q] [Surjective q]
      (G : Type v) [Group G] [Finite G] (D : MarkedCoverFamily q G)
      (p : N ⟶ A) [LocallyOfFiniteType p] [QuasiCompact p]
      (R : RadicialStratification p) (M : EquivariantNormalizationFamily D.parameterAction p),
      (∃! b : N ⟶ M.family.Z, D.IsLift M b) ∧
      ∀ (b : N ⟶ M.family.Z) (hb : D.IsLift M b),
        ∃ F : R.strata.Index → Subgroup G × Subgroup G, Monotone F ∧
          (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ N),
            fiberMonodromyPair M.family.proj M.action b hb.1 s =
              F (R.strata.label ((s ≫ p) (IsLocalRing.closedPoint K)))) ∧
          ∀ P : Subgroup G × Subgroup G,
            IsClosed {z | F (R.strata.label z) ≤ P} ∧
            IsLocallyClosed {z | F (R.strata.label z) = P}

end Langlands.AlgebraicGeometry
