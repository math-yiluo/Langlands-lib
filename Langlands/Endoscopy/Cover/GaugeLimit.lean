import Langlands.Endoscopy.Cover.GenuineCorrespondence
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # The signed cover as the limit of the pushouts by Tits cocycles -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped CategoryTheory.MonObj

universe u v w z

/-- The group of compatible tuples with the topology induced from the product. -/
def gaugeLimit {I : Type v} {G : I → Type z} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (f : ∀ i j, G i ≃ₜ* G j) : Subgroup ((i : I) → G i) where
  carrier := {x | ∀ i j, f i j (x i) = x j}
  one_mem' i j := map_one (f i j)
  mul_mem' {x y} hx hy i j := by simp only [Pi.mul_apply, map_mul, hx i j, hy i j]
  inv_mem' {x} hx i j := by simp only [Pi.inv_apply, map_inv, hx i j]

variable (F K E : Type u) [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  [Algebra K E] [IsScalarTower F K E] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The dual of base extension on cocharacters, from the absolute to the
finite splitting field coordinates. -/
def restrictDual : AnalyticDual (torusAction F E T) →* AnalyticDual (torusAction F K T) where
  toFun a := (AnalyticDual.character _).symm <|
    (AnalyticDual.character _ a).comp (cocharacterLattice.towerExtension F K E T).toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

namespace CoverDatum

variable {F K T} [IsGalois F K] {R : Type v} [Finite R] {D : CoverDatum F K T R}
  (P : D.TitsSystem)

/-- Absolute inflations of the finite cocycles, and their evaluation characters
of the torus pseudo-fundamental group in cocharacter coordinates. -/
structure TitsSystem.AbsolutePushouts where
  t : D.Gauge → TwoCocycle (torusAction F E T)
  inflation : ∀ p s r, restrictDual F K E T (lCocycle (t p) (s, r)) =
    lCocycle (P.cocycle p) (s.restrictNormal K, r.restrictNormal K)
  sign : D.Gauge → PontryaginDual (TwoCocycle (torusAction F E T)) →ₜ* rootsOfUnity 2 ℂ
  evaluation : ∀ p, Represents _ (sign p) (t p)

variable {E P} {W : Type w} [Group W] [TopologicalSpace W] [TopologicalSpace F]
  (π : W →ₜ* (E ≃ₐ[F] E))
  (M : ordinaryCocycles (torusAction F E T) π →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
  (hM : IsOrdinaryTorusLLC (torusAction F E T) π M)
  (hd : BoundedCochainLifting (torusAction F E T) π)
  (A : P.AbsolutePushouts E)

namespace TitsSystem.AbsolutePushouts

/-- The pushout in a single gauge. -/
abbrev groupAt (p : D.Gauge) :=
  FinitePushout (universalTorusExtension _ π M hM hd) (universalTorusCentral _ π M hM hd) (A.sign p)

/-- The canonical map from the pseudo-universal cover. -/
abbrev fromUniversal (p : D.Gauge) :=
  toFinitePushout (universalTorusExtension _ π M hM hd) (universalTorusCentral _ π M hM hd) (A.sign p)

/-- The transition from `p` to `r` is defined by evaluation at the inflated
cochain `s_{r/p}`. -/
def IsGaugeTransition (p r : D.Gauge)
    (f : A.groupAt π M hM hd p ≃ₜ* A.groupAt π M hM hd r) : Prop :=
  let X := torusExtension _ π M hM hd (A.sign p)
  let Y := torusExtension _ π M hM hd (A.sign r)
  (∀ ε, f (X.inl ε) = Y.inl ε) ∧ (∀ x, Y.rightHom (f x) = X.rightHom x) ∧
  ∃ b : BoundedPairs (torusAction F E T) π,
    negativeDifferential _ π b = A.t r / A.t p ∧
    (∀ w, restrictDual F K E T ((BoundedPairs.rep _ π b).val.2 w) =
      D.gaugeChange r p ((π w).restrictNormal K)) ∧
    ∀ u : UniversalTorusCover _ π M hM, ∃ ε : rootsOfUnity 2 ℂ,
      (ε : ℂˣ) = Circle.toUnits (u.val.2 b) ∧
      f (A.fromUniversal π M hM hd p u) = Y.inl ε * A.fromUniversal π M hM hd r u

variable [TopologicalSpace K] (q : W →ₜ* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ)

/-- A comparison in each gauge preserves the extension maps and identifies
evaluation of χ-data on the two sides by the same parameter. -/
def IsComparison (p : D.Gauge) (e : A.groupAt π M hM hd p ≃ₜ* D.DoubleCover) : Prop :=
  let X := torusExtension _ π M hM hd (A.sign p)
  (∀ ε, e (X.inl ε) = D.inl ε) ∧ (∀ x, D.projection (e x) = X.rightHom x) ∧
  ∀ χ, D.IsChi χ → D.IsContinuous χ → ∀ θ, D.HasChiCharacter χ θ →
    ∀ C : D.WeilChoice q, ∀ b : BoundedPairs (torusAction F E T) π,
      negativeDifferential _ π b = A.t p →
      ∃ z : ordinaryCocycles (torusAction F E T) π,
        (∀ w, restrictDual F K E T ((BoundedPairs.rep _ π b).val.2 w * z.val w) =
          C.chiParameter art p χ w) ∧
        ∀ u : UniversalTorusCover _ π M hM,
          θ.val (e (A.fromUniversal π M hM hd p u)) = Circle.toUnits (u.val.2 b) * M z u.val.1

/-- Uniqueness in each gauge and the topological inverse limit of the system. -/
def ComparisonAt : Prop :=
  (∀ p, ∃! e, A.IsComparison π M hM hd q art p e) ∧
  ∃ f : ∀ p r, A.groupAt π M hM hd p ≃ₜ* A.groupAt π M hM hd r,
    (∀ p r, A.IsGaugeTransition π M hM hd p r (f p r)) ∧
    (∀ p x, f p p x = x) ∧ (∀ p r s x, f r s (f p r x) = f p s x) ∧
    ∃ e : ↥(gaugeLimit f) ≃ₜ* D.DoubleCover, ∀ p g,
      A.IsComparison π M hM hd q art p g → ∀ x, e x = g (x.val p)

end TitsSystem.AbsolutePushouts

end CoverDatum

/-- Proposition 2.8.1 in absolute torus coordinates with finite Galois gauges. -/
def GaugeLimitStatement : Prop :=
  ∀ (F K E : Type u) [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    [Field E] [Algebra F E] [IsSepClosure F E] [Algebra K E] [IsScalarTower F K E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
    (_ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (R : Type v) [Finite R] (D : CoverDatum F K T R) (P : D.TitsSystem),
    Nonempty (P.AbsolutePushouts E) ∧
    ∀ (A : P.AbsolutePushouts E) (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (π : W →ₜ* (E ≃ₐ[F] E)) (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
      (_ : ∀ w, (π w).restrictNormal K = q w)
      (art : Subgroup W → W → Kˣ) (_ : D.IsArtinFamily q art)
      (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (_ : IsOrdinaryTorusLLC (torusAction F K T) q L) (_ : D.IsInductionCompatible q art L)
      (M : ordinaryCocycles (torusAction F E T) π →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (hM : IsOrdinaryTorusLLC (torusAction F E T) π M)
      (_ : ∀ z z', (∀ w, restrictDual F K E T (z'.val w) = z.val w) → M z' = L z)
      (hd : BoundedCochainLifting (torusAction F E T) π), A.ComparisonAt π M hM hd q art

end Langlands.Endoscopy.Cover
