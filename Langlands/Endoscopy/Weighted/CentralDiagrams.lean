import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Rational.CenterSplitComponent
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.Endoscopy.Weighted.InducedRegular

/-! # Central translation in the torus coordinates of a matching diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  {θ : G ≅ G} {θ' : H ≅ H}

/-- A Borel pair with an origin in its twisted normalizer, in a chart
with twist `θ`. The intended origin comes from a pinning. -/
structure DiagramSide (θ : G ≅ G) where
  B : GroupScheme (Spec (CommRingCat.of K))
  T : CommGroupScheme (Spec (CommRingCat.of K))
  i : B ⟶ G
  j : T.toGrp ⟶ G
  pair : IsBorelPair i j
  e : rationalPoints G
  fixed : ∃ (b : B ≅ B) (t : T.toGrp ≅ T.toGrp),
    i ≫ (adjointAt θ e).hom = b.hom ≫ i ∧ j ≫ (adjointAt θ e).hom = t.hom ≫ j

/-- Every point of the torus coset preserves the same Borel pair. -/
theorem DiagramSide.fixed_at (S : DiagramSide θ) (p : rationalPoints S.T.toGrp) :
    let y := rationalPoints.map S.j p * S.e
    ∃ (b : S.B ≅ S.B) (t : S.T.toGrp ≅ S.T.toGrp),
      S.i ≫ (adjointAt θ y).hom = b.hom ≫ S.i ∧ S.j ≫ (adjointAt θ y).hom = t.hom ≫ S.j := by
  obtain ⟨b, t, hb, ht⟩ := S.fixed
  obtain ⟨f, hf⟩ := S.pair.2.2
  have hp : rationalPoints.map S.j p = rationalPoints.map S.i (rationalPoints.map f p) := by
    rw [← hf, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    rfl
  have hy : (adjointAt θ (rationalPoints.map S.j p * S.e)).hom =
      (adjointAt θ S.e).hom ≫ (G.innerIso (rationalPoints.map S.j p)).hom := by
    rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, Category.assoc]
  refine ⟨b ≪≫ S.B.innerIso (rationalPoints.map f p),
    t ≪≫ Langlands.GroupScheme.innerIso S.T.toGrp p, ?_, ?_⟩
  · rw [hy, ← Category.assoc, hb, hp, Iso.trans_hom, Category.assoc, Category.assoc,
      innerIso_hom_comp]
    rfl
  · rw [hy, ← Category.assoc, ht, Iso.trans_hom, Category.assoc, Category.assoc,
      innerIso_hom_comp]
    rfl

/-- The torus homomorphism and the two pairs in MW I.1.10. -/
structure DiagramCoordinates (θ : G ≅ G) (θ' : H ≅ H) where
  src : DiagramSide θ
  tgt : DiagramSide θ'
  ξ : src.T.toGrp ⟶ tgt.T.toGrp

namespace DiagramCoordinates

variable (D : DiagramCoordinates θ θ') {z : rationalPoints G} {w : rationalPoints H}

/-- The torus equation for points in fixed geometric charts. -/
def Pair (δ : rationalPoints H) (y₀ : rationalPoints G) : Prop :=
  ∃ t, y₀ = rationalPoints.map D.src.j t * D.src.e ∧
    δ = rationalPoints.map (D.ξ ≫ D.tgt.j) t * D.tgt.e

/-- Two multipliers arise from one source torus point. -/
def Matches (z : rationalPoints G) (w : rationalPoints H) : Prop :=
  ∃ a, rationalPoints.map D.src.j a = z ∧ rationalPoints.map (D.ξ ≫ D.tgt.j) a = w

theorem pair_mul_iff (h : D.Matches z w) (δ : rationalPoints H) (y₀ : rationalPoints G) :
    D.Pair (w * δ) (z * y₀) ↔ D.Pair δ y₀ := by
  obtain ⟨a, rfl, rfl⟩ := h
  constructor
  · rintro ⟨t, ht, ht'⟩
    exact ⟨a⁻¹ * t, by rw [map_mul, map_inv, mul_assoc, ← ht, inv_mul_cancel_left],
      by rw [map_mul, map_inv, mul_assoc, ← ht', inv_mul_cancel_left]⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨a * t, by rw [map_mul, mul_assoc], by rw [map_mul, mul_assoc]⟩

/-- The scheme-theoretic center acts trivially on the twisted adjoint automorphism. -/
theorem adjointAt_mul (θ : G ≅ G) (hz : z ∈ schemeCenterPoints G) (p : rationalPoints G) :
    adjointAt θ (z * p) = adjointAt θ p := by
  have hi : (G.innerIso z).hom = 𝟙 G := by
    refine hom_ext_points fun T x => ?_
    have hc : Commute (G.constantPoint z T) x := hz T (Over.homMk T.hom (by simp)) x
    rw [G.comp_innerIso_hom, hc.eq, mul_inv_cancel_right, Grp.id_hom_hom, Category.comp_id]
  apply Iso.ext
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, G.innerIso_mul_hom, hi, Category.comp_id]

theorem semisimple_mul_iff (θ : G ≅ G) (hz : z ∈ schemeCenterPoints G) (p : rationalPoints G) :
    TwistedSemisimple θ (z * p) ↔ TwistedSemisimple θ p := by
  unfold TwistedSemisimple
  rw [adjointAt_mul θ hz]

private theorem regular_congr {p q : rationalPoints G} (h : adjointAt θ p = adjointAt θ q)
    (m : RegularModel θ p) : Nonempty (RegularModel θ q) := by
  refine ⟨{ semisimple := ?_, Z := m.Z, i := m.i, represents := ?_,
            commutative := m.commutative, torus := m.torus }⟩
  · unfold TwistedSemisimple
    rw [← h]
    exact m.semisimple
  · rw [← h]
    exact m.represents

/-- Use the very same smooth affine centralizer, its commutativity, and
its neutral torus on the two sides of a central shift. -/
theorem regular_mul_iff (θ : G ≅ G) (hz : z ∈ schemeCenterPoints G) (p : rationalPoints G) :
    Nonempty (RegularModel θ (z * p)) ↔ Nonempty (RegularModel θ p) :=
  ⟨fun ⟨m⟩ => regular_congr (adjointAt_mul θ hz p) m,
    fun ⟨m⟩ => regular_congr (adjointAt_mul θ hz p).symm m⟩

variable {L : Type*} (F : L → DiagramCoordinates θ θ')

/-- Strong regularity of the corresponding geometric class. The family
is to cover all geometric pairs, including classes without rational points. -/
def RegularImage (δ : rationalPoints H) : Prop :=
  (∃ y₀ d, (F d).Pair δ y₀) ∧ ∀ y₀ d, (F d).Pair δ y₀ → Nonempty (RegularModel θ y₀)

theorem regularImage_mul (h : ∀ d, (F d).Matches z w) (hz : z ∈ schemeCenterPoints G)
    (δ : rationalPoints H) (hr : RegularImage F δ) : RegularImage F (w * δ) := by
  obtain ⟨⟨y₀, d, hd⟩, hall⟩ := hr
  refine ⟨⟨z * y₀, d, ((F d).pair_mul_iff (h d) δ y₀).mpr hd⟩, ?_⟩
  intro y e he
  obtain ⟨x, rfl⟩ := (Equiv.mulLeft z).surjective y
  exact (regular_mul_iff θ hz x).mpr (hall x e (((F e).pair_mul_iff (h e) δ x).mp he))

theorem regularImage_mul_iff (h : ∀ d, (F d).Matches z w) (hz : z ∈ schemeCenterPoints G)
    (δ : rationalPoints H) : RegularImage F (w * δ) ↔ RegularImage F δ := by
  refine ⟨fun hr => ?_, regularImage_mul F h hz δ⟩
  have hinv (d) : (F d).Matches z⁻¹ w⁻¹ := by
    obtain ⟨a, ha, hb⟩ := h d
    exact ⟨a⁻¹, by rw [map_inv, ha], by rw [map_inv, hb]⟩
  simpa only [inv_mul_cancel_left] using
    regularImage_mul F hinv ((schemeCenterPoints G).inv_mem hz) _ hr

end DiagramCoordinates

variable {A B : Tests.{v,w}} {R : Ordinary A} {M : Subgroup R.G} {L : LeviMatching R M B}

/-- Torus coordinates presenting a Levi matching. The full geometric
family tests regularity. Only the designated rational diagrams enter
the coefficients, restricted here to strongly regular source points. -/
structure DiagramAtlas (L : LeviMatching R M B) (θ : G ≅ G) (θ' : H ≅ H) where
  src : L.X → rationalPoints G
  tgt : L.X' → rationalPoints H
  Index : Type s
  coord : Index → DiagramCoordinates θ θ'
  rational : L.Diagram → Index
  diagram : ∀ d x y, L.U.diagram d x y ↔
    (coord (rational d)).Pair (tgt x) (src y) ∧ Nonempty (RegularModel θ (src y))
  regular : ∀ j, j ∈ L.allRows.regular ↔ DiagramCoordinates.RegularImage coord (tgt (L.q j))

namespace DiagramAtlas
variable (E : DiagramAtlas L θ θ') {a : M} {b : L.M'}

/-- The two point maps respect translation, and each torus homomorphism
has the prescribed restriction on the chosen central point. -/
def Compatible (a : M) (b : L.M') : Prop :=
  ∃ z ∈ schemeCenterPoints G, ∃ w : rationalPoints H,
    (∀ d, (E.coord d).Matches z w) ∧
    (∀ y, E.src (L.P.left a y) = z * E.src y) ∧
    (∀ x, E.tgt (L.Q.left b x) = w * E.tgt x)

theorem diagrams (h : E.Compatible a b) (d : L.Diagram) (x : L.X') (y : L.X) :
    L.U.diagram d (L.Q.left b x) (L.P.left a y) ↔ L.U.diagram d x y := by
  obtain ⟨z, hz, w, hm, hs, ht⟩ := h
  rw [E.diagram, E.diagram, hs, ht, DiagramCoordinates.pair_mul_iff _ (hm _),
    DiagramCoordinates.regular_mul_iff _ hz]

theorem regular_iff (h : E.Compatible a b) (i j : B.Index) (he : L.q j = L.Q.left b (L.q i)) :
    j ∈ L.allRows.regular ↔ i ∈ L.allRows.regular := by
  obtain ⟨z, hz, w, hm, _, ht⟩ := h
  rw [E.regular, E.regular, he, ht, DiagramCoordinates.regularImage_mul_iff _ hm hz]

/-- The stable translation respects the full Levi-regular locus. -/
theorem target (h : E.Compatible a b) (u : OrbitalTranslation B)
    (hu : ∀ j, L.q (u.index j) = L.Q.left b (L.q j) ∧ u.factor j = 1)
    (j : L.allRows.regular) : u.index j.val ∈ L.allRows.regular ∧
      L.q (u.index j.val) = L.Q.left b (L.q j.val) ∧ u.factor j.val = 1 :=
  ⟨(E.regular_iff h _ _ (hu j.val).1).mpr j.property, hu j.val⟩

end DiagramAtlas
end Langlands.Endoscopy.Weighted.Unramified
