import Langlands.Endoscopy.Weighted.FacetGeometricGrading

/-! # Nilpotent leading terms through a geometric cyclic grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

local instance affineAlgebraicClosureBaseChange {k : Type r} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k (AlgebraicClosure k)))
  infer_instance

/-- The geometric compatibility: for some words normalizing the chart, the
reductive realization descends from a geometric cyclic grading built on a
split chart over the residue field normalized by the same words. It refers to
the chart only through the words, so it can hold for two charts at once. -/
def TameCompatibility.geometric : TameCompatibility.{i,x,y,r,u} where
  holds := @fun D _ _ _ _ _ _ _ _ _ _ _ _ C t v _ _ _ L =>
    ∃ (W : Set D.I) (w : Words W) (Γ : GeometricGrading t v w), C.NormalizedBy w ∧ L.Descends Γ

/-- Over a finite field, a Lie vector of a connected reductive group whose
image under an isomorphism of the base change to an algebraic closure with a
group over the algebraic closure is contracted by a cocharacter of that group
is contracted by a cocharacter defined over the finite field. -/
def FiniteFieldNilpotentDescentStatement : Prop :=
  ∀ (k : Type r) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
  ∀ (H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure k)))) [IsAffineHom H.X.hom]
    (ψ : (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G ≅ H)
    (X : Additive (lieKernel G k)),
    (∃ ν : (Gm (Spec (CommRingCat.of (AlgebraicClosure k)))).toGrp ⟶ H,
      Lie.targetMapLinear ψ.hom (AlgebraicClosure k)
          ((Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)).symm
            (GeometricLie.extend (AlgebraicClosure k) G X).val) ∈
        Geometry.Building.cocharacterPositiveLie ν) →
    ∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, X ∈ Geometry.Building.cocharacterPositiveLie ν

/-- At positions with tame root values, in every split chart over the residue
field normalized by the words of the chart, the leading term of a lattice
vector on the geometric orbit of a toral vector of strictly greater depth is
contracted by a cocharacter of the geometric group. -/
def ResidualLeadingInstabilityStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (S : SplitChart R k), S.NormalizedBy w →
    ∀ (d : ℚ) (X : ToralPoint D B.tameField), (∀ χ, (d : WithTop ℚ) < P.graded.val (X χ)) →
    ∀ y : f.lattice v d, C.OnOrbit X y.val →
      ∃ ν : (Gm (Spec (CommRingCat.of (AlgebraicClosure k)))).toGrp ⟶
          (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj S.G,
        (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) S.G (AlgebraicClosure k)).symm
          (S.expand (f.leading v d y)) ∈ Geometry.Building.cocharacterPositiveLie ν

/-- A reductive realization descending from a geometric cyclic grading whose
words normalize the chart has nilpotent leading terms on toral orbits of
strictly greater depth. -/
theorem Chart.Coordinates.nilpotentLeading_of_descends
    (hI : ResidualLeadingInstabilityStatement.{i,x,y,r,u})
    (hN : FiniteFieldNilpotentDescentStatement.{r})
    {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (htC : C.Realizes t) (hv : t.Position v)
    (ht : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    (f : C.Coordinates) {M : Residual t v} {L : M.Grading} (Γ : GeometricGrading t v w)
    (hL : L.Descends Γ) : f.NilpotentLeading L := by
  obtain ⟨ψ, _, _, hlie, _⟩ := hL
  intro d X hX y hy hO
  obtain ⟨ν, hν⟩ := hI hp hr hC htC hv ht f Γ.S Γ.norm d X hX y hO
  refine hN k L.G L.reductive _ ψ (L.lie d ⟨_, hy⟩) ⟨ν, ?_⟩
  rw [hlie d ⟨_, hy⟩]
  exact hν

/-- The geometric compatibility forces nilpotent leading terms on toral orbits
of strictly greater depth, given residual instability of leading terms and
finite-field descent of contraction. -/
theorem tameNilpotent_geometric (hI : ResidualLeadingInstabilityStatement.{i,x,y,r,u})
    (hN : FiniteFieldNilpotentDescentStatement.{r}) :
    TameNilpotentStatement TameCompatibility.geometric.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr _ htC hv ht f M _ L hK
  obtain ⟨_, _, Γ, hC, hL⟩ := hK
  exact f.nilpotentLeading_of_descends hI hN hp hr hC htC hv ht Γ hL

/-- The tame reduction follows from a tame descent with the geometric
compatibility on both charts, residual instability of leading terms in both
field universes and finite-field descent of contraction. -/
theorem tameReduction_of_geometric
    (hD : TameDescentStatement TameCompatibility.geometric.{i,x,y,r,u}
      TameCompatibility.geometric.{i,x,y,r,u'})
    (hI : ResidualLeadingInstabilityStatement.{i,x,y,r,u})
    (hI' : ResidualLeadingInstabilityStatement.{i,x,y,r,u'})
    (hN : FiniteFieldNilpotentDescentStatement.{r}) :
    TameReductionStatement.{i,x,y,r,u,u'} :=
  tameReduction_of_pieces _ _ hD (tameNilpotent_geometric hI hN) (tameNilpotent_geometric hI' hN)

end Langlands.Endoscopy.Weighted.Facet
