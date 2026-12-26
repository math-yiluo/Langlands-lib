import Langlands.Endoscopy.Cover.PreimageLattice
import Langlands.Endoscopy.Cover.TorusConjugation
import Langlands.Endoscopy.Cover.RationalFactorization

/-! # Constructing the maximal-torus lift from the algebraic groups -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj SemidirectProduct

universe u v l

/-- The continuous homomorphism on rational points of a morphism of tori. -/
def torusPointsHom (k : Type u) [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    {T U : CommGroupScheme (Spec (CommRingCat.of k))} (f : T ⟶ U) :
    TorusPoints k T →ₜ* TorusPoints k U := by
  letI : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
  letI : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
  exact ⟨GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of k k),
    GroupScheme.continuous_affinePointsTarget T.toGrp (CommAlgCat.of k k)
      (CommGroupScheme.groupHom f)⟩

/-- Realization of the auxiliary diagram by the point maps and cocharacter maps
of the same three algebraic morphisms. -/
def RealizesPreimage (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    [TopologicalSpace k] [IsTopologicalRing k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (h : IsConnectedReductive G)
    (a b : Choice k G) (A : AutomorphicAction a.torus.toGrp a.cover)
    (R : CommGroupScheme (Spec (CommRingCat.of k))) (D : GeometricPreimage a A b R)
    (P : TorusPresentation (TorusPoints k a.scTorus)
      (ReductivePoints k a.cover ⋊[torusConjugationPoints k G a A] TorusPoints k a.torus)
      (ReductivePoints k G) (TorusPoints k a.torus)) : Prop :=
  ∀ (W : Type v) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[k] K))
    (L : TorusInput (torusAction k K a.torus) q (TorusPoints k a.torus))
    (J : TorusInput (torusAction k K a.scTorus) q (TorusPoints k a.scTorus))
    (V : TorusInput (torusAction k K R) q (TorusPoints k R))
    (I : TorusInput (torusAction k K b.torus) q (TorusPoints k b.torus)),
    IsNaturalTorusLLC (torusLatticeHom k K D.i) q V.llc J.llc (torusPointsHom k D.i) →
    IsNaturalTorusLLC (torusLatticeHom k K D.r) q I.llc V.llc (torusPointsHom k D.r) →
    IsNaturalTorusLLC (torusLatticeHom k K D.t) q L.llc V.llc (torusPointsHom k D.t) →
    ∃ E : PreimageTorus P (maximalInclusion k G b) (scLatticeMap k K G a)
      (latticeProjection k K G h a) (latticeProjection k K G h b) L J V I,
      E.i = torusPointsHom k D.i ∧ E.r = torusPointsHom k D.r ∧ E.t = torusPointsHom k D.t ∧
      (∀ x, E.j x = ⟨x ≫ D.y, E.t x⟩) ∧
      E.xi = torusLatticeHom k K D.i ∧ E.xr = torusLatticeHom k K D.r ∧
      E.xt = torusLatticeHom k K D.t

/-- Construction 2.7.1 in the semidirect presentation. The presentation and
all auxiliary tori are obtained before any torus correspondence is specified. -/
def GeometricLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    [LocallyCompactSpace k] [SecondCountableTopology k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsQuasiSplit G),
    (∃ a : Choice k G, IsAdmissibleChoice k G a) ∧
    ∀ a : Choice k G, IsAdmissibleChoice k G a →
    ∃ A : AutomorphicAction a.torus.toGrp a.cover, IsGeometricConjugation a A ∧
      let α := torusConjugationPoints k G a A
      let H := ReductivePoints k a.cover ⋊[α] TorusPoints k a.torus
      IsTorusConjugation k G a α ∧ IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧
      ∃ (P : TorusPresentation (TorusPoints k a.scTorus) H (ReductivePoints k G)
          (TorusPoints k a.torus)) (e : ReductivePoints k a.cover ≃ₜ* P.torus.ker)
        (hP : IsAdmissiblePresentation k G a P e),
        P.torus = SemidirectProduct.rightHom ∧ P.sectionHom = SemidirectProduct.inr ∧
        (∀ c, (e c).val = SemidirectProduct.inl c) ∧
        (∀ u, P.row.inl u = ⟨scTorusPointsMap k G a u, (scPointsMap k G a u)⁻¹⟩) ∧
        (∀ x, P.row.rightHom x = derivedPointsMap k G a x.left * maximalInclusion k G a x.right) ∧
        ∀ b : Choice k G, ∃ (R : CommGroupScheme (Spec (CommRingCat.of k)))
          (_ : IsTorus R.toGrp) (D : GeometricPreimage a A b R),
          ∀ (K : Type u) [Field K] [Algebra k K] [IsSepClosure k K],
            RealizesPreimage.{u,v} k K G hG.isConnectedReductive a b A R D P ∧
            RationalLiftAt.{u,v,u,l} k K G hG.isConnectedReductive a b P e hP

end Langlands.Endoscopy.Cover
