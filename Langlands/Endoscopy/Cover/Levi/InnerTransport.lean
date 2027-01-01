import Langlands.Endoscopy.Cover.Levi.OrbitLimit
import Langlands.Endoscopy.MW.BasedTransport

/-! # Inner transport of the limit of complementary Weyl orbits -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M₀ M G₀ G : GroupScheme (Spec (CommRingCat.of F))}

/-- A comparison between torus coordinates through the geometric isomorphism
of the two Levi subgroups followed by conjugation in the target Levi. -/
def LeviMaximalTorus.IsTransport
    (φ : (GroupScheme.baseChange (algebraBaseMap F K)).obj M₀ ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj M)
    (a₀ : LeviMaximalTorus M₀) (a : LeviMaximalTorus M)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a₀.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  HomConjugate (B.map a₀.incl ≫ φ.hom) (CommGroupScheme.groupHom e.hom ≫ B.map a.incl)

/-- At every pair of tori, pull back the full set of characters in the
orbit along any comparison through the given isomorphism. -/
def IsLeviOrbitTransport [IsAffineHom M₀.X.hom] [IsAffineHom M.X.hom]
    [IsAffineHom G₀.X.hom] [IsAffineHom G.X.hom] (i₀ : M₀ ⟶ G₀) (i : M ⟶ G)
    (φ : (GroupScheme.baseChange (algebraBaseMap F K)).obj M₀ ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj M)
    (f : LeviOrbitLimit K i ≃ LeviOrbitLimit K i₀) : Prop :=
  ∀ (a₀ : LeviMaximalTorus M₀) (a : LeviMaximalTorus M),
    (∃ e, LeviMaximalTorus.IsTransport φ a₀ a e) ∧
    ∀ e, LeviMaximalTorus.IsTransport φ a₀ a e → ∀ x,
      ((f x).val a₀).val.image Subtype.val = (x.val a).val.image (fun α => e.hom ≫ α.val)

end

/-- Fact 6.1.5 for a commuting square of inner twists. The comparison of
indices and characters is contravariant in the isomorphism of quotients. -/
def LeviInnerTransportStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M₀ M G₀ G : GroupScheme (Spec (CommRingCat.of F)))
    (i₀ : M₀ ⟶ G₀) (i : M ⟶ G) (hi₀ : IsTwistedLevi i₀) (hi : IsTwistedLevi i),
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    ∀ (ξ : B.obj G₀ ≅ B.obj G) (φ : B.obj M₀ ≅ B.obj M), MW.InnerGalois ξ → MW.InnerGalois φ →
    B.map i₀ ≫ ξ.hom = φ.hom ≫ B.map i →
    letI := hi₀.levi.isAffineHom
    letI := hi₀.ambient.isAffineHom
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    (∃! f, IsLeviOrbitTransport i₀ i φ f) ∧
    ∀ (A₀ A : CommGroupScheme (Spec (CommRingCat.of F))) (q₀ : M₀ ⟶ A₀.toGrp) (q : M ⟶ A.toGrp),
    IsLeviAbelianization q₀ → IsLeviAbelianization q →
    (∃! h : A₀ ≅ A, B.map q₀ ≫ B.map (CommGroupScheme.groupHom h.hom) = φ.hom ≫ B.map q) ∧
    ∀ (h : A₀ ≅ A), B.map q₀ ≫ B.map (CommGroupScheme.groupHom h.hom) = φ.hom ≫ B.map q →
    ∀ f, IsLeviOrbitTransport i₀ i φ f →
    ∀ [Finite (LeviOrbitLimit K i₀)] [Finite (LeviOrbitLimit K i)]
      (D₀ : CoverDatum F K A₀ (LeviOrbitLimit K i₀)) (D : CoverDatum F K A (LeviOrbitLimit K i)),
      IsLeviLimitDatum i₀ q₀ D₀ → IsLeviLimitDatum i q D →
      (∀ σ x, f (D.act σ x) = D₀.act σ (f x)) ∧ (∀ x, f (D.neg x) = D₀.neg (f x)) ∧
      ∀ x, D₀.label (f x) = characterLattice.baseChangePullback F K h.hom (D.label x)

end Langlands.Endoscopy.Cover
