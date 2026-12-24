import Langlands.GroupScheme.Reductive.InnerFormStarForward

/-! # Transport of the based root datum by an inner class of isomorphisms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.MW

universe u

section Split

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H)

/-- After inner correction the group isomorphism carries the chosen tori to
one another and induces the specified based equivalence. -/
def InducesBased (e : RootPairing.Equiv p.rootDatum q.rootDatum) : Prop :=
  ∃ (A : G ≅ H) (t : p.torus ≅ q.torus), IsFppfInnerEquivalent A E ∧
    p.inclusion ≫ A.hom = CommGroupScheme.groupHom t.hom ≫ q.inclusion ∧
    (∀ χ, e.weightMap χ = t.inv ≫ χ) ∧
    ∀ i, i ∈ p.base.support ↔ e.indexEquiv i ∈ q.base.support

/-- Transport on the full root datum in the chosen bases. -/
def basedTransport : RootPairing.Equiv p.rootDatum q.rootDatum :=
  (p.exists_inner_comp_based q E).choose_spec.choose_spec.choose

end Split

section Galois

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (d : GaloisPinningData k K G) (d' : GaloisPinningData k K H)

local instance affine (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- The Galois compatibility required of an inner twist on a splitting field. -/
def InnerGalois (E : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
    (GroupScheme.baseChange (algebraBaseMap k K)).obj H) : Prop :=
  ∀ σ : K ≃ₐ[k] K, IsFppfInnerEquivalent E
    (Descent.pullIso (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
      (galoisBaseMap_over k K σ) E)

end Galois

/-- The induced map is canonical and functorial and intertwines Galois star
actions for isomorphisms with inner discrepancy. -/
def BasedTransportStatement : Prop :=
  (∀ {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H),
    (∀ e, InducesBased p q E e ↔ e = basedTransport p q E) ∧
    (∀ E', IsFppfInnerEquivalent E E' → basedTransport p q E = basedTransport p q E') ∧
    basedTransport p p (Iso.refl G) = RootPairing.Equiv.id p.rootDatum ∧
    ∀ {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom]
      (r : SplitPinning J) (D : H ≅ J),
      basedTransport p r (E ≪≫ D) = (basedTransport q r D).comp (basedTransport p q E)) ∧
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData k K G) (d' : GaloisPinningData k K H)
    (E : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj H), InnerGalois E →
    ∀ σ : K ≃ₐ[k] K,
      let e := basedTransport d.toSplitPinning d'.toSplitPinning E
      e.comp (d.starAction σ).val = (d'.starAction σ).val.comp e

end Langlands.Endoscopy.MW
