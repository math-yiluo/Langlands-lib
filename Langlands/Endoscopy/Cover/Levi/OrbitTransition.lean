import Langlands.Endoscopy.Cover.Levi.OrbitReduction
import Langlands.GroupScheme.HomConjugacy

/-! # Change of maximal torus in the Weyl orbit datum -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v w

/-- A bijection respecting both signed actions and the actual character labels. -/
def CoverDatum.IsLabelEquiv {F K : Type u} [Field F] [Field K] [Algebra F K]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {X : Type v} {Y : Type w}
    [Finite X] [Finite Y] (D : CoverDatum F K A X) (E : CoverDatum F K A Y) (e : X ≃ Y) : Prop :=
  (∀ σ x, e (D.act σ x) = E.act σ (e x)) ∧ (∀ x, e (D.neg x) = E.neg (e x)) ∧
  ∀ x, E.label (e x) = D.label x

/-- An index for the system in Definition 6.1.2, including the embedding. -/
structure LeviMaximalTorus {F : Type u} [Field F] (M : GroupScheme (Spec (CommRingCat.of F))) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  incl : torus.toGrp ⟶ M
  maximal : IsMaximalTorus incl

namespace LeviMaximalTorus

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {M G : GroupScheme (Spec (CommRingCat.of F))} (a b : LeviMaximalTorus M)

/-- Actual torus isomorphisms induced by conjugation by a point of `M_K`. -/
def IsConjugation (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  HomConjugate (B.map a.incl) (CommGroupScheme.groupHom e.hom ≫ B.map b.incl)

variable [IsAffineHom M.X.hom] [IsAffineHom G.X.hom] (i : M ⟶ G)

/-- The orbit set at this maximal torus. -/
abbrev orbits := ↥(leviOrbitSet K i a.maximal)

/-- Pullback under every conjugation takes an orbit to its specified image.
Existence of a conjugation is included. -/
def IsTransition (f : b.orbits K i ≃ a.orbits K i) : Prop :=
  (∃ e, IsConjugation K a b e) ∧
  ∀ e, IsConjugation K a b e → ∀ O,
    (f O).val.image Subtype.val = O.val.image (fun α => e.hom ≫ α.val)

variable {K}

/-- The orbit datum at this torus, witnessed by the actual first projection. -/
def IsOrbitModel {A : CommGroupScheme (Spec (CommRingCat.of F))} (q : M ⟶ A.toGrp)
    (D : CoverDatum F K A (a.orbits K i)) : Prop :=
  ∃ (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus).toGrp)
    (hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K a.torus)
      (leviComplement K i a.incl)),
    let C := CoverDatum.ofRootSet hS hC
    ∃ π : AdmissibleSet.Reduction C.toAdmissibleSet D.toAdmissibleSet,
      IsLeviOrbitReduction i a.maximal q C D π

end LeviMaximalTorus

/-- The comparison of Lemma 6.1.1(3) over any common splitting field. -/
def LeviOrbitTransitionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (a b : LeviMaximalTorus M),
    let C := CommGroupScheme.baseChange (algebraBaseMap F K)
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    IsSplitTorus (C.obj a.torus).toGrp → IsSplitTorus (C.obj b.torus).toGrp →
    (∃! f, LeviMaximalTorus.IsTransition K a b i f) ∧
    ∀ f, LeviMaximalTorus.IsTransition K a b i f →
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
      IsLeviAbelianization q →
      ∀ (D : CoverDatum F K A (a.orbits K i)) (E : CoverDatum F K A (b.orbits K i)),
        a.IsOrbitModel i q D → b.IsOrbitModel i q E → E.IsLabelEquiv D f

end Langlands.Endoscopy.Cover
