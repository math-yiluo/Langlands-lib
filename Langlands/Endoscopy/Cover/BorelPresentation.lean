import Langlands.Endoscopy.Cover.RationalLift
import Langlands.BaseChange.TwistedCharacter.SemidirectTopology

/-! # The semidirect product of rational points for a quasi-split group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj SemidirectProduct

universe u v

variable (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) (a : Choice F G)

/-- The inclusion of the full preimage torus in the simply connected cover. -/
def scTorusPointsMap : TorusPoints F a.scTorus →* ReductivePoints F a.cover :=
  GroupScheme.affinePointsTarget a.scTorus.toGrp a.scInclusion (CommAlgCat.of F F)

/-- The rational surjectivity assertion in Kaletha, Lemma 2.3.2. -/
def HasRationalFactorization : Prop :=
  ∀ g : ReductivePoints F G, ∃ c t, derivedPointsMap F G a c * maximalInclusion F G a t = g

/-- The continuous conjugation action used in Lemma 2.3.2. It lifts conjugation
    in the ambient group, fixes the preimage torus, and on its image acts by inner
    automorphisms in the simply connected group. -/
def IsTorusConjugation [TopologicalSpace F]
    (α : TorusPoints F a.torus →* MulAut (ReductivePoints F a.cover)) : Prop :=
  Continuous (fun p : TorusPoints F a.torus × ReductivePoints F a.cover => α p.1 p.2) ∧
  (∀ t c, derivedPointsMap F G a (α t c) = MulAut.conj (maximalInclusion F G a t)
    (derivedPointsMap F G a c)) ∧
  (∀ t u, α t (scTorusPointsMap F G a u) = scTorusPointsMap F G a u) ∧
  ∀ u, α (scPointsMap F G a u) = MulAut.conj (scTorusPointsMap F G a u)

/-- Construct the presentation in product coordinates and apply Construction 2.3.3. -/
def BorelPresentationStatement : Prop :=
  ∀ (k : Type u) [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    [LocallyCompactSpace k] [SecondCountableTopology k]
    (M : GroupScheme (Spec (CommRingCat.of k))) (h : IsQuasiSplit M),
    (∃ b : Choice k M, IsAdmissibleChoice k M b) ∧
    ∀ (b : Choice k M), IsAdmissibleChoice k M b → HasRationalFactorization k M b →
      ∀ (α : TorusPoints k b.torus →* MulAut (ReductivePoints k b.cover)),
      IsTorusConjugation k M b α →
      let H := ReductivePoints k b.cover ⋊[α] TorusPoints k b.torus
      IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧
      ∃ (P : TorusPresentation (TorusPoints k b.scTorus) H (ReductivePoints k M)
          (TorusPoints k b.torus)) (e : ReductivePoints k b.cover ≃ₜ* P.torus.ker)
        (hP : IsAdmissiblePresentation k M b P e),
        P.torus = SemidirectProduct.rightHom ∧ P.sectionHom = SemidirectProduct.inr ∧
        (∀ c, (e c).val = SemidirectProduct.inl c) ∧
        (∀ u, P.row.inl u = ⟨scTorusPointsMap k M b u, (scPointsMap k M b u)⁻¹⟩) ∧
        (∀ x, P.row.rightHom x = derivedPointsMap k M b x.left * maximalInclusion k M b x.right) ∧
        ∀ (K : Type u) [Field K] [Algebra k K] [IsSepClosure k K],
          QuasiSplitAt.{u,v,u} k K M h.isConnectedReductive b P e hP

end Langlands.Endoscopy.Cover
