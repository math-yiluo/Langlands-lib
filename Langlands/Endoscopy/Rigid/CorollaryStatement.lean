import Langlands.Endoscopy.Rigid.CohomologyStatement
import Langlands.Endoscopy.Rigid.InnerTwist
import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Reductive.Semisimple
import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal

/-! # Corollaries 3.7(1) and 3.8 of Kaletha 2016 -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Corollary 3.7(1): if the connected reductive group `G` has an anisotropic maximal torus, the
restriction `H¹(u → W, Z → G) → Hom(u, Z)^Γ` of (3.5) is surjective. -/
def AnisotropicTorusRestrictionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ (G Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G) [Mono z.hom.hom],
      IsConnectedReductive G → ∀ hz : IsCentral z, IsFinite Z.X.hom →
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
        IsMaximalTorus i ∧ IsAnisotropic T.toGrp) →
      Function.Surjective (schemeRestriction W hz)

/-- Corollary 3.8: for `Z = Z(G_der)` (the centre `zd : Z → D` of the derived subgroup
`d : D → G`), `Ḡ = G/Z` (`q`, surjective on `K`-points with kernel `Z(K)`) and the adjoint
quotient `G → Ḡ → G_ad`, both maps `H¹(u → W, Z → G) → H¹(Γ, Ḡ) → H¹(Γ, G_ad)` are surjective;
when `F` is `p`-adic and `G` is split both are bijective; when `F ≅ ℝ` and `G` is split the second
is bijective and the first has trivial kernel. Consequently every inner twist of `G` is the
underlying inner twist of a rigid inner twist realized by `Z(G_der)` (Kaletha §5.1). The classes
of `H¹(Γ, ·)` are those with locally constant representatives. -/
def DerivedCentreRigidificationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ (G D Zd Gbar Gad : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ G) (zd : Zd ⟶ D)
      (q : G ⟶ Gbar) (a : Gbar ⟶ Gad),
      IsConnectedReductive G → IsDerivedSubgroup d → IsSchemeTheoreticCenter zd →
      IsAdjointQuotient (q ≫ a) →
      Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)) →
      ∀ hker : ∀ g : G.affinePoints (CommAlgCat.of F K),
          G.affinePointsTarget q (CommAlgCat.of F K) g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d),
      let first := schemeToQuotient W (zd ≫ d) q (fun x => (hker _).mpr ⟨x, rfl⟩)
      let second : LocallyConstantH1 (K ≃ₐ[F] K) (Gbar.affinePoints (CommAlgCat.of F K)) →
          LocallyConstantH1 (K ≃ₐ[F] K) (Gad.affinePoints (CommAlgCat.of F K)) :=
        LocalDuality.mapContinuousH1 (Gbar.affinePointsTarget a (CommAlgCat.of F K))
          (affinePointsTarget_smul a)
      (∀ y : LocallyConstantH1 (K ≃ₐ[F] K) (Gbar.affinePoints (CommAlgCat.of F K)),
        ∃ x, first x = y.val) ∧
      Function.Surjective second ∧
      ((∃ (v : ValuativeRel F) (t : TopologicalSpace F), @IsNonarchimedeanLocalField F _ v t) →
        HasSplitMaximalTorus G → Function.Injective first ∧ Function.Injective second) ∧
      (Nonempty (F ≃+* ℝ) → HasSplitMaximalTorus G →
        Function.Injective second ∧
        ∀ x, first x = neutral _ _ → x = RigidH1.mk W (trivialRigidCocycle W _ _))

end Langlands.Endoscopy.Rigid
