import Langlands.Endoscopy.Rigid.Abelianized
import Langlands.Endoscopy.Rigid.TateNakayamaStatement

/-! # Statements: `H¹_ab` and the isomorphism for connected reductive groups
(Kaletha 2016, §3.4, §4.2, Theorem 4.11) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Kaletha §3.4: the surjection `H¹(u → W, Z → G) → H¹_ab(u → W, Z → G)` is a bijection when
`F` is `p`-adic (Kneser's theorem `H¹(Γ, G_sc) = 1`) and when `G` is a torus (`G_sc = 1`). -/
def AbelianizedBijectiveStatement : Prop :=
  (∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] (W : UExtension F K)
      (X : ReductiveObject F), X.IsValid K →
      Function.Injective (AbelianizedH1.mk W X.z (X.π ≫ X.d))) ∧
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    (W : UExtension F K) (X : ReductiveObject F), X.IsValid K → IsTorus X.G →
    Function.Injective (AbelianizedH1.mk W X.z (X.π ≫ X.d))

/-- §4.2, Step 3: given the family of Theorem 4.8 for tori, there is at most one family
`Ȳ_{+,tor}(Z → G) → H¹_ab(u → W, Z → G)` on `𝓡` with the properties of
`IsKalethaReductiveFamily`. -/
def ReductiveIsomorphismUniquenessStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ iota iota' : ReductiveFamily W, IsKalethaReductiveFamily W iotaT iota →
      IsKalethaReductiveFamily W iotaT iota' →
      ∀ (X : ReductiveObject F) (hX : X.IsValid K) (y : YbarPlusTorRed hX),
        iota X hX y = iota' X hX y

/-- Theorem 4.11: the isomorphism of Theorem 4.8 extends to a family of bijections
`ι : Ȳ_{+,tor}(Z → G) → H¹_ab(u → W, Z → G)`, natural on `𝓡`. -/
def ReductiveIsomorphismExistenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∃ iota : ReductiveFamily W, IsKalethaReductiveFamily W iotaT iota

end Langlands.Endoscopy.Rigid
