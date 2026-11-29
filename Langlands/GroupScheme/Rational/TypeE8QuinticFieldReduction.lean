import Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusStatement
import Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence
import Langlands.GroupScheme.Rational.PureInnerTwistTorusReduction
import Langlands.GroupScheme.Rational.TotallyComplexCubicSplitA2Cocycles
import Langlands.GroupScheme.Rational.QuasiSplitSplittingReduction
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleFactorDescentProperties
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof

/-! # Quintic cocycles of type `E_8` over a field: reduction to two cases

This module defines three properties of a field `F`, each concerning a quasi-split simply
connected group `G` of type `E_8` over `F` and its cocycles on Galois covers of degree `5`:
the vanishing of all such cocycles, the vanishing of those whose twist of `G` is isotropic,
and the existence of a maximal torus, anisotropic and split by the cover, in every
anisotropic twist. It proves that over a field of characteristic zero over which simply
connected groups of type `A_4` have trivial cocycles, the second and third properties imply
the first, granted `TypeE8QuinticAnisotropicTorusCocycleStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Over the field `F`, every cocycle of a quasi-split simply connected absolutely
almost-simple group of type `E_8` on a Galois field cover `Spec L → Spec F` of degree `5`
is trivial. -/
def TypeE8QuinticCocycleVanishing (F : Type u) [Field F] : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
    ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
      Module.finrank F L = 5 → ∀ ξ : Cocycle G (GaloisCocycle.cover F L), ξ.IsTrivial

/-- Over the field `F`, let `G` be a quasi-split simply connected absolutely almost-simple
group of type `E_8`, `ξ` a cocycle of `G` on a Galois field cover `Spec L → Spec F` of
degree `5`, and `H` a twist of `G` by `ξ` acting by conjugation. If `H` is isotropic, then
`ξ` is trivial. -/
def TypeE8QuinticIsotropicTwistVanishing (F : Type u) [Field F] : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
    ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
      Module.finrank F L = 5 →
      ∀ (ξ : Cocycle G (GaloisCocycle.cover F L))
        (H : GroupScheme (Spec (CommRingCat.of F)))
        (φ : LocalGroupIso G H (GaloisCocycle.cover F L)),
        IsAffineHom H.X.hom → φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
        ¬ IsAnisotropic H → ξ.IsTrivial

/-- Over the field `F`, let `G`, `ξ` and `H` be as in
`TypeE8QuinticIsotropicTwistVanishing`. If `H` is anisotropic, then `H` has a maximal
`F`-torus which is anisotropic over `F` and split over `L`. -/
def TypeE8QuinticAnisotropicTwistTorus (F : Type u) [Field F] : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
    ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
      Module.finrank F L = 5 →
      ∀ (ξ : Cocycle G (GaloisCocycle.cover F L))
        (H : GroupScheme (Spec (CommRingCat.of F)))
        (φ : LocalGroupIso G H (GaloisCocycle.cover F L)),
        IsAffineHom H.X.hom → φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
        IsAnisotropic H →
        ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ H),
          IsMaximalTorus j ∧ IsAnisotropic T.toGrp ∧
            IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp

/-- Granted Proposition 6.25 of Platonov–Rapinchuk in the form
`TypeE8QuinticAnisotropicTorusCocycleStatement`: over a field of characteristic zero over
which simply connected groups of type `A_4` have trivial cocycles, vanishing in the isotropic
case and the existence of quintic-split anisotropic maximal tori in the anisotropic case
imply the vanishing of all quintic cocycles of quasi-split simply connected `E_8`. -/
def TypeE8QuinticFieldReductionStatement : Prop :=
  TypeE8QuinticAnisotropicTorusCocycleStatement.{u} →
    ∀ (F : Type u) [Field F] [CharZero F], TypeAFourCocycleVanishing F →
      TypeE8QuinticIsotropicTwistVanishing F → TypeE8QuinticAnisotropicTwistTorus F →
        TypeE8QuinticCocycleVanishing F

/-- Proof of `TypeE8QuinticFieldReductionStatement`: twist `G` by the cocycle; an isotropic
twist is handled by the isotropic case, and for an anisotropic twist the prescribed-torus
form of Proposition 6.19 applies to a quintic-split anisotropic maximal torus, whose
cocycles vanish in the twist by Proposition 6.25. -/
theorem typeE8QuinticFieldReduction : TypeE8QuinticFieldReductionStatement.{u} := by
  intro h625 F _ _ hA hiso htor G _ _ d e hsc habs hCartan hqs L _ _ _ _ hdeg ξ
  obtain ⟨H, E, hAff, hE⟩ := finiteGaloisTwistExistence F L G G inferInstance
    (AutomorphicAction.conjugation (𝟙 G)) ξ
  by_cases han : IsAnisotropic H
  · let : IsAffineHom H.X.hom := hAff
    let : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    let eL := E.toBaseChangeIso
    have hscH := (isSimplyConnected_fieldExtension_iff (K := L) H).mp
      ((isSimplyConnectedFieldExtension F L G hsc).of_iso eL.symm)
    let : Smooth H.X.hom := hscH.isSemisimple.isConnectedReductive.smooth
    have haH : IsAbsolutelyAlmostSimple H := IsAbsolutelyAlmostSimple.of_fieldExtension
      ((habs.baseChange_of_algebraicExtension (K := L)).of_iso eL.symm)
    obtain ⟨dH⟩ := titsIndexExistence F H hscH.isSemisimple
    obtain ⟨v, hv⟩ := E.exists_cartanEquiv_of_finiteGaloisCover d dH
    have hCartanH : ∀ a b, dH.cartan a b =
        CartanMatrix.E 8 ((v.symm.trans e) a) ((v.symm.trans e) b) := by
      intro a b
      have h := hv (v.symm a) (v.symm b)
      simp only [Equiv.apply_symm_apply] at h
      rw [← h, hCartan]
      rfl
    obtain ⟨T, j, hj, hTa, hTs⟩ := htor G d e hsc habs hCartan hqs L hdeg ξ H E hAff hE han
    refine hE.isTrivial_of_prescribedTwistTorus hsc hqs hscH.isSemisimple.isConnectedReductive
      hj ?_
    intro M _ _ _ _ ζ
    exact h625 F hA H dH (v.symm.trans e) hscH haH hCartanH L hdeg T j hj hTa hTs M ζ
  · exact hiso G d e hsc habs hCartan hqs L hdeg ξ H E hAff hE han

end Langlands.GroupScheme
