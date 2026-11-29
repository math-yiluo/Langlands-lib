import Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusDecompositionProof
import Langlands.GroupScheme.Rational.TypeE8QuinticFieldReduction

/-! # Quintic cocycles of type `E_8` whose twist has a quintic-split anisotropic torus

Let `F` be a field of characteristic zero over which simply connected groups of type `A_4`
have trivial cocycles, `G` a quasi-split simply connected absolutely almost-simple group of
type `E_8` over `F`, and `ξ` a cocycle of `G` on a Galois cover `Spec L → Spec F` of degree
`5`. This module proves that `ξ` is trivial as soon as the twist of `G` by `ξ` has a maximal
torus which is anisotropic over `F` and split over `L`
(`TypeE8QuinticTwistTorusVanishingStatement`, proved by `typeE8QuinticTwistTorusVanishing`).
This combines the prescribed-torus form of Platonov–Rapinchuk, Proposition 6.19, with
Proposition 6.25, proved as `typeE8QuinticAnisotropicTorusCocycle`. The module also records
the reduction of the vanishing of all such cocycles over `F` to the isotropic twists and the
existence of such tori in the anisotropic twists
(`typeE8QuinticCocycleVanishing_of_twistCases`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Let `F` be a field of characteristic zero over which simply connected groups of type
`A_4` have trivial cocycles, `G` a quasi-split simply connected absolutely almost-simple
group of type `E_8` over `F`, `L/F` a Galois extension of degree `5`, `ξ` a cocycle of `G`
on the cover `Spec L → Spec F`, and `H` a twist of `G` by `ξ` acting by conjugation. If `H`
has a maximal torus `j : T ⟶ H` which is anisotropic over `F` and split over `L`, then `ξ`
is trivial. This is the step of Platonov–Rapinchuk's proof of Theorem 6.29 for `p = 5`
(Section 6.8, printed pp. 393–394) which applies Proposition 6.19 and Proposition 6.25. -/
def TypeE8QuinticTwistTorusVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F], TypeAFourCocycleVanishing F →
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
          ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ H),
            IsMaximalTorus j → IsAnisotropic T.toGrp →
            IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
            ξ.IsTrivial

/-- Proof of `TypeE8QuinticTwistTorusVanishingStatement`: the invariants of `G` are
transported to the twist `H`, Proposition 6.25 shows that the cocycles of the torus have
trivial image in `H`, and the prescribed-torus form of Proposition 6.19 concludes. -/
theorem typeE8QuinticTwistTorusVanishing : TypeE8QuinticTwistTorusVanishingStatement.{u} := by
  intro F _ _ hA G _ _ d e hsc habs hCartan hqs L _ _ _ _ hdeg ξ H E hAff hE T j hj hTa hTs
  let : IsAffineHom H.X.hom := hAff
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
  refine hE.isTrivial_of_prescribedTwistTorus hsc hqs hscH.isSemisimple.isConnectedReductive
    hj ?_
  intro M _ _ _ _ ζ
  exact typeE8QuinticAnisotropicTorusCocycle F hA H dH (v.symm.trans e) hscH haH hCartanH L
    hdeg T j hj hTa hTs M ζ

/-- Over a field of characteristic zero over which simply connected groups of type `A_4`
have trivial cocycles, the vanishing of quintic cocycles of quasi-split simply connected
`E_8` follows from the case of isotropic twists and the existence of quintic-split
anisotropic maximal tori in anisotropic twists. -/
theorem typeE8QuinticCocycleVanishing_of_twistCases (F : Type u) [Field F] [CharZero F]
    (hA : TypeAFourCocycleVanishing F) (hiso : TypeE8QuinticIsotropicTwistVanishing F)
    (htor : TypeE8QuinticAnisotropicTwistTorus F) : TypeE8QuinticCocycleVanishing F :=
  typeE8QuinticFieldReduction typeE8QuinticAnisotropicTorusCocycle F hA hiso htor

end Langlands.GroupScheme
