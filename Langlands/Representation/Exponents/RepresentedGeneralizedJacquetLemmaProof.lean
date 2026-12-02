import Langlands.Representation.Exponents.RepresentedIwahoriDecompositionStatements
import Langlands.Representation.Exponents.RepresentedIwahoriContractionProof
import Langlands.Representation.Exponents.LeviJacquetOppositePairingStructure
import Langlands.Representation.Exponents.GeneralizedJacquetLemma
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof

/-! # Renard VI.9.1 for an Iwahori decomposition along an arbitrary parabolic

This module proves `RepresentedGeneralizedJacquetLemmaStatement` (Renard 2026, VI.9.1
Theorem, the generalized Jacquet lemma): for actual rational parabolics `P = MN` and
`P̄ = M N̄` with the same Levi and `P(F) ∩ P̄(F) = M(F)`, and every compact open `K` with
`K = (K ∩ N̄(F)) (K ∩ M(F)) (K ∩ N(F))`, the Jacquet quotient maps the `K`-fixed vectors
of every smooth complex representation onto the `K ∩ M(F)`-fixed vectors of its Jacquet
module.

The proof reduces the statement to the dynamic form
`RationalPointFamily.GeneralizedJacquetLemmaStatement`, proved by
`RationalPointFamily.generalizedJacquetLemma`. A cocharacter `χ` realizes `P` and `M` as
its dynamic parabolic and centralizer; the rational points of `N`, `M` and `N̄` are then
those of the dynamic radical of `χ`, of its centralizer and of the dynamic radical of
`χ⁻¹`. The `M`-central contracting element is a power of a point of a split component
of `M`, given by `representedIwahoriContraction`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Surjectivity of `Jacquet.fixedJacquetMap ρ N M h K` depends only on the subgroups
`N` and `M`: it transports along equalities of subgroups, whatever the normalizer
proofs. -/
private theorem surjective_fixedJacquetMap_of_subgroups_eq
    {Γ : Type u} [Group Γ] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Γ V) {N M N' M' : Subgroup Γ}
    (hMN : M ≤ Subgroup.normalizer (N : Set Γ))
    (hMN' : M' ≤ Subgroup.normalizer (N' : Set Γ)) (K : Subgroup Γ)
    (hN : N = N') (hM : M = M')
    (h : Function.Surjective (Jacquet.fixedJacquetMap ρ N' M' hMN' K)) :
    Function.Surjective (Jacquet.fixedJacquetMap ρ N M hMN K) := by
  subst N'
  subst M'
  exact h

/-- Renard VI.9.1 Theorem (generalized Jacquet lemma) for every compact open subgroup
with an Iwahori decomposition along an actual rational parabolic `P = MN` and its
opposite `P̄ = M N̄`: for every smooth complex representation `ρ`, the Jacquet quotient
`V^K → (V_N)^{K ∩ M(F)}` is surjective. No admissibility or finiteness hypothesis is
made on `ρ`. -/
theorem representedGeneralizedJacquetLemma :
    RepresentedGeneralizedJacquetLemmaStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar
    hmulbar hP hPP K hK hfac V _ _ ρ hρ
  -- A split component `a : A → M` with a root presentation of `P` compatible with it.
  obtain ⟨A, a, ha⟩ := (splitComponentStatement k M hm.isConnectedReductive).1
  obtain ⟨pres⟩ := parabolicRootPresentationExistence k G hG P M A p m a hp hm ha
  -- An `M`-central contracting element `g`, the image of a power of `t₀ ∈ A(F)`.
  obtain ⟨⟨t₀, ht₀⟩, hpow⟩ := representedIwahoriContraction k G hG P Pbar M N Nbar
    p m n hp hm hn hmul pbar mbar nbar hpbar hmbar hnbar hmulbar hP hPP K hK hfac A a pres
  obtain ⟨r₀, hr₀⟩ := hpow t₀ ht₀
  let g : rationalPoints G := rationalPoints.map (a ≫ m ≫ p) (t₀ ^ r₀)
  have hg : Jacquet.IsIwahoriContraction K (pointImage (n ≫ p)) (pointImage (m ≫ p))
      (pointImage (nbar ≫ pbar)) g := hr₀ r₀ le_rfl
  -- A cocharacter realizing `P` as a dynamic parabolic and `M` as its centralizer.
  obtain ⟨χ, hPχ, hMχ⟩ :=
    DynamicLeviConjugacy.exists_cocharacter_parabolic_levi parabolicDynamic
      dynamicGeometricUnipotentRadical hG hp hm
  -- The rational points of `N`, `M` and `N̄` in dynamic form.
  have hN := pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χ hp hPχ hn
  have hM : pointImage (m ≫ p) =
      (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [pointImage_eq_range_carrier, hMχ]
  have hNbar := pointImage_opposite_radical_eq_dynamic parabolicDynamic
    oppositeDynamicParabolicUniqueness hG χ m hPχ hMχ hpbar hmbar hnbar hP hPP
  have hcomm : ∀ y ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)),
      y * g = g * y := by
    intro y hy
    rw [← hM] at hy
    exact (splitComponent_point_comm pres (t₀ ^ r₀) y hy).symm
  have hg' : Jacquet.IsIwahoriContraction K
      ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _))) g := by
    simpa only [← hN, ← hM, ← hNbar] using hg
  -- The dynamic generalized Jacquet lemma, transported back to `N(F)` and `M(F)`.
  exact surjective_fixedJacquetMap_of_subgroups_eq ρ (pointImage_le_normalizer p m n hn)
    (Dynamic.centralizer_le_normalizer_unipotent χ (Over.mk (𝟙 _))) K.toSubgroup hN hM
    (RationalPointFamily.generalizedJacquetLemma k G hG χ K hK g hcomm hg' V ρ hρ)

end Langlands.Aubert.General.RepresentedParabolic
