import Langlands.Endoscopy.Weighted.CentralizerFace

/-!
# The actual root arrangements of the centralizer descent

Waldspurger §4.3, p. 142, and §4.4, pp. 146–147: one Euclidean space carrying the relative
roots of `G̃` and those of the connected centralizer `D`, with `𝔞_M̃ ⊆ 𝔞_R`, and the resulting
weight formula of §4.4.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Arrangement

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P}

/-- **The actual root arrangements of §4.3** (Waldspurger, p. 142). One Euclidean space `E`
carries a realization `R'` of the relative roots of a split torus `A₀'` of `G` and a realization
`R` of the relative roots of a split torus `A₀` of `D`, with the tori `A_M̃` of `M̃` and `A_R` of
the Levi `R`. Cocharacters of `A_M̃` give the same vectors through `A_M̃ → A_R` (so
`𝔞_M̃ ⊆ 𝔞_R`), the kernel in `𝔞_R` of the characters of `M` is orthogonal to `𝔞_M̃`, both root
sets are root systems for the inner product of `E`, `𝔞_M̃` and `𝔞_R` are Levi spaces of them,
`𝔞_G̃ ⊆ 𝔞_D`, and the inner product is invariant under both relative Weyl groups (Waldspurger,
p. 120): the orthogonal reflection in each realized root is the action of a rational point of
the normalizer of the torus. -/
structure CentralizerArrangement (L : CentralizerLevi C) where
  E : Type w'
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  A₀' : CommGroupScheme (Spec (CommRingCat.of F))
  i' : A₀'.toGrp ⟶ G
  R' : Finset E
  Rr' : RootRealization i' R'
  V' : LeviTorus Rr' m T.δ.hom T.leviAction
  A₀ : CommGroupScheme (Spec (CommRingCat.of F))
  i₀ : A₀.toGrp ⟶ P.D
  R : Finset E
  Rr : RootRealization i₀ R
  V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)
  g : V'.torus ⟶ V.torus
  compat : CommGroupScheme.groupHom g ≫ V.fM ≫ L.rM = V'.fM
  vector_eq : ∀ ν : cocharacterLattice V'.torus,
    Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f)
  orthogonal : ∀ ν : cocharacterLattice V.torus,
    (∀ χ : fixedCharacters M T.leviAction,
      latticePairing V.torus (restrictCharacter (V.fM ≫ L.rM) χ.val) ν = 0) →
    ∀ ν' : cocharacterLattice V'.torus, ⟪Rr.vector (ν ≫ V.f), Rr'.vector (ν' ≫ V'.f)⟫ = 0
  rootSet' : IsRootSet R'
  leviSpace' : IsLeviSpace R' (Rr'.subtorusSpace V'.f)
  rootSet : IsRootSet R
  leviSpace : IsLeviSpace R (Rr.subtorusSpace V.f)
  central : centralSpace R' ≤ centralSpace R
  reflections' : Rr'.RealizesReflections
  reflections : Rr.RealizesReflections

attribute [instance] CentralizerArrangement.normed CentralizerArrangement.inner
  CentralizerArrangement.finiteDimensional

namespace CentralizerArrangement

variable {L : CentralizerLevi C} (A : CentralizerArrangement.{u, v, w, w'} L)

omit [IsAffineHom M.X.hom] in
/-- `𝔞_M̃ ⊆ 𝔞_R`. -/
theorem subtorusSpace_le : A.Rr'.subtorusSpace A.V'.f ≤ A.Rr.subtorusSpace A.V.f := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ν, rfl⟩
  show A.Rr'.vector (ν ≫ A.V'.f) ∈ A.Rr.subtorusSpace A.V.f
  rw [A.vector_eq ν, ← Category.assoc]
  exact A.Rr.vector_mem_subtorusSpace A.V.f (ν ≫ A.g)

omit [IsAffineHom M.X.hom] in
/-- An admissible section of §4.3 exists: a transverse offset `ξ` for `𝔞_M̃ ⊆ 𝔞_R`. -/
theorem exists_transverseOffset (hP : WeightProjectionStatement.{w'}) :
    ∃ ξ : A.E, IsTransverseOffset A.R (A.Rr'.subtorusSpace A.V'.f)
      (A.Rr.subtorusSpace A.V.f) ξ :=
  (hP A.R (A.Rr.subtorusSpace A.V.f) (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R')
    A.rootSet A.leviSpace A.central (centralSpace_le_of_isLeviSpace A.leviSpace')
    A.subtorusSpace_le).1

/-- **The weight formula of §4.4 for the actual objects** (Waldspurger, pp. 143–147). Take an
actual arrangement, a transverse offset `ξ`, actual heights on `G` and on `D`, and for every
Levi space `L'` of `𝔞_R` the Levi subgroup `L_{Q_{L'}}` of the face `Q_{L'}` chosen by `ξ`. Then
there are actual heights on each `L_{Q_{L'}}` such that, for `x ∈ D(F)` whose two heights are
positive orthogonal sets and every decomposition `x = l_{L'} u_{L'} k_{L'}` along each face,
`v_M̃(x) = Σ_{L'} d^G̃_R(M̃, L') v^{L_{Q_{L'}}}_R(l_{L'})`. -/
theorem twistedWeight_eq_sum_leviWeight (hF : LeviFaceHeightStatement.{u, v, w, w'})
    (hW : WeightHullStatement.{w'}) (hP : WeightProjectionStatement.{w'})
    {ξ : A.E}
    (hξ : IsTransverseOffset A.R (A.Rr'.subtorusSpace A.V'.f) (A.Rr.subtorusSpace A.V.f) ξ)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1)
    (CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f))
    (hCH : CH.IsActual L A.Rr' A.V' A.Rr A.V)
    (FLv : ∀ L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f), FaceLevi A.Rr A.V
      (descentSection A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R') ξ L'))
    (UL : ∀ L' (hL' : L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f)),
      TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints (FLv L' hL').group))))
    (hKL : ∀ L' hL', (UL L' hL').K = UD.K.comap (rationalPoints.map (FLv L' hL').incl))
    (hoL : ∀ L' hL', (UL L' hL').origin = 1) :
    ∃ FL : ∀ L' (hL' : L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f)),
        LeviFaceHeightData CH.centralizer
          (descentSection A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R') ξ L')
          (TwistedSpace.ofAut (MulEquiv.refl _)) (UL L' hL'),
      (∀ L' hL', (FL L' hL').IsActual (FLv L' hL')) ∧
      ∀ x : rationalPoints P.D,
        IsPositiveOrthogonalSet A.R' (A.Rr'.subtorusSpace A.V'.f)
          (-CH.twisted.height (CH.j x)) →
        IsPositiveOrthogonalSet A.R (A.Rr.subtorusSpace A.V.f) (-CH.centralizer.height x) →
        ∀ (l : ∀ L' hL', rationalPoints (FLv L' hL').group)
          (u k : ∀ L', L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f) → rationalPoints P.D),
          (∀ L' hL', u L' hL' ∈ (FL L' hL').N ∧ k L' hL' ∈ UD.K ∧
            x = (FL L' hL').j (l L' hL') * u L' hL' * k L' hL') →
          twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (CH.twisted.height (CH.j x)) =
            ∑ L' ∈ (leviSpaces A.R (A.Rr.subtorusSpace A.V.f)).attach,
              (dDescent (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R')
                  (A.Rr.subtorusSpace A.V.f) L'.1 : ℂ) *
                twistedWeight (leviRoots A.R (descentSection A.R (A.Rr'.subtorusSpace A.V'.f)
                    (centralSpace A.R') ξ L'.1)) (A.Rr.subtorusSpace A.V.f)
                  ((FL L'.1 L'.2).levi.height (l L'.1 L'.2)) := by
  obtain ⟨-, -, -, -, -, -, hamb, hemb, hθ, hpair, hN, -, -⟩ := hCH
  choose FL hFL hwt using fun L' (hL' : L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f)) =>
    leviWeight_eq_of_faceLevi hF UD hK ho A.Rr A.V CH.centralizer hamb hemb hθ hpair hN
      A.rootSet (FLv L' hL') (UL L' hL') (hKL L' hL') (hoL L' hL')
  refine ⟨FL, hFL, fun x hH' hH l u k hdec => ?_⟩
  rw [CH.twistedWeight_eq_descentWeight hW hP A.rootSet' A.leviSpace' A.rootSet A.leviSpace
    A.subtorusSpace_le A.central hξ x hH' hH, descentWeight, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun L' _ => ?_
  obtain ⟨hu, hk, hx⟩ := hdec L'.1 L'.2
  rw [hx]
  exact congrArg _ (hwt L'.1 L'.2 (l L'.1 L'.2) (u L'.1 L'.2) hu (k L'.1 L'.2) hk)

end CentralizerArrangement

end Arrangement

/-- **Existence of the actual root arrangements** (Waldspurger §4.3, p. 142). For every
prime-to-`p` point of the twisted hyperspecial Levi coset with connected centralizer `D`, every
model of `D` in good position and every Levi subgroup `R` of `D` with `T* ⊆ R ⊆ M_η`, there is a
`CentralizerArrangement`: one Euclidean space realizing the relative roots of `G̃` and of `D`
compatibly with `𝔞_M̃ ⊆ 𝔞_R`, as root systems with `𝔞_M̃` and `𝔞_R` Levi spaces. -/
def CentralizerArrangementStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C),
    Nonempty (CentralizerArrangement.{u, v, w, w'} L)

section Exists

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P}

/-- **The actual data of §4.3 exist together.** From the existence statements for the
arrangements and for the heights: an actual arrangement, an admissible section `ξ` and actual
heights on `G` and on `D` such that the lemma of p. 143 holds at every `x ∈ D(F)` whose two
heights are positive orthogonal sets. -/
theorem exists_actual_descentWeight (hArr : CentralizerArrangementStatement.{u, v, w, w'})
    (hHt : CentralizerHeightStatement.{u, v, w, w'}) (hW : WeightHullStatement.{w'})
    (hP : WeightProjectionStatement.{w'}) (L : CentralizerLevi C)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1) :
    ∃ (A : CentralizerArrangement.{u, v, w, w'} L) (ξ : A.E),
      IsTransverseOffset A.R (A.Rr'.subtorusSpace A.V'.f) (A.Rr.subtorusSpace A.V.f) ξ ∧
      ∃ CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
          (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
          (A.Rr.subtorusSpace A.V.f), CH.IsActual L A.Rr' A.V' A.Rr A.V ∧
        ∀ x : rationalPoints P.D,
          IsPositiveOrthogonalSet A.R' (A.Rr'.subtorusSpace A.V'.f)
            (-CH.twisted.height (CH.j x)) →
          IsPositiveOrthogonalSet A.R (A.Rr.subtorusSpace A.V.f) (-CH.centralizer.height x) →
          twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (CH.twisted.height (CH.j x)) =
            descentWeight A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R')
              (A.Rr.subtorusSpace A.V.f) ξ (CH.centralizer.height x) := by
  obtain ⟨A⟩ := hArr T P C L
  obtain ⟨ξ, hξ⟩ := A.exists_transverseOffset hP
  obtain ⟨CH, hCH, hwt⟩ := twistedWeight_eq_descentWeight_of_centralizerHeight hHt hW hP L UD
    hK ho A.Rr' A.V' A.Rr A.V A.g A.compat A.vector_eq A.orthogonal A.rootSet' A.leviSpace'
    A.rootSet A.leviSpace A.central hξ
  exact ⟨A, ξ, hξ, CH, hCH, hwt⟩

end Exists

end Langlands.Endoscopy.Weighted
