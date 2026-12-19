import Langlands.Endoscopy.Weighted.CentralizerArrangement

/-! # Positivity of the actual Iwasawa heights in the centralizer descent

Arthur's lemma that the negative Iwasawa heights `{-H_P(x)}` form a positive orthogonal set,
stated for the actual heights of Waldspurger §4.3 on `G̃` and on the connected centralizer `D`,
and its consequence for the lemma of p. 143. -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **Positivity of the actual negative heights** (Arthur, Invent. Math. 32 (1976), Lemma 3.6;
Waldspurger 2009, §4.3). For the actual root arrangements of the centralizer descent, whose inner
product is invariant under the relative Weyl groups, and for actual Iwasawa heights on `G` and on
`D`, the negative twisted heights `{-H_P̃(g)}` of every `g ∈ G(F)` form a positive orthogonal set
for `R'` in `𝔞_M̃`, and the negative heights `{-H_Q(x)}` of every `x ∈ D(F)` form a positive
orthogonal set for `R` in `𝔞_R`. -/
def CentralizerPositivityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f)),
    CH.IsActual L A.Rr' A.V' A.Rr A.V →
      (∀ g : rationalPoints G,
        IsPositiveOrthogonalSet A.R' (A.Rr'.subtorusSpace A.V'.f) (-CH.twisted.height g)) ∧
      ∀ x : rationalPoints P.D,
        IsPositiveOrthogonalSet A.R (A.Rr.subtorusSpace A.V.f) (-CH.centralizer.height x)

section Exists

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P}

/-- **The lemma of §4.3 for the actual heights, without positivity premises** (Waldspurger,
p. 143). Under the existence statements for the arrangements and the heights, the hull and
projection statements, and `CentralizerPositivityStatement`, there are an actual arrangement,
an admissible section `ξ` and actual heights such that at every `x ∈ D(F)` the twisted weight
of `x` equals the descent weight at the height of `x` in `D`. -/
theorem exists_actual_descentWeight_of_positivity
    (hPos : CentralizerPositivityStatement.{u, v, w, w'})
    (hArr : CentralizerArrangementStatement.{u, v, w, w'})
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
          twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (CH.twisted.height (CH.j x)) =
            descentWeight A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R')
              (A.Rr.subtorusSpace A.V.f) ξ (CH.centralizer.height x) := by
  obtain ⟨A, ξ, hξ, CH, hCH, hwt⟩ :=
    exists_actual_descentWeight hArr hHt hW hP L UD hK ho
  have hpos := hPos T P C L A UD CH hCH
  exact ⟨A, ξ, hξ, CH, hCH, fun x => hwt x (hpos.1 (CH.j x)) (hpos.2 x)⟩

/-- **The descent formula of §4.3 for the actual heights, without positivity premises**
(Waldspurger, p. 143). Under `CentralizerPositivityStatement`, the formula
`v_M̃(x) = Σ_{L'} d^G̃_R(M̃, L') v^{L_{Q_{L'}}}_R(l_{L'})` of
`CentralizerArrangement.twistedWeight_eq_sum_leviWeight` holds at every `x ∈ D(F)`. -/
theorem CentralizerArrangement.twistedWeight_eq_sum_leviWeight_of_positivity
    (hPos : CentralizerPositivityStatement.{u, v, w, w'}) {L : CentralizerLevi C}
    (A : CentralizerArrangement.{u, v, w, w'} L) (hF : LeviFaceHeightStatement.{u, v, w, w'})
    (hW : WeightHullStatement.{w'}) (hP : WeightProjectionStatement.{w'}) {ξ : A.E}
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
  obtain ⟨FL, hFL, hwt⟩ :=
    A.twistedWeight_eq_sum_leviWeight hF hW hP hξ UD hK ho CH hCH FLv UL hKL hoL
  have hpos := hPos T P C L A UD CH hCH
  exact ⟨FL, hFL, fun x => hwt x (hpos.1 (CH.j x)) (hpos.2 x)⟩

end Exists

end Langlands.Endoscopy.Weighted
