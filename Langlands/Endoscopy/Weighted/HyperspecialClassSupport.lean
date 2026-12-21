import Langlands.Endoscopy.Weighted.HyperspecialTwistIndex
import Langlands.Endoscopy.Weighted.InducedRegular
import Langlands.Endoscopy.Weighted.JordanSupport

/-! # Support on the twists meeting the intersected hyperspecial coset -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme CharZeroLocalField

universe u v w t e l a b

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type a} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- Rational points of the twisted Levi inside the ambient space. The map on
the twisted space is used only on the rational coset of the origin. -/
structure RationalLevi (P : InducedRegular.{u,v,w,t,e,l} F) (T : HyperspecialTwistData M B) where
  f : rationalPoints G →* P.R.G
  injective : Function.Injective f
  image : f.range = P.M
  intersection : M.integralPoints = P.R.measure.K.comap f
  point : X → P.R.X
  faithful : Set.InjOn point (twistedCoset B (twistRationalMap F G).range T.origin)
  origin : point T.origin = P.R.point
  left : ∀ g x, x ∈ twistedCoset B (twistRationalMap F G).range T.origin →
    point (B.left (twistRationalMap F G g) x) = P.R.space.left (f g) (point x)
  right : ∀ g x, x ∈ twistedCoset B (twistRationalMap F G).range T.origin →
    point (B.right x (twistRationalMap F G g)) = P.R.space.right (point x) (f g)

/-- The Iwasawa and integral projection properties in the good position
of the hyperspecial subgroup, with a realization for Jordan decomposition. -/
structure AmbientUnitPosition (P : InducedRegular.{u,v,w,t,e,l} F)
    {H : Type b} [Group H] [TopologicalSpace H] (i : P.R.G →* H) (k : P.R.X → H) where
  realization : TwistedRealization P.R.space i k
  power : ∃ δ ∈ P.R.coset, HasPrimeToPowerIn (residueChar F) (k δ) (P.R.measure.K.map i)
  U : Subgroup P.R.G
  stableU : P.R.space.right P.R.point '' (U : Set P.R.G) ⊆ twistedCoset P.R.space U P.R.point
  stableM : P.R.space.right P.R.point '' (P.M : Set P.R.G) ⊆ twistedCoset P.R.space P.M P.R.point
  normalizes : ∀ m ∈ P.M, ∀ u ∈ U, m * u * m⁻¹ ∈ U
  iwasawa : ∀ g : P.R.G, ∃ z ∈ P.R.measure.K, ∃ u ∈ U, ∃ m ∈ P.M, g = z * u * m
  projection : ∀ u ∈ U, ∀ m ∈ P.M, u * m ∈ P.R.measure.K → m ∈ P.R.measure.K

/-- The rational Levi chart preserves conjugation and detects its unit.
If an ambient conjugate of a member meets the hyperspecial coset, the
twist of its prime-to-`p` part survives. -/
def HyperspecialClassSupportStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (P : InducedRegular.{u,v,w,t,e,l} F)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := twistRationalMap F G
    ∀ {X : Type a} {B : TwistedSpace (G.affinePoints A) X} {T : HyperspecialTwistData M B}
      (L : RationalLevi P T),
    let C := twistedCoset B j.range T.origin
    L.point '' C = twistedCoset P.R.space P.M P.R.point ∧
    (∀ x ∈ C, L.point x ∈ P.R.coset ↔ x ∈ T.unit) ∧
    (∀ x ∈ C, ∀ g : rationalPoints G, B.conj (j g) x ∈ C ∧
      L.point (B.conj (j g) x) = P.R.space.conj (L.f g) (L.point x)) ∧
    ∀ {H : Type b} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (i : P.R.G →* H) (k : P.R.X → H), Nonempty (AmbientUnitPosition P i k) →
    (∀ δ ∈ P.R.coset, HasPrimeToPowerIn (residueChar F) (k δ) (P.R.measure.K.map i)) ∧
    ∀ y ∈ twistLocus Γ ⊤ T.I, ∀ δ u,
      IsTwistedJordan (residueChar F) P.R.space k δ (L.point (B.conj y⁻¹ T.base)) u →
      (∃ h, P.R.space.conj h δ ∈ P.R.coset) → twistSurvives Γ B ⊤ T.base T.unit y


end Langlands.Endoscopy.Weighted.Unramified
