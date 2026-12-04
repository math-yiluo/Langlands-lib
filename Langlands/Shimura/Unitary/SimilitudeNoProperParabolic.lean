import Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.GroupScheme.Dynamic.ImproperParabolic
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityStatement
import Langlands.GroupScheme.Rational.ParabolicFunctorCocharacter
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # The division similitude group has no proper rational parabolic subgroup

Let `A` be a finite-dimensional algebra over an infinite field `k` in which every nonzero element
is a unit, with an involution `σ`, and let `G` be the similitude group scheme of `σ`. Every
cocharacter of `G` factors through the central scalar torus, so it is central and its dynamic
parabolic `P_G(χ)` is all of `G`. If moreover `G` is connected reductive, every rational parabolic
of `G` is a dynamic parabolic, so `G` has no proper rational parabolic subgroup
(`isEmpty_properRationalParabolic`). The connected reductive hypothesis is needed: for a
commutative `A` with `σ = id` the group need not be connected, and its scalar torus can be a proper
rational parabolic.

For a division datum `D` whose similitude group `GG` is connected reductive, the cuspidal subspace
of `L²(A_G GG(ℚ) \ GG(𝔸))` is therefore the whole space
(`canonicalFullAEL2CuspidalSubmodule_eq_top`).

See `SimilitudeNoProperParabolic.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {k A : Type} [Field k] [Ring A] [Algebra k A]
  {d : ℕ} (b : Module.Basis (Fin d) k A) (σ : AlgebraInvolution k A)
  [Nontrivial A] [Infinite k]

/-- Every cocharacter of the division similitude group is central. -/
theorem isCentral_cocharacter (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ groupScheme b σ) : IsCentral χ := by
  obtain ⟨f, hf⟩ := exists_factor_scalarTorus b σ hdiv isSplitTorus_gm χ
  rw [← hf]
  exact (scalarTorus_isCentral b σ).comp f

/-- Every dynamic parabolic of the division similitude group is the whole group. -/
theorem dynamicParabolic_eq_top (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ groupScheme b σ) :
    Dynamic.parabolic χ = ⊤ :=
  Dynamic.parabolic_eq_top_of_centralizer χ
    ((isCentral_iff_dynamicCentralizer_eq_top χ).1 (isCentral_cocharacter b σ hdiv χ))

/-- Every rational parabolic subgroup functor of a connected reductive division similitude
group is the whole group. -/
theorem parabolicFunctor_eq_top (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG : IsConnectedReductive (groupScheme b σ))
    (P : ParabolicFunctor (groupScheme b σ)) : P.val = ⊤ := by
  obtain ⟨χ, hχ⟩ := P.property.exists_dynamicCocharacter parabolicDynamic.{0} hG
  rw [← hχ]
  exact dynamicParabolic_eq_top b σ hdiv χ

/-- A connected reductive division similitude group has no proper rational parabolic
subgroup functor. -/
theorem isEmpty_properRationalParabolic (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG : IsConnectedReductive (groupScheme b σ)) :
    IsEmpty (ProperRationalParabolic (groupScheme b σ)) :=
  ⟨fun P => P.2 (parabolicFunctor_eq_top b σ hdiv hG P.1)⟩

end Langlands.Shimura.AlgebraInvolution.SchemeModel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.GroupScheme Langlands.Global Langlands.Global.RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- For a division datum, the similitude group `GG` has no proper rational parabolic subgroup
functor. -/
theorem isEmpty_properRationalParabolic (hD : D.IsDivision)
    (hG : IsConnectedReductive D.rationalGroupScheme) :
    IsEmpty (ProperRationalParabolic D.rationalGroupScheme) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  exact AlgebraInvolution.SchemeModel.isEmpty_properRationalParabolic D.rationalBasis
    D.rationalInvolution hD hG

/-- For a division datum, every vector of `L²(A_G GG(ℚ) \ GG(𝔸))` is cuspidal: the cuspidal
subspace is the whole space. -/
theorem canonicalFullAEL2CuspidalSubmodule_eq_top (hD : D.IsDivision)
    (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme) :
    canonicalFullAEL2CuspidalSubmodule ℚ D.rationalGroupScheme centralSplitTorusCharacter hPD hG =
      ⊤ := by
  have := D.isEmpty_properRationalParabolic hD hG
  refine eq_top_iff.2 fun φ _ => ?_
  rw [mem_canonicalFullAEL2CuspidalSubmodule]
  exact fun P => isEmptyElim P

end Langlands.Shimura.CentralSimpleUnitaryData
