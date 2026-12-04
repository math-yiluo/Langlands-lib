import Langlands.Correspondence.Laumon.ConstantSupportedClass

/-!
# Comparison of invertible supported adjoints

A supported class whose exceptional adjoint is an isomorphism remains so
under invertible exceptional exchange. Two such classes on the same
support differ by a unit endomorphism acting on the support.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {A B X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {a : A ⟶ X} {b : B ⟶ Y} {r : A ⟶ B} {d : X ⟶ Y}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])

set_option backward.isDefEq.respectTransparency false in
/-- Invertible exceptional exchange preserves invertibility of a supported adjoint. -/
theorem isIso_homEquiv_supportedClassPullbackFromPoint (sq : IsPullback r a b d)
    (T : D[(point k)]) (z : R[b].obj unit(B) ⟶ L[toPoint Y].obj T)
    [IsIso ((A[b].homEquiv unit(B) (L[toPoint Y].obj T)) z)]
    [IsIso (upperShriekBaseChange ℓ sq (L[toPoint Y].obj T))] :
    IsIso ((A[a].homEquiv unit(A) (L[toPoint X].obj T))
      (supportedClassPullbackFromPoint ℓ T sq z)) := by
  rw [supportedClassPullbackFromPoint_apply, Adjunction.homEquiv_naturality_right,
    homEquiv_supportedClassPullback]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A class is obtained from a class with invertible adjoint by an endomorphism of its
support unit. -/
theorem exists_map_unitEnd_comp_eq_of_isIso_adjoint {M : D[X]}
    (z w : R[a].obj unit(A) ⟶ M) [IsIso ((A[a].homEquiv unit(A) M) w)] :
    ∃ s : unit(A) ⟶ unit(A), z = R[a].map s ≫ w := by
  let e := A[a].homEquiv unit(A) M
  refine ⟨e z ≫ inv (e w), e.injective ?_⟩
  simp only [e, Adjunction.homEquiv_naturality_left, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.isIso_homEquiv_supportedClassPullbackFromPoint
