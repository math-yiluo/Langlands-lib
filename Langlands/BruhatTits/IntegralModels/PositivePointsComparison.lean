import Langlands.BruhatTits.IntegralModels.PositiveProP
import Langlands.BruhatTits.IntegralModels.FiniteReductiveQuotient
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.Torus.RelativeQuotient
import Langlands.GroupScheme.Rational.ReductiveSolvableTorus
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.Rational.TorusPointsPSubgroups

/-! # Comparing positive subgroups of two models with the same integral points

Let `D₁` and `D₂` be relative-component model data of the same group `G` over the valuation
ring of a nonarchimedean local field `F`, with the same neutral integral points `G^0(𝒪)`, and
let `Q₁`, `Q₂` be reductive quotients of their neutral special fibres. Each positive subgroup
`G(F)^{0+}` is pro-p for the residue characteristic `p`, and it is the kernel of the reduction
`G^0(𝒪) → Gred(𝓀)` for its own model. If neither finite group `Gred(𝓀)` has a nontrivial
p-subgroup, the image of each positive subgroup in the other quotient is trivial, so the two
positive subgroups coincide and the two finite quotients have the same number of points.

The p-subgroup hypothesis holds when the reductive quotient is a torus. This is the case for
every reductive quotient of a model of a commutative group: the model group is commutative
(`IntegralModel.isCommMonObj_group`), hence so are its special fibre and the fppf quotient of
the special fibre, and a commutative connected reductive group is a torus.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BruhatTits.IntegralModels

open GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

section Commutative

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))}

namespace SpecialFibreQuotientData

variable {D : RelativeComponentModelData R K G} (Q : SpecialFibreQuotientData D)

/-- A reductive quotient of the neutral special fibre of a model of a commutative group is a
torus. -/
theorem isTorus_quotient_of_isCommMonObj [IsCommMonObj G.X] (hQ : Q.IsReductiveQuotient) :
    IsTorus Q.quotient := by
  have : IsCommMonObj D.neutral.group.X := D.neutral.isCommMonObj_group
  have : IsCommMonObj D.neutral.specialFibre.X := inferInstanceAs
    (IsCommMonObj ((baseChange (IntegralModel.residueBaseMap R)).obj D.neutral.group).X)
  have : Flat Q.projection.hom.hom.left := hQ.2.1.1
  have : Surjective Q.projection.hom.hom.left := hQ.2.1.2.1
  have : LocallyOfFinitePresentation Q.projection.hom.hom.left := hQ.2.1.2.2.1
  have hsol : IsSolvableGroupScheme Q.quotient := by
    have h := isSolvableGroupScheme_of_commutative
      (T := commGroupSchemeTargetOfFppfHom Q.projection)
    rwa [commGroupSchemeTargetOfFppfHom_toGrp] at h
  exact hQ.2.2.isTorus_of_isSolvableGroupScheme hsol

end SpecialFibreQuotientData

end Commutative

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

namespace SpecialFibreQuotientData

/-- For a model of a commutative group, the residue-field points of a reductive quotient of
the neutral special fibre have no nontrivial p-subgroup, `p` the residue characteristic. -/
theorem eq_bot_of_isPGroup_of_isCommMonObj [IsCommMonObj G.X]
    {D : RelativeComponentModelData 𝒪[F] F G} (Q : SpecialFibreQuotientData D)
    (hQ : Q.IsReductiveQuotient) (H : Subgroup (rationalPoints Q.quotient))
    (hH : IsPGroup (ringChar 𝓀[F]) H) : H = ⊥ := by
  have : IsAffine Q.quotient.X.left := isAffine_of_isAffineHom Q.quotient.X.hom
  have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  have : CharP 𝓀[F] (ringChar 𝓀[F]) := ringChar.charP 𝓀[F]
  exact eq_bot_of_isPGroup_of_isTorus (ringChar 𝓀[F])
    (Q.isTorus_quotient_of_isCommMonObj hQ) H hH

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D₁ D₂ : RelativeComponentModelData 𝒪[F] F G}
  (Q₁ : SpecialFibreQuotientData D₁) (Q₂ : SpecialFibreQuotientData D₂)

/-- If the neutral integral points of `D₁` lie in those of `D₂` and the residue-field points
of `Q₂` have no nontrivial p-subgroup, then the positive subgroup of `Q₁` lies in that of
`Q₂`: the pro-p group `G(F)^{0+}` of `Q₁` has p-group image under the reduction of `D₂`,
whose kernel is open. -/
theorem positivePoints_le_of_forall_isPGroup
    (hrad₁ : IsUnipotentRadical Q₁.radicalInclusion)
    (hQ₂ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range Q₂.radicalInclusion)
      Q₂.projection)
    (hle : D₁.neutral.integralPoints ≤ D₂.neutral.integralPoints)
    (hp : ∀ H : Subgroup (rationalPoints Q₂.quotient), IsPGroup (ringChar 𝓀[F]) H → H = ⊥) :
    Q₁.positivePoints ≤ Q₂.positivePoints := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have hP := Q₁.localField_isProP_positivePoints hrad₁
  have hle₁ : Q₁.positivePoints ≤ D₂.neutral.integralPoints :=
    Q₁.positivePoints_le_integralPoints.trans hle
  let f : Q₁.positivePoints →* rationalPoints Q₂.quotient :=
    Q₂.parahoricReduction.comp (Subgroup.inclusion hle₁)
  have hcont : Continuous (Subgroup.inclusion hle₁) :=
    continuous_subtype_val.subtype_mk _
  have hopen : IsOpen (f.ker : Set Q₁.positivePoints) :=
    Q₂.localField_isOpen_ker_parahoricReduction.preimage hcont
  let N : OpenNormalSubgroup Q₁.positivePoints :=
    { toSubgroup := f.ker
      isOpen' := hopen
      isNormal' := inferInstance }
  have hr : f.range = ⊥ :=
    hp _ ((hP.isPGroup N).of_equiv (QuotientGroup.quotientKerEquivRange f))
  intro g hg
  have hf : f ⟨g, hg⟩ ∈ f.range := ⟨_, rfl⟩
  rw [hr, Subgroup.mem_bot] at hf
  have hk : Subgroup.inclusion hle₁ ⟨g, hg⟩ ∈ Q₂.parahoricReduction.ker := hf
  rw [Q₂.ker_parahoricReduction hQ₂, Subgroup.mem_subgroupOf] at hk
  exact hk

/-- Two reductive quotients for model data with the same neutral integral points, neither
of whose residue-field points has a nontrivial p-subgroup, have the same positive
subgroup. -/
theorem positivePoints_eq_of_forall_isPGroup
    (hQ₁ : Q₁.IsReductiveQuotient) (hQ₂ : Q₂.IsReductiveQuotient)
    (heq : D₁.neutral.integralPoints = D₂.neutral.integralPoints)
    (hp₁ : ∀ H : Subgroup (rationalPoints Q₁.quotient), IsPGroup (ringChar 𝓀[F]) H → H = ⊥)
    (hp₂ : ∀ H : Subgroup (rationalPoints Q₂.quotient), IsPGroup (ringChar 𝓀[F]) H → H = ⊥) :
    Q₁.positivePoints = Q₂.positivePoints :=
  le_antisymm
    (positivePoints_le_of_forall_isPGroup Q₁ Q₂ hQ₁.1 hQ₂.2.1 heq.le hp₂)
    (positivePoints_le_of_forall_isPGroup Q₂ Q₁ hQ₂.1 hQ₁.2.1 heq.ge hp₁)

/-- Under the hypotheses of `positivePoints_eq_of_forall_isPGroup`, the two finite groups
`Gred(𝓀)` have the same number of elements: both are the index of the common positive
subgroup in the common neutral integral points. -/
theorem card_quotientPoints_eq_of_forall_isPGroup
    (hQ₁ : Q₁.IsReductiveQuotient) (hQ₂ : Q₂.IsReductiveQuotient)
    (heq : D₁.neutral.integralPoints = D₂.neutral.integralPoints)
    (hp₁ : ∀ H : Subgroup (rationalPoints Q₁.quotient), IsPGroup (ringChar 𝓀[F]) H → H = ⊥)
    (hp₂ : ∀ H : Subgroup (rationalPoints Q₂.quotient), IsPGroup (ringChar 𝓀[F]) H → H = ⊥) :
    Nat.card (rationalPoints Q₁.quotient) = Nat.card (rationalPoints Q₂.quotient) := by
  rw [← Q₁.localField_index_positivePoints_subgroupOf hQ₁.1 hQ₁.2.1,
    ← Q₂.localField_index_positivePoints_subgroupOf hQ₂.1 hQ₂.2.1,
    positivePoints_eq_of_forall_isPGroup Q₁ Q₂ hQ₁ hQ₂ heq hp₁ hp₂, heq]

end SpecialFibreQuotientData

end LocalField

end Langlands.BruhatTits.IntegralModels
