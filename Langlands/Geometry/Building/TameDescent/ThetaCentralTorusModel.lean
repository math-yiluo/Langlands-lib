import Langlands.BruhatTits.IntegralModels.ReductiveQuotientExistence
import Langlands.BruhatTits.IntegralModels.ReductiveQuotientRoots
import Langlands.Geometry.Building.TameDescent.ThetaParahoricModel
import Langlands.GroupScheme.HomScheme.EquivariantSplitSourceLifting
import Langlands.GroupScheme.Rational.CharacteristicActions
import Langlands.GroupScheme.Rational.EquivariantTorusLift
import Langlands.GroupScheme.Torus.RelativeCommutativity

/-! # Equivariant lift of the central split torus of the reductive quotient -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H}

local notation "R" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "κ" => IsLocalRing.ResidueField R
local notation "bκ" => IntegralModel.residueBaseMap R

/-- A split integral torus with the lifted action, whose residue map to the
reductive quotient is central and factors every central homomorphism from a
split torus into that quotient. -/
structure CentralTorusModelData (D : RelativeComponentModelData R K H)
    (a : D.neutral.ActionLift θ) where
  quotient : SpecialFibreQuotientData D
  quotient_reductive : quotient.IsReductiveQuotient
  torus : CommGroupScheme (Spec (CommRingCat.of R))
  split : IsSplitTorus torus.toGrp
  inclusion : torus.toGrp ⟶ D.neutral.group
  closed : IsClosedSubgroup inclusion
  action : Θ →* Aut torus.toGrp
  equivariant (t : Θ) : (action t).asIso.hom ≫ inclusion =
    inclusion ≫ (a.action t).asIso.hom
  residue_central : IsCentral ((GroupScheme.baseChange bκ).map inclusion ≫ quotient.projection)
  residue_factor (S : CommGroupScheme (Spec (CommRingCat.of κ))) (j : S.toGrp ⟶ quotient.quotient) :
    IsSplitTorus S.toGrp → IsCentral j →
      ∃ f : S.toGrp ⟶ (GroupScheme.baseChange bκ).obj torus.toGrp,
        f ≫ (GroupScheme.baseChange bκ).map inclusion ≫ quotient.projection = j

set_option maxHeartbeats 1500000 in
/-- The central torus of the reductive quotient lifts equivariantly through
the residue radical and then to a split torus of the neutral model. -/
theorem nonempty_centralTorusModelData [Finite Θ]
    (hn : ¬ ringChar 𝓀[F] ∣ Nat.card Θ) (D : RelativeComponentModelData R K H)
    (a : D.neutral.ActionLift θ) :
    Nonempty (CentralTorusModelData D a) := by
  let : IsDiscreteValuationRing R := fixedFieldIntegersIsDVR_of_valuesFromBase F
    (fixedFieldValuesFromBase F)
  let : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
  let : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
  let : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).1
  let p := ringChar κ
  have hp0 : p = ringChar 𝓀[F] := (Algebra.ringChar_eq 𝓀[F] κ).symm
  let : Fact p.Prime := ⟨hp0.symm ▸ CharP.prime_ringChar 𝓀[F]⟩
  have hp : ¬ p ∣ Nat.card Θ := hp0.symm ▸ hn
  let : Fintype Θ := Fintype.ofFinite Θ
  have hnR : IsUnit (Fintype.card Θ : R) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    intro hzero
    apply hn
    rw [Nat.card_eq_fintype_card, ← CharP.cast_eq_zero_iff (𝓀[F]) (ringChar 𝓀[F])]
    apply (residueToFixedField F).injective
    rw [map_natCast, map_zero, hzero]
  obtain ⟨Q, hQ⟩ := SpecialFibreQuotientData.exists_isReductiveQuotient D
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : IsAffineHom D.neutral.specialFibre.X.hom := by
    change IsAffineHom (Limits.pullback.snd D.neutral.group.X.hom bκ)
    exact MorphismProperty.pullback_snd _ _ D.neutral.affine
  let : IsAffineHom Q.quotient.X.hom := hQ.2.2.isAffineHom
  let : Smooth Q.quotient.X.hom := hQ.2.2.smooth
  let : IsAffine D.neutral.specialFibre.X.left :=
    isAffine_of_isAffineHom D.neutral.specialFibre.X.hom
  let : IsAffine Q.quotient.X.left := isAffine_of_isAffineHom Q.quotient.X.hom
  let : IsAffineHom Q.projection.hom.hom.left := isAffineHom_of_isAffine _
  let : Smooth Q.projection.hom.hom.left := Q.projection_smooth hQ
  let : Surjective Q.projection.hom.hom.left := hQ.2.1.2.1
  let θκ := ((GroupScheme.baseChange bκ).mapAut D.neutral.group).comp a.action
  obtain ⟨qact⟩ := hQ.1.nonempty_quotientAutAction Q.projection hQ.2.1 θκ
  obtain ⟨Z, z, hz, hzmax, θZ, hzact⟩ :=
    exists_equivariant_largestCentralSplitTorus qact.action
  have hk := SpecialFibreQuotientData.hasSmoothConnectedUnipotentKernel hQ
  obtain ⟨l₀⟩ := IsTorus.nonempty_equivariantQuotientLift
    p hp Q.projection hk.2.1 hk.2.2 z hz.1.1.isTorus θZ θκ qact.action hzact
      (fun t => (qact.comp_eq t).symm)
  have heq (t : Θ) : (θZ t).asIso.hom ≫ l₀.hom =
      l₀.hom ≫ (GroupScheme.baseChange (Spec.algebraMap R κ)).map (a.action t).asIso.hom :=
    l₀.equivariant t
  obtain ⟨L, hL, θL, e, l, hl, hle, _, hlact⟩ :=
    GroupScheme.HomScheme.exists_equivariant_closed_torus_lift IsLocalRing.residue_surjective
      hnR D.neutral.group Z.toGrp hz.1.1 a.action θZ l₀.hom (l₀.isClosedSubgroup hz.1.2) heq
  let Lc := (RelativeTorus.IsTorus.of_isSplitTorus hL).commGroupScheme
  have hres : (GroupScheme.baseChange bκ).map l ≫ Q.projection = e.hom ≫ z := by
    change (GroupScheme.baseChange (Spec.algebraMap R κ)).map l ≫ _ = _
    rw [hle, Category.assoc, l₀.comp_eq]
  refine ⟨⟨Q, hQ, Lc, hL, l, hl, θL, hlact, hres.symm ▸ hz.2.comp e.hom, ?_⟩⟩
  intro S j hS hj
  obtain ⟨f, hf⟩ := hzmax S j hS hj
  refine ⟨f ≫ e.inv, ?_⟩
  rw [Category.assoc, hres, Iso.inv_hom_id_assoc, hf]

end Langlands.Geometry.Building.MaximalUnramified
