import Langlands.Endoscopy.Nonstandard.FullLeviTorus
import Langlands.Endoscopy.Nonstandard.FullLeviPinning
import Langlands.Endoscopy.Nonstandard.UnitRealizationSteps
import Langlands.Endoscopy.Weighted.LocalModelIntegral
import Langlands.Endoscopy.Weighted.LocalModelDirections
import Langlands.Endoscopy.Weighted.LocalModelParabolics
import Langlands.Endoscopy.Weighted.FacetInheritedTop
import Langlands.GroupScheme.Rational.IdentityParabolic
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.Ngo.GoodCharacteristicProof

/-! # The local Levi datum of the full Levi subset in characteristic zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.Weighted.FullLevi

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {Γ : Type} [Group Γ] [Finite Γ]

local notation "Ω" => SeparableClosure F

local instance fullLeviLocalAffine {E : Type} [Field E] [Algebra F E]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F E)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F E))
  infer_instance

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- In characteristic zero the order of the Weyl group of a split pinning over the separable
closure is invertible. -/
theorem isUnit_weyl [CharZero F] {G : GroupScheme (Spec (CommRingCat.of Ω))}
    [IsAffineHom G.X.hom] (q : SplitPinning G) :
    IsUnit (Nat.card q.rootDatum.weylGroup : Ω) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : Finite q.rootDatum.weylGroup := Langlands.Ngo.finite_weylGroup q.rootDatum
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- The local Levi datum at the full Levi subset: the group is its own Levi through the
identity, with one pinning over the separable closure serving for both. -/
def localLevi [CharZero F] (A : DiagramPinned F K) {π : UnramifiedQuotient F Γ}
    {σ : Γ →* A.datum.datum.Aut} (hG : IsConnectedReductive A.group)
    (B : IntegralModel ↥𝒪[F] F A.group) (hB : IsReductive B.group)
    (charts : LocalParabolics B (𝟙 A.group)) (Q : GaloisPinningData F Ω A.group)
    [IsAffineHom Q.torus.toGrp.X.hom]
    (E : RootPairing.Equiv A.datum.datum Q.toSplitPinning.rootDatum)
    (hQ : RationalKostant.Compatible π σ Q (leviCoordinates Q.toSplitPinning E)) :
    LocalLevi π σ Set.univ where
  G := A.group
  M := A.group
  ag' := isAffine_of_isAffineHom A.group.X.hom
  sg := hG.smooth
  am' := isAffine_of_isAffineHom A.group.X.hom
  redG := hG
  redM := hG
  B := B
  smooth := hB.smooth
  special := hB.isConnectedReductive_algebraMap 𝓀[F]
  i := 𝟙 A.group
  parabolics := charts
  Q := Q
  P := Q
  A := leviCoordinates Q.toSplitPinning E
  L := leviCoordinates Q.toSplitPinning E
  torus := Iso.refl Q.torus
  commutes := (Category.comp_id _).trans (Category.id_comp Q.inclusion).symm
  lattice := by
    intro χ
    change (CommGroupScheme.baseChange (algebraBaseMap F Ω)).map (𝟙 Q.torus) ≫
      (leviCoordinates Q.toSplitPinning E).weight χ = (leviCoordinates Q.toSplitPinning E).weight χ
    rw [(CommGroupScheme.baseChange (algebraBaseMap F Ω)).map_id, Category.id_comp]
  closed := by
    rw [Category.comp_id]
    exact Q.isMaximalTorus.2.1
  ambient := hQ
  levi := hQ
  weylG := isUnit_weyl Q.toSplitPinning
  weylM := isUnit_weyl Q.toSplitPinning

open SplittingFieldLift in
/-- **The full local Levi datum.** For a quasi-split pinned group with rational chamber whose
Galois action is realized by `π` and `σ`, and a reductive integral model, there are parabolic
charts, a pinning over the separable closure with compatible coordinates, such that the local Levi
datum at the full Levi subset is integral. Its pinning is conjugate over the separable closure to
the transported pinning of the group, with matching coordinates. -/
theorem exists_localLevi [CharZero F] (A : DiagramPinned F K) (π : UnramifiedQuotient F Γ)
    {σ : Γ →* A.datum.datum.Aut} (φ : Ω ≃ₐ[F] K) (hqs : IsQuasiSplit A.group)
    (hc : A.RationalChamber) (hr : Nonstandard.PrescribedDiagrams.Realization.GaloisRealizes A π σ φ)
    (B : IntegralModel ↥𝒪[F] F A.group) (hB : IsReductive B.group) :
    ∃ (charts : LocalParabolics B (𝟙 A.group)) (Q : GaloisPinningData F Ω A.group)
      (_ : IsAffineHom Q.torus.toGrp.X.hom)
      (E : RootPairing.Equiv A.datum.datum Q.toSplitPinning.rootDatum)
      (hQ : RationalKostant.Compatible π σ Q (leviCoordinates Q.toSplitPinning E)),
      (localLevi A hqs.isConnectedReductive B hB charts Q E hQ).Integral ∧
      ∃ (g : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶
          ((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).X)
        (t : (sepPin φ A.pin).toSplitPinning.torus ≅ Q.toSplitPinning.torus),
        (sepPin φ A.pin).toSplitPinning.inclusion ≫
            (((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).innerIso g).hom =
          CommGroupScheme.groupHom t.hom ≫ Q.toSplitPinning.inclusion ∧
        ∀ χ, E.weightMap χ = characterLattice.congr t ((sepDatum φ A.pin).weightMap χ) := by
  classical
  have hG := hqs.isConnectedReductive
  have : Smooth A.group.X.hom := hG.smooth
  have hs := hB.isConnectedReductive_algebraMap 𝓀[F]
  obtain ⟨T, j, hT, hj, hm, hgen, ν, hν⟩ := exists_integralTorus hG B hs
  have ht : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ B.genericIso.hom =
      CommGroupScheme.groupHom (Iso.refl _).hom ≫ B.genericTorusMap T j ≫ 𝟙 A.group := by
    rw [Category.comp_id]
    exact (Category.id_comp _).symm
  obtain ⟨charts⟩ := LocalParabolics.nonempty_of_integralTorus hG hs (i := 𝟙 A.group)
    ⟨A.group, 𝟙 _, 𝟙 _, hG.isParabolicSubgroup_id, hG.isRationalLeviSubgroup_id,
      Category.id_comp _⟩ hgen j hT (Iso.refl _) ht
  let T₀ := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T
  let t₀ := B.genericTorusMap T j
  have hGK := connectedReductiveFieldExtensionStatement F Ω A.group hG
  have hTK := GaloisPinningData.isSplitTorus_separableClosure T₀ hgen.1
  have hjK := (maximalTorusBaseChange F Ω A.group T₀ t₀ hgen.1 hgen.2.1).mp hgen
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence Ω _ hGK _ hTK _ hjK
  have : IsAffineHom T₀.toGrp.X.hom := IsClosedSubgroup.isAffineHom hgen.2.1
  let Q₀ := LocalModel.regularPinning t₀ hP ν (hν J P hP) hGK hTK hjK
  have hQ₀ := LocalModel.preserves_regularPinning t₀ hP ν (hν J P hP) hGK hTK hjK
  obtain ⟨g, t, E, hg, hE, hcomp⟩ := exists_compatibleCoordinates A.pin hc π φ hr Q₀ hQ₀
  obtain ⟨q, hq, hprim⟩ := LocalModel.primitivePinning B hB.smooth hcomp
    (LinearMap.id : Additive (lieKernel A.group Ω) →ₗ[Ω] Additive (lieKernel A.group Ω))
    Function.injective_id (fun _ _ => rfl)
  let Q : GaloisPinningData F Ω A.group := {Q₀ with pinning := q}
  have : IsAffineHom Q.torus.toGrp.X.hom := IsClosedSubgroup.isAffineHom hgen.2.1
  refine ⟨charts, Q, inferInstance, E, ⟨hq, hcomp.action⟩, ⟨⟨T, j, hT, hj, hm, Iso.refl _, ht⟩,
    fun a => hprim a, fun a => ?_⟩, g, t, hg, hE⟩
  erw [Facet.targetMapLinear_id_apply]
  exact hprim a

end Langlands.Endoscopy.Weighted.FullLevi
