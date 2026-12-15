import Langlands.Covering.KazhdanPatterson.KPRankTwoCompatibleCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoCorootPath
import Langlands.Global.AdelicWavePacketCentreCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
open Module Langlands.Analysis
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "idxA" => familyIndex (Fam)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f

/-- A compatible Levi measure and a normalized weight on full real parameter coordinates. -/
structure LeviChart where
  measure : Measure (AdelicGroupPoints F M[J])
  haar : measure.IsHaarMeasure
  compat : IsIwasawaCompatibleMeasure K (hK J).isCompact p[J] u[J] l[J] measure
  n : ℕ
  e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[J]
  β : (Fin n → ℝ) → ℝ
  weight : Continuous β ∧ HasCompactSupport β ∧ ∫ y, β y = 1

include hν in
/-- The Levi projections are independent of the choices of Haar measure and chart. -/
theorem exists_leviProjections :
    ∃ proj : ∀ S : AI, P[S] ⟶ M[S], ∀ S, l[S] ≫ proj S = 𝟙 _ := by
  have h (S : AI) : ∃ π : P[S] ⟶ M[S], l[S] ≫ π = 𝟙 _ := by
    let r := (Fam).standardPresentation (idxA S)
    let : Fintype (relativeWeylGroup r.data.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
    exact leviProjectionExistence F G P[S] M[S] _ _ p[S] u[S] l[S] ((Fam).a (idxA S)) r
      ((Fam).isSplitTorus_splitComponent (idxA S)) (Fam).isSplitTorus_torus hG ((Fam).isUnipotentRadical (idxA S))
  exact Classical.axiomOfChoice h

include hν in
/-- Extend an already chosen inducing chart at one parabolic to all standard targets. -/
theorem extend_leviChart (hk : IsMaximalCompactSubgroup F G K) (C : LeviChart hG hi J hK) :
    ∃ L : ∀ S : AI, LeviChart hG hi S hK, L J = C := by
  have h (S : AI) : Nonempty (LeviChart hG hi S hK) := by
    let r := (Fam).standardPresentation (idxA S)
    let : Fintype (relativeWeylGroup r.data.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
    obtain ⟨measure, hμ, hc⟩ := wavePacketIwasawaCompatibleMeasureExistence F G P[S] M[S] _ _ p[S]
      u[S] l[S] ((Fam).a (idxA S)) r ((Fam).isSplitTorus_splitComponent (idxA S))
      (Fam).isSplitTorus_torus hG ((Fam).isUnipotentRadical (idxA S)) K (hK S) hk
    let : FiniteDimensional ℂ (ComplexCharacterParameter F P[S]) := finiteDimensional_complexCharacterParameter r hG
    let : FiniteDimensional ℝ (RealCharacterParameter F P[S]) :=
      ImaginaryAxis.finiteDimensional_real (X := rationalCharacters P[S])
    let : Module.Free ℝ (RealCharacterParameter F P[S]) := Module.Free.of_divisionRing ℝ _
    let n := finrank ℝ (RealCharacterParameter F P[S])
    obtain ⟨β, hβ⟩ := BoundedWavePacket.exists_weight n
    exact ⟨⟨measure, hμ, hc, n, (Module.finBasis ℝ (RealCharacterParameter F P[S])).equivFun.symm, β, hβ⟩⟩
  exact ⟨Function.update (fun S => Classical.choice (h S)) J C, Function.update_self ..⟩

/-- Central basis, section and Haar disintegration, including the quotient coordinate map. -/
structure CentreChart where
  m : ℕ
  c : Fin m → V T
  independent : LinearIndependent ℝ c
  span : Submodule.span ℝ (Set.range c) = relativeCentralDirections i
  measure : Measure (normOneSubgroup F G)
  haar : measure.IsHaarMeasure
  s : (Fin m → ℝ) → H
  log : ∀ y (χ : rationalCharacters G), characterLog F G (s y) χ =
    pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ j, y j • c j)
  disintegrate : ∀ f : C_c(H, ℂ), ∫ g, f g ∂(Measure.haar : Measure H) =
    ∫ y, ∫ x, f ((x : H) * s y) ∂measure ∂(volume : Measure (Fin m → ℝ))
  coord : ((Fin m → ℝ) × NormOneRationalQuotient F G) ≃ₜ RationalQuotient F G
  point : ∀ y q, coord (y, q) = LeftCosetSpace.mk (rationalSubgroup F G) ((q.out : H) * s y)
  preserve : MeasurePreserving coord ((volume : Measure (Fin m → ℝ)).prod
    (LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) measure)) (rationalQuotientHaarMeasure F G)

include hG hi in
/-- A central chart with the same norm-one Haar measure in both disintegrations. -/
theorem exists_centreChart : Nonempty (CentreChart (F := F) (i := i)) := by
  have hT := hi.isSplitSubtorus.1
  let : Module.Finite ℝ (V T) := hT.finite_realCocharacterSpace
  let : Module.Free ℝ (relativeCentralDirections i) := Module.Free.of_divisionRing ℝ _
  let m := finrank ℝ (relativeCentralDirections i)
  let bd := Module.finBasis ℝ (relativeCentralDirections i)
  let cd (j : Fin m) := (bd j : V T)
  have hcd : LinearIndependent ℝ cd :=
    bd.linearIndependent.map' (relativeCentralDirections i).subtype (Submodule.ker_subtype _)
  have hcdSpan : Submodule.span ℝ (range cd) = relativeCentralDirections i :=
    (Submodule.span_range_subtype_eq_top_iff _ (fun j => (bd j).2)).mp bd.span_eq
  obtain ⟨fZ, aZ, hfZ, hlog, μ₁, hμ₁, hHaar, coord, hH, hHmeas⟩ :=
    wavePacketCentreCoordinates F G hG T i hi m bd
  let Z := RestrictionSplitCentre.canonicalTorus F G
  let iZ := RestrictionSplitCentre.canonicalComponent F G
  let sZ (y : Fin m → ℝ) := PositiveRealTorus.positivePointMap F G Z iZ (aZ y)
  have hsZ (y : Fin m → ℝ) : sZ y = AdelicGroupPoints.map F Z.toGrp G (CommGroupScheme.groupHom fZ ≫ i) (aZ y) := by
    change AdelicGroupPoints.map F Z.toGrp G iZ (aZ y).val = AdelicGroupPoints.map F Z.toGrp G (CommGroupScheme.groupHom fZ ≫ i) (aZ y).val
    rw [hfZ]
  have hslog (y : Fin m → ℝ) (χ : rationalCharacters G) : characterLog F G (sZ y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ j, y j • cd j) := by
    rw [hsZ, InducedInnerProductIntegrable.map_comp_apply, characterLog_map, hlog y]
    rfl
  exact ⟨⟨m, cd, hcd, hcdSpan, μ₁, hμ₁, sZ, hslog, hHaar, coord, hH, hHmeas⟩⟩

end Langlands.KazhdanPatterson.RankTwoMoments
