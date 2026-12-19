import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompleted
import Langlands.Endoscopy.Weighted.HenselianFixedCoset
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeCentralizerReductive
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedIntegersProof
import Langlands.BaseChange.Unitary.LangGeneralLinear
import Langlands.BaseChange.TameHoweFactorization

/-! # Fixed cosets over the completed maximal unramified extension

The ring of integers of the completed maximal unramified extension `L` of a non-archimedean
local field is a strictly Henselian discrete valuation ring, and the neutral fixed group is
stable under extension of the base field, so the fixed-coset assertion over `L` is an instance
of the one over strictly Henselian valuation rings. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison IsLocalRing
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion ValuativeRel

universe u

section FixedBaseChange

variable {k K : Type u} [Field k] [Field K]

/-- The neutral component of the fixed points of an automorphism is stable under extension of
the base field: being connected with a rational point, it is geometrically connected, and the
representing subgroup and the open immersion base change. -/
theorem IsConnectedFixed.baseChange {G D : GroupScheme (Spec (CommRingCat.of k))} {α : Aut G}
    {i : D ⟶ G} (h : IsConnectedFixed α i)
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    IsConnectedFixed ((GroupScheme.baseChange b).mapAut G α)
      ((GroupScheme.baseChange b).map i) := by
  obtain ⟨hconn, C, f, j, hrep, hj, hjf⟩ := h
  let B := GroupScheme.baseChange b
  have : ConnectedSpace D.X.left := hconn
  have : IsOpenImmersion j.hom.hom.left := hj
  have : GeometricallyConnected D.X.hom :=
    Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_section D.X.hom
      η[D.X].left (Over.w η[D.X])
  refine ⟨connectedSpace_baseChange_of_geometricallyConnected D b, B.obj C, B.map f, B.map j,
    ?_, isOpenImmersion_baseChange_map b j, by rw [← B.map_comp, hjf]⟩
  change (endomorphismFixedSubgroup (B.map α.asIso.hom)).IsRepresentedBy (B.map f)
  rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
  exact hrep.baseChange b

end FixedBaseChange

section ValuedHom

variable {K E : Type u} [Field K] [Field E] [ValuativeRel K] [ValuativeRel E] [Algebra K E]
  [ValuativeExtension K E]

private theorem valuedHasExtension :
    (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E) where
  val_isEquiv_comap := by
    intro x y
    change ValuativeRel.valuation K x ≤ ValuativeRel.valuation K y ↔
      ValuativeRel.valuation E (algebraMap K E x) ≤ ValuativeRel.valuation E (algebraMap K E y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

local instance : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E) :=
  valuedHasExtension

variable {G H : GroupScheme (Spec (CommRingCat.of K))} {M : IntegralModel ↥𝒪[K] K G}
  {N : IntegralModel ↥𝒪[K] K H} {f : G ⟶ H}

/-- Extension of the integral coefficients of a homomorphism of integral models. -/
private def homBaseChangeValued (φ : M.Hom N f) :
    (M.baseChangeValued E).Hom (N.baseChangeValued E)
      ((GroupScheme.baseChange (Spec.algebraMap K E)).map f) where
  hom := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[K] ↥𝒪[E])).map φ.hom
  generic_comm := IntegralModel.baseChangeGenericIso_naturality M ↥𝒪[E] E N φ

private theorem homBaseChangeValued_isClosedSubgroup (φ : M.Hom N f)
    (hφ : IsClosedSubgroup φ.hom) : IsClosedSubgroup (homBaseChangeValued (E := E) φ).hom :=
  IsClosedSubgroup.baseChange (Spec.algebraMap ↥𝒪[K] ↥𝒪[E]) hφ

private theorem homBaseChangeValued_isIso (φ : M.Hom N f) [IsIso φ.hom] :
    IsIso (homBaseChangeValued (E := E) φ).hom :=
  Functor.map_isIso (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[K] ↥𝒪[E])) φ.hom

end ValuedHom

section Integers

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The completed unramified integers are a Henselian local ring with algebraically closed
residue field, by comparison with the adic completion of the unramified integers. -/
private theorem completed_strictHenselian :
    HenselianLocalRing ↥𝒪[CompletedField F] ∧
      IsAlgClosed (ResidueField ↥𝒪[CompletedField F]) := by
  obtain ⟨-, -, hdvr, -⟩ := completedValuation F
  have : IsDiscreteValuationRing ↥𝒪[CompletedField F] := hdvr
  obtain ⟨eI, -⟩ := completedIntegers F
  have : IsAdicComplete (maximalIdeal (Integers F)) (Integers F) :=
    BaseChange.Unitary.integers_isAdicComplete F
  have : HenselianLocalRing (Integers F) :=
    { is_henselian := fun f hf a₀ h₁ h₂ =>
        HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _) }
  have : IsAlgClosed (Residue F) := IsAlgClosure.isAlgClosed 𝓀[F]
  exact ⟨BaseChange.TameHoweFactorization.henselianLocalRing_of_ringEquiv eI.toRingEquiv,
    IsAlgClosed.of_ringEquiv (Residue F) _ (ResidueField.mapEquiv eI.toRingEquiv)⟩

end Integers

set_option hygiene false in
/-- The completed maximal unramified extension of the bound local field `F`. -/
local notation "L" => CompletedField F

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The fixed-coset assertion over the completed maximal unramified extension is the
fixed-coset assertion over strictly Henselian valuation rings, applied to its ring of
integers and to the base changes of the data from `F`. -/
theorem integralFixedCosetCompleted_of_henselian (hH : HenselianFixedCosetStatement.{u}) :
    IntegralFixedCosetCompletedStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM _ α m hm hpm hαm hf D i hi j N e hN hcl _ _L jL αL x hx
  let B := GroupScheme.baseChange (Spec.algebraMap F L)
  -- The ring of integers of `L` is a strictly Henselian discrete valuation ring.
  obtain ⟨-, -, hdvr, -⟩ := completedValuation F
  have : IsDiscreteValuationRing ↥𝒪[L] := hdvr
  obtain ⟨hhens, hclosed⟩ := completed_strictHenselian F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  -- `m` stays a unit.
  have hmL : IsUnit (m : ↥𝒪[L]) := by
    have h := (isUnit_natCast_of_coprime_residueChar hpm).map (algebraMap ↥𝒪[F] ↥𝒪[L])
    rwa [map_natCast] at h
  -- The base-changed data.
  have hGL : IsConnectedReductive (B.obj G) := IsConnectedReductive.baseChange_fieldPoint hG _
  have hML : IsReductive (M.baseChangeValued L).group := hM.baseChange _
  have hNL : IsReductive (N.baseChangeValued L).group := hN.baseChange _
  have hαL : B.mapAut G α ^ m = 1 := by rw [← map_pow, hαm, map_one]
  obtain ⟨f, hfiso⟩ := hf
  have hfL : ∃ f' : (M.baseChangeValued L).Hom (M.baseChangeValued L)
      (B.mapAut G α).asIso.hom, IsIso f'.hom :=
    ⟨homBaseChangeValued f, homBaseChangeValued_isIso f⟩
  have hiL : IsConnectedFixed (B.mapAut G α) (B.map i) := hi.baseChange _
  have hclL : IsClosedSubgroup (homBaseChangeValued (E := L) e).hom :=
    homBaseChangeValued_isClosedSubgroup e hcl
  have hxL : x⁻¹ * rationalPoints.map (B.mapAut G α).asIso.hom x ∈
      (M.baseChangeValued L).integralPoints := hx
  obtain ⟨d, k, hk, h⟩ := hH ↥𝒪[L] L (B.obj G) hGL (M.baseChangeValued L) hML (B.mapAut G α) m
    hm hmL hαL hfL (B.obj D) (B.map i) hiL (N.baseChangeValued L) (homBaseChangeValued e) hNL
    hclL x hxL
  exact ⟨d, k, hk, h⟩

end Langlands.Endoscopy.Weighted
