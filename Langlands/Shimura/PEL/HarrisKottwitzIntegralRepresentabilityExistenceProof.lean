import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelStatements
import Langlands.Shimura.PEL.HarrisKottwitzIntegralPrincipalRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzIntegralUniversalDescent

/-! # Existence and finiteness of the integral Harris moduli schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.Shimura.PEL
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ}


variable {j : L →+* K}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p) (P : Prerequisites.{0})
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- At sufficiently small tame level the integral moduli functor is representable,
and every representing scheme is separated and finite type over the prime-local base. -/
theorem integralRepresentabilityExistence :
    IntegralRepresentabilityExistenceStatement Dat P hAway compatibility := by
  intro U hU
  obtain ⟨W, hWU, ⟨k, hk⟩, r, hrs, hrf, hrq, hra⟩ :=
    Dat.exists_integralPrincipalRepresentation_le (P := P) hAway compatibility U
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let N := CompactOpenLevel.normalRefinement U W
  let : (N.level.subgroup.subgroupOf U.subgroup).Normal := N.normal_coarse
  let f := CompactOpenLevel.inclusion N.le_fine
  obtain ⟨r', hfin, _⟩ := r.exists_finiteEtale_refinement f (hU.mono hWU)
  let a := r'.levelMap f r
  let : IsFinite a.hom.left := hfin
  let : IsSeparated r.structureMap := hrs
  let : LocallyOfFiniteType r.structureMap := hrf
  let : QuasiCompact r.structureMap := hrq
  have ha : a.hom.left ≫ r.structureMap = r'.structureMap := Over.w a.hom
  have hs : IsSeparated r'.structureMap := by rw [← ha]; infer_instance
  have hf : LocallyOfFiniteType r'.structureMap := by rw [← ha]; infer_instance
  have hq : QuasiCompact r'.structureMap := by rw [← ha]; infer_instance
  have hAff := PointTopology.hasFiniteAffineNeighborhoods_of_affine a.hom.left hra
  obtain ⟨Q, hQs, hQf, hQq⟩ := r'.exists_normalQuotient N.le_coarse hU hs hf hq hAff
  let s := Q.desc r'.structureMap (r'.residualDeckAction_over N.le_coarse hU)
  let : LocallyOfFiniteType s := hQf
  let : IsLocallyNoetherian Q.scheme := LocallyOfFiniteType.isLocallyNoetherian s
  have hstable (g : _) (hg : g ∈ N.level.subgroup)
      (v : Global.PrimeToFiniteAdeles p ⊗[ℚ] A) :
      tameRegular (D := D) (p := p) g v ∈ Dat.awayReferenceLattice ↔ v ∈ Dat.awayReferenceLattice := by
    have hg' := N.le_fine hg
    rw [hk] at hg'
    exact ((Dat.mem_awayPrincipalCongruence k.val g).mp hg').1 v
  obtain ⟨z, hz⟩ := r'.exists_descendedUniversalClass N.le_coarse hU Q hstable
  let R := r'.quotientRepresentation N.le_coarse hU Q z hz
  have hR : IsSeparated R.structureMap ∧ LocallyOfFiniteType R.structureMap ∧
      QuasiCompact R.structureMap := ⟨hQs, hQf, hQq⟩
  exact ⟨⟨R⟩, fun R' => R.structureMap_properties_of R' hR⟩

#print axioms integralRepresentabilityExistence

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
