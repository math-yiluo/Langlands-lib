import Langlands.Endoscopy.Weighted.DiagramReferenceRegular
import Langlands.Endoscopy.Weighted.DiagramGeometricAlignment
import Langlands.Endoscopy.Weighted.DiagramCentralizerLevi
import Langlands.Endoscopy.Weighted.CommonTwists

/-! # Construction of the compact matching family from the ambient diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {s c h b₀ g w : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData s c h b₀ g}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The Levi and its preimage with the same differential, aligned pinning,
stable Lie parameter and common representatives at every surviving twist. -/
structure DiagramMatchingConstruction (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
    (M : DiagramLeviModel C) (j : P.L.rows.regular)
    {gamma : D.H.affinePoints 𝔸} (J : DiagramJordan D gamma) (Q : DiagramUnramified O J.ε)
    (U : DiagramReferenceCoordinates D L.D s.datum) (A : DiagramLeviPosition L w) where
  p : DiagramPinned F Ω
  n : DiagramPinned F Ω
  upper : DiagramStandardFace w p A.ν
  lower : DiagramStandardFace g n (L.C.e (A.e.symm A.ν))
  inner : DiagramInnerData L p
  shift : DiagramShiftData inner n
  based : shift.Based
  commutes : upper.incl ≫ A.π = shift.f ≫ lower.incl
  preimage : SubgroupFunctor.range upper.incl =
    (SubgroupFunctor.range lower.incl).comap A.π
  first : ∀ y, upper.push (inner.inner y) = A.e y
  pull : ∀ χ, inner.pull (upper.pull χ) = diagramAmbientPull L w A.e χ
  index : ∀ i, inner.ambient i = A.index (upper.index i)
  roots : ∀ i, inner.ambient (inner.index (L.C.secondIndex (L.P.matchRoot i))) = L.C.barredIndex i
  second : ∀ y, lower.push (shift.inner y) = y
  indices : ∀ i, lower.index (shift.index i) = inner.ambient i
  comparison : U.Comparison Q
  diff : Differential comparison
  charts : DiagramUnramifiedCharts Q L U
  realizes : charts.Realizes diff
  alignment : DiagramUnramifiedAlignment charts shift
  regular : DiagramUnramifiedAlignment.Regular L diff gamma
  matching : IntegralMatching C M j alignment diff gamma J.unipotent
  twists : CommonTwists matching

/-- Test regularity before conjugating the Jordan factors into integral position. -/
theorem DiagramReferenceRegular.conjugate {U : DiagramReferenceCoordinates D L.D s.datum}
    {ν : affinePoints D.T.toGrp 𝔸} {gamma : D.H.affinePoints 𝔸}
    (hr : DiagramReferenceRegular L U ν gamma) (y : D.H.affinePoints 𝔸) :
    DiagramReferenceRegular L U ν (MulAut.conj y gamma) := by
  refine ⟨hr.1, fun u r he => hr.2 u (y⁻¹ * r) ?_⟩
  rw [map_mul, MulAut.mul_apply, ← he, map_inv, MulAut.inv_apply_self]

/-- Starting with the regular row, the integral Jordan representative and
the geometric diagram, construct the full family on the original row. -/
def DiagramMatchingConstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let K := SeparableClosure F
    let 𝕂 := CommAlgCat.of F K
    ∀ {B : TwistedSpace (D.G.affinePoints 𝕂) X}
      {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
      {H : Type m} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      {R : CompactOrigin P.R H} (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
      (M : DiagramLeviModel C) (j : P.L.rows.regular),
    WaldspurgerGroupBound F D.G → Nonempty (AmbientUnitPosition P R.i R.x) →
    DiagramRowModel C M j → D.HasPinning → HasFixedRegularDirection D.t D.α →
    let gamma := C.target (P.L.q j.val)
    RegularDiagramFibre O gamma →
    ∀ {J : DiagramJordan D gamma} (V : IntegralRepresentative O J)
      (Q : DiagramUnramified O V.J.ε) {s c h b₀ g w : DiagramPinned F K}
      {L : DiagramLieData s c h b₀ g} (U : DiagramReferenceCoordinates D L.D s.datum)
      (A : DiagramLeviPosition L w),
    w.RationalChamber → g.RationalChamber → IsQuasiSplit s.group → IsQuasiSplit b₀.group →
    U.θ = L.T.θ → U.projection = L.T.π →
    (∀ n, ∀ N : DiagramStandardFace g n (L.C.e (A.e.symm A.ν)),
      Nonempty (DiagramCentralizerComparisons Q L U n N.push)) →
    DiagramReferenceRegular L U Q.coordinate.ν gamma →
    Nonempty (DiagramMatchingConstruction C M j V.J Q U A)

set_option maxHeartbeats 800000 in
theorem DiagramMatchingConstruction.of_components
    (levi : DiagramCentralizerLeviStatement)
    (align : DiagramGeometricAlignmentStatement.{v})
    (geo : DiagramGeometricClassStatement.{0,v})
    (classes : DiagramMatchingClassesStatement.{a,b,d,e,m,v})
    (common : DiagramCommonClassesStatement.{v}) :
    DiagramMatchingConstructionStatement.{a,b,d,e,m,v} := by
  intro F _ _ _ _ _ D Z X K 𝕂 B O P H _ _ _ _ R C M j hw hu hm hp hd gamma T J V Q
    s c h b₀ g w L U A hw' hg hs hb ht hπ hc hr
  obtain ⟨p, n, P', N, I, S, based, comm, pre, h₁, pull, index, roots, h₂, indices⟩ :=
    levi A hw' hg
  obtain ⟨c'⟩ := hc n N
  obtain ⟨W, r, Y, realizes, ⟨A'⟩⟩ := align (S := S) c' hs N.chamber ht hπ h₂
  have hreg := DiagramReferenceRegular.regular r hπ (hr.conjugate V.y)
  obtain ⟨G⟩ := IntegralMatching.exists_at classes geo hw hu hm hp hd T V A' r hb hreg
  obtain ⟨D'⟩ := CommonTwists.exists_of_matching common G hw hb P'.chamber N.chamber based
  exact ⟨⟨p, n, P', N, I, S, based, comm, pre, h₁, pull, index, roots, h₂, indices,
    W, r, Y, realizes, A', hreg, G, D'⟩⟩

end Langlands.Endoscopy.Weighted
