import Langlands.Endoscopy.CoTempered.MixedPinnedPrincipal
import Langlands.Endoscopy.Classification.LocalAubertPinnedRay

/-! # The central line in the source coordinates of a mixed comparison -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u uc l t v k i g r o a m w ul n
open TwistedAubert MixedSourceLevis MixedAmbientFamily
open Langlands.GeneralLinear Aubert.ActualCutComplex
open scoped PadicField.CanonicalLocalField
namespace MixedSourceLevis.CutLevi
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    {b a : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
    {H : E.TopologicalData} {Y : GLTransport.{t,v,k,i,g,r,o,a,u,l} D b a H}
    {s : Cuts a.G.degree} (R : CutLevi Y s)

/-- The full line of central translations, pulled back along the Levi equivalence. -/
def centralLine : letI := H.topology; E.Carrierˣ →ₜ* Subgroup.center R.M.X := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let B₀ := shape s
  let c : E.Carrierˣ →* (Fin B₀.length → E.Carrierˣ) :=
    { toFun := fun π j => π ^ cutWeight B₀ j
      map_one' := by ext j; simp
      map_mul' := fun x y => funext fun j => mul_zpow x y (cutWeight B₀ j) }
  let f := R.e.symm.toMonoidHom.comp ((B₀.blockScalarLevi E.Carrier).comp c)
  have hf (π) : f π ∈ Subgroup.center R.M.X := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply R.e.injective
    change R.e (y * R.e.symm _) = R.e (R.e.symm _ * y)
    rw [map_mul, map_mul, R.e.apply_symm_apply]
    exact (B₀.blockScalarLevi_commute _ _ _).symm
  refine ⟨f.codRestrict _ hf, ?_⟩
  apply Continuous.subtype_mk
  apply R.e.symm.continuous.comp
  apply continuous_pi
  intro j
  exact (scalarContinuous (n := B₀.size j) (R := E.Carrier)).continuous.comp
    (continuous_zpow (cutWeight B₀ j))

theorem centralLine_apply (π : E.Carrierˣ) :
    letI := H.topology
    R.e (R.centralLine π).val = (shape s).blockScalarLevi E.Carrier
      (fun j => π ^ cutWeight (shape s) j) := by
  let := H.topology
  exact R.e.apply_symm_apply _

/-- The actual ambient translation has the prescribed block matrix. -/
theorem centralLine_ambient (π : E.Carrierˣ) :
    letI := H.topology
    Y.target.symm (R.data.chart.i (R.centralLine π).val) =
      (shape s).blockScalar E.Carrier (fun j => π ^ cutWeight (shape s) j) := by
  let := H.topology
  rw [R.diagonal, Y.target.symm_apply_apply, R.centralLine_apply]
  rfl

end MixedSourceLevis.CutLevi

namespace MixedKeyRows.ChartedKeys.Realization
set_option maxHeartbeats 5600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,uc,max u l} (E.asPadicField (p := p))}
  {nn : ℕ} {d : Fin nn → ℕ}
  {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K}
variable {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
  [IsNonarchimedeanLocalField L₀] [CharZero L₀]
  {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
  [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
  [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
  {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)} {S : Stable E₀}
  {N : NormData α (Iso.refl T₀)}
variable {D : PacketTable.Transfers.{t,v,k,i,u,max (u+1) r,o,a} B}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {a b : Key K}
    {hg : (B.P a).group = (B.P b).group} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    {Kc : ChartedKeys σ hσ ψW c D X a b hg M}
    {hc : letI := (fieldData F E).topology; Continuous σ} {P : RowPair σ hσ hc ψW c X D a b}

variable (A : Kc.Realization P)
local notation "Y₀" => A.Y.Y.atSource A.Y.groupIndex

/-- The GL embedding in the dimension used by the paired matrices. -/
def sourceMap {n : ℕ} (h : a.G.degree = n) :
    letI := (fieldData F E).topology
    (D.gl a).glGroup.X →* Langlands.GeneralLinear n E.field :=
  letI := (fieldData F E).topology
  h ▸ (Y₀).target.symm.toMonoidHom

omit [CharZero L₀] in
/-- The matrix identity for a geometric source can be checked directly on
rational chart points through the original common coordinates. -/
theorem sourceMap_iff {n : ℕ} (h : a.G.degree = n) {Z : Type m}
    (f : (D.gl a).glGroup.X → Z) (g : Langlands.GeneralLinear n E.field → Z) :
    letI := (fieldData F E).topology
    (∀ y, f y = g (A.sourceMap h y)) ↔
      ∀ z, f (Kc.C.e z) = g ((P.degree.trans ((congrArg Index.degree A.Y.groupIndex.symm).trans h)) ▸
        Kc.coord z) := by
  subst n
  let := (fieldData F E).topology
  constructor
  · intro hf z
    rw [hf]
    exact congrArg g (A.coord z)
  · intro hf y
    obtain ⟨z, rfl⟩ := Kc.C.e.surjective y
    exact (hf z).trans (congrArg g (A.coord z).symm)

private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

omit [CharZero L₀] in
/-- For the pinned central line, only the matrix power condition remains
on the twisted side. The cut and matrix coordinates use the same degree cast. -/
theorem matrixRay (base : PinnedRayStatement.{u}) {s : Cuts a.G.degree} (hs : reflect s = s)
    (R : CutLevi Y₀ s) (π : E.fieldˣ) (fixed : σ (π : E.field) = π)
    (small : letI := (fieldData F E).valuativeRel
             ValuativeRel.valuation E.field (π : E.field) < 1)
    {n : ℕ} (h : a.G.degree = n) :
    letI := (fieldData F E).topology
    let B₀ := shape (h ▸ s : Cuts n)
    ∀ X, MatrixPowers G₀ R.data Kc.C.sourceModel true B₀ (A.sourceMap h)
        (fun j => π ^ cutWeight B₀ j) X →
      R.MatrixRay Kc.C.sourceModel (R.centralLine π) X := by
  subst n
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let : Algebra (Padic p) E.field := (E.asPadicField (p := p)).algebra
  let : IsScalarTower (Padic p) F.Carrier E.field := IsScalarTower.of_algebraMap_eq' rfl
  let : IsModuleTopology F.Carrier E.field :=
    PadicField.padicTowerModuleTopology p F (E.asPadicField (p := p))
  obtain ⟨ho, hl, hc', hv⟩ := fieldRay σ base hσ s hs π fixed small
  intro B₀ X hX
  refine ⟨A.involutive, fun z => ?_, fun j _ z => ?_, _, R.centralLine_apply π, ?_, hv, hX⟩
  · rw [A.pinned]; exact ho z
  · rw [A.pinned]; exact hl j z
  · rw [A.pinned]; exact hc'

end MixedKeyRows.ChartedKeys.Realization
end Langlands.Endoscopy.CoTempered
