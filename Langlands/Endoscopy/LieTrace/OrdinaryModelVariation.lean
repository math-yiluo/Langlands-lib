import Langlands.Endoscopy.LieTrace.OrdinaryModelChart
import Langlands.Endoscopy.LieTrace.OrdinaryClosureWeight
import Langlands.Endoscopy.LieTrace.OrdinaryAlignedVariation
import Langlands.Endoscopy.LieTrace.OrdinaryRowModels

/-! # Variation of the ordinary factor in prescribed model coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open Multiplicative GroupScheme.TorusPointsTensorGalois OrdinaryContext Weighted.StableToralClassProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {y : Space H} {x z : Space G}
  {Y : ToralPoint (pinningDatum C.pinH) K} {D : OrdinaryData G H}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAlgClosure F K] {kpt : PinnedDualTorus C.pinS}

local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The adjusted point defines a fixed parameter on the prescribed ambient torus. -/
theorem OrdinaryToralChart.exists_fixed (hp : C.HasPinnedDualGroups)
    (hk : C.IsAdjustedPoint kpt) (hy : y ∈ stableToralClass C.pinH Y)
    (hY : ToralRegular (C.ambientCoordinates Y))
    (Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z) :
    ∃ r : fixedDual (torusAction F K Q.R.T),
      ∀ ν : cocharacterLattice C.pinS.toSplitPinning.torus,
        r.val (ofAdd (ν ≫ Q.e.hom)) = kpt (ofAdd ν) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsGalois F K := IsSepClosure.isGalois
  obtain ⟨P⟩ := OrdinaryToralChart.nonempty (regular_of_ambient hp.carriesRoots hY) hy
  obtain ⟨f, hf⟩ := DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
    C.pinH.toSplitPinning.isSplitTorus C.pinS.toSplitPinning.isSplitTorus C.ell.toIntLinearEquiv
  obtain ⟨A⟩ := ToralAlignment.nonempty hf hp hY P Q
  obtain ⟨r, hr, -⟩ := hk.existsUnique_realizesDual hp.carriesRoots (A.image hf)
  refine ⟨r, fun ν => ?_⟩
  obtain ⟨ν₀, rfl⟩ := C.ell.surjective ν
  have he : cocharacterTransport C.pinH P.e A.a.hom ν₀ = C.ell ν₀ ≫ Q.e.hom := by
    change ν₀ ≫ P.e.hom ≫ (CBC).map A.a.hom = _
    rw [A.comm, ← Category.assoc, hf]
    rfl
  rw [← he]
  exact hr P.g P.e P.conj ν₀

/-- Use representatives and the inverse dual character in a second separable closure. -/
theorem OrdinaryGeometry.variation_tower {L : Type} [Field L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [IsSepClosure F L] [IsGalois F L]
    (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hp : C.HasPinnedDualGroups) (hk : C.IsAdjustedPoint kpt) (hy : y ∈ stableToralClass C.pinH Y)
    (hY : ToralRegular (C.ambientCoordinates Y))
    (hx : x ∈ stableToralClass C.pinS (C.ambientCoordinates Y))
    (hz : z ∈ stableToralClass C.pinS (C.ambientCoordinates Y))
    (Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z)
    (κ : fixedDual (torusAction F L Q.R.T))
    (hκ : ∀ ν : cocharacterLattice C.pinS.toSplitPinning.torus,
      (κ⁻¹).val (ofAdd (cocharacterLattice.towerExtension F K L Q.R.T (ν ≫ Q.e.hom))) =
        (kpt (ofAdd ν))⁻¹)
    (B : LieClassPoints (Points L G) (extend L G z))
    (s : TorusH1 F L Q.R.T ≃* TorusClasses F L Q.R.T)
    (hs : IsTorusClassMap F L Q.R.T s)
    (i : RationalClasses (Points L G) (extend L G z))
    (hi : endpoint L G z (B.repr i) ∈ MulAction.orbit (rationalPoints G) x) :
    D.Δ y x = classWeight L G z Q.R.i Q.R.represents B s κ⁻¹ i * D.Δ y z := by
  have : IsGalois F K := IsSepClosure.isGalois
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion Q.R.i.hom.hom.left := Q.R.maximal.2.1
  have : IsAffine Q.R.T.X.left := isAffine_of_isAffineHom Q.R.i.hom.hom.left
  obtain ⟨r, hr⟩ := Q.exists_fixed hp hk hy hY
  let A := representatives K G z
  obtain ⟨a, m, hm⟩ := (FullLevi.representatives_point z A).covers x
    ((mem_iff_conjugate C.pinS _ hz x).mp hx)
  rw [FullLevi.point_id] at hm
  have ha : endpoint K G z (A.repr a) ∈ MulAction.orbit (rationalPoints G) x :=
    ⟨m⁻¹, by rw [← hm]; exact inv_smul_smul m _⟩
  have hi' : endpoint L G z (B.repr i) ∈ MulAction.orbit (rationalPoints G)
      (endpoint K G z (A.repr a)) := by
    obtain ⟨g, hg⟩ := hi
    exact ⟨g * m, (mul_smul g m _).trans ((congrArg (fun v : Space G => g • v) hm).trans hg)⟩
  obtain ⟨q, hq, -⟩ := (torusDuality F K Q.R.T Q.R.maximal.1).1.2.2.1
  rw [h.variation_at_chart ht hu hp hk hy hY hx Q r hr A q hq a ha,
    classWeight_tower K L Q.R.i Q.R.represents A B a i hi' Q.R.maximal.1 hq hs r⁻¹ κ⁻¹]
  intro ν₀
  have he := hκ (ν₀ ≫ Q.e.inv)
  rw [← hr, Category.assoc, Q.e.inv_hom_id, Category.comp_id] at he
  exact he

namespace OrdinaryContext.RowModels

open Nonstandard Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.PointedDatum
open FullLevi FullLevi.CoordinateModel SplittingFieldLift
open scoped ValuativeRel

variable {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  {d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG}
  {π : UnramifiedQuotient F Γ} {φ : SeparableClosure F ≃ₐ[F] K}
  {hd : RealizesPointed (C := C) d π φ} {hp : C.HasPinnedDualGroups}
  {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel ↥𝒪[F] F H}
  {hM : IsReductive M.group} {hN : IsReductive N.group}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters (pinningDatum C.pinS)}
  {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H}
  (R : RowModels hd hp hM hN e es)

local notation "Ω" => SeparableClosure F

/-- Variation at the ambient family base computes exactly the pointed class character. -/
theorem variation (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hy : y ∈ stableToralClass C.pinH Y) (hY : ToralRegular (C.ambientCoordinates Y))
    {c : RegularParameter π d.parameterAction d.rootSet}
    (hc : toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val)
    (hx : x ∈ stableToralClass C.pinS (C.ambientCoordinates Y))
    (i : LeviClasses (R.U.y (d.ambientImage c)))
    (hi : R.U.ambientPoint (d.ambientImage c) i ∈ MulAction.orbit (rationalPoints G) x) :
    D.Δ y x = R.data.character c i * D.Δ y (R.U.ambientBase (d.ambientImage c)) := by
  let := fieldAlgebra φ
  let := fieldTower φ
  let b := d.ambientImage c
  let z : Space G := R.U.y b
  let X := pointTransport φ (C.ambientCoordinates Y)
  obtain ⟨A⟩ := LocalLieFamily.OrdinaryChart.nonempty R.U
    (weylUnitCentralizer _ R.ambient.levi.P.toSplitPinning) b X (d.ambientImage_projects c X hc)
  obtain ⟨κ, hw, hκ⟩ := R.data.evaluates c X hc A
  obtain ⟨t, ht'⟩ := diagonalizer_conjugates
    (R := R.ambient) (U := R.U) (b := b) (X := C.ambientCoordinates Y) A hY
  let Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z := toralChart
    (R := R.ambient) (U := R.U) (b := b) (X := C.ambientCoordinates Y) A hY t ht'
  have hz : R.U.ambientBase (d.ambientImage c) = z := targetMapLinear_id z
  have hmem := (R.bases hc).2
  rw [hz] at hmem
  let B : LieClassPoints (Points Ω G) (extend Ω G z) := (R.U.orbit b).A
  have hi' : endpoint Ω G z (B.repr i) ∈ MulAction.orbit (rationalPoints G) x := by
    rw [← point_id]
    exact hi
  rw [hz, hw]
  refine h.variation_tower ht hu hp hd.adjusted hy hY hx hmem Q κ ?_ B A.d A.hd i hi'
  intro ν
  have he := cocharacters_eq
    (R := R.ambient) (U := R.U) (b := b) (X := C.ambientCoordinates Y) A t ht' ν
  have he' := (LinearEquiv.symm_apply_eq _).mp he
  apply Units.ext
  change ((κ⁻¹).val (ofAdd (cocharacterLattice.towerExtension F K Ω A.T (ν ≫ t.inv))) : ℂ) = _
  rw [he']
  exact hκ ν

/-- Base values needed for the absolute normalization of every row. -/
def Normalized (D : OrdinaryData G H) : Prop :=
  ∀ y ∈ D.rows, ∀ (Y : ToralPoint (pinningDatum C.pinH) K)
    (c : RegularParameter π d.parameterAction d.rootSet),
    ToralRegular Y → ToralRegular (C.ambientCoordinates Y) →
    toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val →
    C.IsRowFibre D y Y → D.Δ y (R.U.ambientBase (d.ambientImage c)) = 1

theorem classParameters_of_normalized (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g)
    (hu : ∀ σ, C.u σ = 1) (hn : R.Normalized D) : OrdinaryClassParameters R.data K D := by
  apply R.classParameters_of_character h ht
  intro y hy Y c hr hY hc hf i x hx hi
  have hy' : y ∈ stable H K y := ⟨1, by rw [map_one, Module.End.one_apply]⟩
  rw [R.variation h ht hu hf.1 hY hc ((hf.2 y hy' x).mp hx) i hi, hn y hy Y c hr hY hc hf, mul_one]

end OrdinaryContext.RowModels
end Langlands.Endoscopy.LieTrace
