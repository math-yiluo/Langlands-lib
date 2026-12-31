import Langlands.Endoscopy.LieTrace.OrdinaryModelVariation
import Langlands.Endoscopy.LieTrace.OrdinaryModelFrame

/-! # Normalization of all ordinary rows from a single parameter -/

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
open Langlands.LinearAlgebra.RootDatumTranspose

local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum

/-- One parameter at which the ambient base orbit meets the model lattice
and the discriminant factor is one. -/
def RegularBase : Prop :=
  ∃ (c : RegularParameter π d.parameterAction d.rootSet) (g : rationalPoints G),
    g • (show Space G from R.U.ambientBase (d.ambientImage c)) ∈ hyperspecialLattice M ∧
    lieDiscriminantFactor F (R.U.ambientBase (d.ambientImage c)) = 1

variable {c : RegularParameter π d.parameterAction d.rootSet}

omit [IsAlgClosure F K] [CharZero F] in
private theorem parameter_coordinates (c : RegularParameter π d.parameterAction d.rootSet) :
    ∃ Y : ToralPoint (pinningDatum C.pinH) K,
      ToralRegular (C.ambientCoordinates Y) ∧
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val := by
  obtain ⟨X, hx, hr⟩ := c.property.1
  let e := transpose PH PS C.ell
  let Y : ToralPoint (pinningDatum C.pinH) K :=
    φ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp (X.comp e.symm.toLinearMap)
  have he : pointTransport φ (C.ambientCoordinates Y) = X := by
    apply LinearMap.ext
    intro χ
    change φ.symm (φ (X (e.symm (e χ)))) = _
    rw [LinearEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  refine ⟨Y, fun i h => ?_, by rw [he, hx]⟩
  apply hr i
  rw [← he]
  change φ.symm (C.ambientCoordinates Y _) = 0
  rw [h, map_zero]

/-- The same coefficient occurs at every rational translate of the base. -/
theorem variation_base (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hy : y ∈ stableToralClass C.pinH Y) (hY : ToralRegular (C.ambientCoordinates Y))
    (hc : toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val)
    (g : rationalPoints G) :
    D.Δ y (g • (show Space G from R.U.ambientBase (d.ambientImage c))) = D.Δ y (R.U.ambientBase (d.ambientImage c)) := by
  let b := d.ambientImage c
  let z : Space G := R.U.ambientBase b
  have hz : z ∈ stableToralClass C.pinS (C.ambientCoordinates Y) := (R.bases hc).2
  have hx : g • z ∈ stableToralClass C.pinS (C.ambientCoordinates Y) := by
    apply (mem_iff_conjugate C.pinS _ hz _).mpr
    exact ⟨_, (GeometricLie.extend_smul K G g z).symm⟩
  have hr := regularTorus_of_toral C.pinS hY hz
  obtain ⟨i, m, hm⟩ := (R.U.ambient_representatives b K hr).covers z
    (R.U.ambientBase_mem_stable b K)
  let m' : rationalPoints G := m
  let p : Space G := R.U.ambientPoint b i
  have hm' : m' • p = z := hm
  have hi : p ∈ MulAction.orbit (rationalPoints G) z :=
    ⟨m'⁻¹, by rw [← hm']; exact inv_smul_smul m' _⟩
  have hi' : p ∈ MulAction.orbit (rationalPoints G) (g • z) := by
    obtain ⟨a, ha⟩ := hi
    exact ⟨a * g⁻¹, by change (a * g⁻¹) • (g • z) = p; rw [mul_smul, inv_smul_smul]; exact ha⟩
  exact (R.variation h ht hu hy hY hc hx i hi').trans (R.variation h ht hu hy hY hc hz i hi).symm

variable (L : R.U.CoverAlignment φ C.sc C.pinSC)

/-- For the given endoscopic row and the ambient base take the admissible
image using the chart of the splitting frame. -/
theorem image_splitsOver (hL : MatchesPairing (C := C) (R := R.ambient) L)
    (hy : y ∈ stableToralClass C.pinH Y) (hY : ToralRegular (C.ambientCoordinates Y))
    (hc : toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val) :
    ∃ A : C.ImageAt y (R.U.ambientBase (d.ambientImage c)), C.SplitsOver A.Z L.error := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsGalois F K := IsSepClosure.isGalois
  let b := d.ambientImage c
  have hz : R.U.ambientBase (d.ambientImage c) = R.U.y b := targetMapLinear_id (R.U.y b)
  rw [hz]
  obtain ⟨Q, hQ⟩ := exists_splitsOver (R := R.ambient) (C := C) (U := R.U) (b := b)
    (X := C.ambientCoordinates Y) L hL hY (d.ambientImage_projects c _ hc)
  obtain ⟨P⟩ := OrdinaryToralChart.nonempty (regular_of_ambient hp.carriesRoots hY) hy
  obtain ⟨f, hf⟩ := DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
    C.pinH.toSplitPinning.isSplitTorus C.pinS.toSplitPinning.isSplitTorus C.ell.toIntLinearEquiv
  obtain ⟨A⟩ := ToralAlignment.nonempty hf hp hY P Q
  exact ⟨A.image hf, hQ⟩

variable (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1)
    (hn : ∀ y x, D.image y x → x ∈ hyperspecialLattice M → lieDiscriminantFactor F x = 1 →
      D.Δ y x = 1)

include h ht hu hn in
private theorem one_base (hb : R.RegularBase) :
    ∃ (y : Space H) (Y : ToralPoint (pinningDatum C.pinH) K)
      (c : RegularParameter π d.parameterAction d.rootSet),
      y ∈ stableToralClass C.pinH Y ∧ ToralRegular (C.ambientCoordinates Y) ∧
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val ∧
      D.Δ y (R.U.ambientBase (d.ambientImage c)) = 1 := by
  obtain ⟨c, g, hg, hd⟩ := hb
  obtain ⟨Y, hY, hc⟩ := parameter_coordinates (C := C) (φ := φ) c
  obtain ⟨hy, hx⟩ := R.bases hc
  let y : Space H := R.W.ambientBase (d.restriction.map c)
  let x : Space G := R.U.ambientBase (d.ambientImage c)
  refine ⟨y, Y, c, hy, hY, hc, ?_⟩
  refine (R.variation_base h ht hu hy hY hc g).symm.trans (hn y (g • x) ?_ hg ?_)
  · have hr : y ∈ C.Rows := (C.mem_rows_iff y).mpr ⟨Y, hy, hY⟩
    apply (h.image_iff_mem_toralTargets ht hp hr).mpr
    exact ⟨Y, hy, hY, (mem_iff_conjugate C.pinS _ hx _).mpr
      ⟨_, (GeometricLie.extend_smul K G g x).symm⟩⟩
  · unfold lieDiscriminantFactor
    rw [LeviDescentActual.lieDiscriminant_smul_rational]
    exact hd

include h ht hu hn in
/-- The same central projection compares each row with a single parameter
where the absolute normalization can be applied. -/
theorem normalized (hL : MatchesPairing (C := C) (R := R.ambient) L)
    (hb : R.RegularBase) : R.Normalized D := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨y₀, Y₀, c₀, hy₀, hY₀, hc₀, h₀⟩ := R.one_base h ht hu hn hb
  obtain ⟨B, hB⟩ := R.image_splitsOver L hL hy₀ hY₀ hc₀
  intro y _ Y c _ hY hc hf
  obtain ⟨A, hA⟩ := R.image_splitsOver L hL hf.1 hY hc
  exact h.one_of_splitsOver hp.carriesRoots ht hu L.central A B hA hB h₀

end OrdinaryContext.RowModels
end Langlands.Endoscopy.LieTrace
