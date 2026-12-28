import Langlands.Endoscopy.LieTrace.OrdinaryRowCoordinates
import Langlands.Endoscopy.Nonstandard.FullLeviPinning
import Langlands.Endoscopy.Nonstandard.UnramifiedActionProof
import Langlands.Endoscopy.Weighted.PointedRestriction
import Langlands.Endoscopy.Weighted.KostantLevi

/-! # Passing from a regular ordinary row to the common parameter -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality LieKernel Weighted Weighted.RationalLie Nonstandard
open Nonstandard.PrescribedDiagrams.Realization Langlands.LocalGalois.Separable
open Langlands.LinearAlgebra.RootDatumTranspose
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  (C : OrdinaryContext K G S H)

local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum
local notation "A" => pinningDatum C.pinS
local notation "B" => pinningDatum C.pinH
local notation "T" => transpose PH PS C.ell

/-- The coroots of the ordinary endoscopic group give exactly the ambient
coroots annihilated by the pointed element. -/
def IsKappaSubsystem (kpt : DualTorus A) : Prop :=
  ∀ i, kpt (Multiplicative.ofAdd ((PS).coroot i)) = 1 ↔
    ∃ j, C.ell ((PH).coroot j) = (PS).coroot i

variable {C}
variable {kpt : DualTorus (pinningDatum C.pinS)}

namespace IsKappaSubsystem

theorem exists_indexEquiv (hk : C.IsKappaSubsystem kpt) (h : C.CarriesRoots) :
    ∃ e : Langlands.Ngo.KappaRoot A kpt ≃ (B).I,
      ∀ j, C.ell ((PH).coroot j) = (PS).coroot (e.symm j).val := by
  choose f hf _ using h
  let g : (B).I → Langlands.Ngo.KappaRoot A kpt := fun j => ⟨f j, (hk _).mpr ⟨j, hf j⟩⟩
  have hi : Function.Injective g := by
    intro j j' he
    have he' : f j = f j' := congrArg Subtype.val he
    exact (PH).coroot.injective (C.ell.injective
      ((hf j).trans ((congrArg (PS).coroot he').trans (hf j').symm)))
  have hs : Function.Surjective g := by
    intro i
    obtain ⟨j, hj⟩ := (hk i.val).mp i.property
    exact ⟨j, Subtype.ext ((PS).coroot.injective ((hf j).symm.trans hj))⟩
  exact ⟨(Equiv.ofBijective g ⟨hi, hs⟩).symm, hf⟩

/-- The character map of the root datum isomorphism is the transpose
of the given cocharacter map on the entire lattice. -/
def rootEquiv (hk : C.IsKappaSubsystem kpt) (h : C.CarriesRoots) :
    RootPairing.Equiv (Langlands.Ngo.kappaRootDatum A kpt) PH where
  weightMap := (T).toLinearMap
  coweightMap := C.ell.toIntLinearEquiv.toLinearMap
  indexEquiv := (hk.exists_indexEquiv h).choose
  weight_coweight_transpose := by
    ext y x
    exact pairing_transpose PH PS C.ell x y
  root_weightMap := by
    let e := (hk.exists_indexEquiv h).choose
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    obtain ⟨k, hk', hj⟩ := h j
    have he : (e.symm j).val = k := (PS).coroot.injective
      (((hk.exists_indexEquiv h).choose_spec j).symm.trans hk')
    change (T) ((PS).root (e.symm j).val) = (PH).root (e (e.symm j))
    rw [he, Equiv.apply_symm_apply]
    exact transpose_eq PH PS C.ell hj
  coroot_coweightMap := funext (hk.exists_indexEquiv h).choose_spec
  bijective_weightMap := (T).bijective
  bijective_coweightMap := C.ell.bijective

end IsKappaSubsystem

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  (d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG)

/-- Equality of endoscopic toral orbits survives conversion from the
actual pinning to the root datum defined by the pointed element. -/
theorem pointed_orbit (h : C.CarriesRoots) (hk : C.IsKappaSubsystem d.κ)
    {Y Y' : ToralPoint B K} (ho : toralOrbit Set.univ Y = toralOrbit Set.univ Y') :
    toralOrbit (D := d.H) (K := K) Set.univ (C.ambientCoordinates Y) =
      toralOrbit (D := d.H) (K := K) Set.univ (C.ambientCoordinates Y') := by
  let L : LeviCoordinates C.pinH.toSplitPinning d.H Set.univ :=
    FullLevi.leviCoordinates (D := d.H) C.pinH.toSplitPinning (hk.rootEquiv h)
  obtain ⟨v, hv, rfl⟩ := toralOrbit_eq_iff.mp ho
  rw [leviWeyl_univ] at hv
  have hm : v ∈ (leviWeyl d.H Set.univ).map L.conjugate := by
    rw [L.weyl_image]
    exact hv
  obtain ⟨w, hw, rfl⟩ := hm
  refine toralOrbit_eq_iff.mpr ⟨w, hw, LinearMap.ext fun χ => ?_⟩
  change Y (L.weight (w.symm χ)) = Y ((L.conjugate w).symm (L.weight χ))
  apply congrArg Y
  exact (L.conjugate w).injective ((L.conjugate_apply w (w.symm χ)).trans
    ((congrArg L.weight (w.apply_symm_apply χ)).trans ((L.conjugate w).apply_symm_apply _).symm))

variable [Finite Γ] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (π : UnramifiedQuotient F Γ) (φ : SeparableClosure F ≃ₐ[F] K)

/-- Character compatibility between the actual endoscopic star action and
the twisted action on the common lattice, over the chosen closure. -/
def RealizesEndoscopicStar : Prop :=
  ∀ (σ : Gal(SeparableClosure F/F)) (χ : (A).X),
    (pinningStar C.pinH ((φ.symm.trans σ).trans φ)).val.weightEquiv ((T) χ) =
      (T) ((d.parameterAction (π.proj σ)).weightEquiv χ)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem ambientCoordinates_changePoint (hs : RealizesEndoscopicStar d π φ)
    (σ : Gal(SeparableClosure F/F)) (Y : ToralPoint B K) :
    C.ambientCoordinates (changePoint
      (pinningStar C.pinH ((φ.symm.trans σ).trans φ)).val.weightEquiv
      ((φ.symm.trans σ).trans φ).toAddEquiv.toAddMonoidHom.toIntLinearMap Y) =
    changePoint (d.parameterAction (π.proj σ)).weightEquiv
      ((φ.symm.trans σ).trans φ).toAddEquiv.toAddMonoidHom.toIntLinearMap
      (C.ambientCoordinates Y) := by
  let a := (pinningStar C.pinH ((φ.symm.trans σ).trans φ)).val.weightEquiv
  let b := (d.parameterAction (π.proj σ)).weightEquiv
  let τ := (φ.symm.trans σ).trans φ
  refine LinearMap.ext fun χ => ?_
  change τ (Y (a.symm ((T) χ))) = τ (Y ((T) (b.symm χ)))
  apply congrArg τ
  apply congrArg Y
  apply a.injective
  rw [a.apply_symm_apply]
  exact ((hs σ (b.symm χ)).trans (congrArg (T) (b.apply_symm_apply χ))).symm

/-- Descent of the full endoscopic orbit gives descent of the common
orbit under the Weyl subgroup attached to the pointed element. -/
theorem exists_common_parameter (h : C.CarriesRoots) (hk : C.IsKappaSubsystem d.κ)
    (hs : RealizesEndoscopicStar d π φ) {Y : ToralPoint B K}
    (hr : ToralRegular (C.ambientCoordinates Y)) (hf : IsFixedToralClass C.pinH Y) :
    ∃ c : RegularParameter π d.parameterAction d.rootSet,
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val := by
  let X := pointTransport φ (C.ambientCoordinates Y)
  refine ⟨⟨toralOrbit d.rootSet X, ⟨X, rfl, fun i => ?_⟩, fun σ => ?_⟩, rfl⟩
  · change φ.symm (C.ambientCoordinates Y _) ≠ 0
    exact (map_ne_zero φ.symm).2 (hr i)
  · have hfix : (toralOrbit (D := d.H) Set.univ X).IsFixedBy
        (d.endoscopicAction (π.proj σ)).weightEquiv (galoisValues σ) := by
      refine isFixedBy_toralOrbit_of (fun w hw => conj_mem_leviWeyl _
        (Set.image_univ_of_surjective (Equiv.surjective _)) hw) ?_
      have ho := pointed_orbit d h hk (hf ((φ.symm.trans σ).trans φ) Y rfl)
      rw [ambientCoordinates_changePoint d π φ hs] at ho
      obtain ⟨w, hw, hw'⟩ := toralOrbit_eq_iff.mp ho
      refine toralOrbit_eq_iff.mpr ⟨w, hw, ?_⟩
      rw [d.endoscopic_weight]
      refine LinearMap.ext fun χ => ?_
      let u := C.ambientCoordinates Y ((d.parameterAction (π.proj σ)).weightEquiv.symm (w.symm χ))
      change σ (φ.symm u) = φ.symm (C.ambientCoordinates Y χ)
      rw [← φ.symm_apply_apply (σ (φ.symm u))]
      exact congrArg φ.symm (DFunLike.congr_fun hw' χ)
    rw [d.endoscopic_weight] at hfix
    intro Z hZ
    exact d.restriction.orbit_eq_iff.mp (hfix Z (d.restriction.orbit_eq_iff.mpr hZ))

theorem exists_row_parameter (h : C.CarriesRoots) (hk : C.IsKappaSubsystem d.κ)
    (hs : RealizesEndoscopicStar d π φ) {y : Space H} (hy : y ∈ C.Rows) :
    ∃ (Y : ToralPoint B K) (c : RegularParameter π d.parameterAction d.rootSet),
      ToralRegular Y ∧ ToralRegular (C.ambientCoordinates Y) ∧
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val ∧
      stable H K y = stableToralClass C.pinH Y ∧
      ∀ z ∈ stable H K y, C.toralTargets z = stableToralClass C.pinS (C.ambientCoordinates Y) := by
  obtain ⟨Y, hY, hr, hf, hy', hz⟩ := exists_row_coordinates h hy
  obtain ⟨c, hc⟩ := exists_common_parameter d π φ h hk hs hr hf
  exact ⟨Y, c, hY, hr, hc, hy', hz⟩

end Langlands.Endoscopy.LieTrace.OrdinaryContext
