import Langlands.AbelianScheme.RegularModel.VeryAmplePowers
import Langlands.AlgebraicGeometry.Modules.MonoidalTensorComparison
import Langlands.AlgebraicGeometry.Picard.ProperAmpleClosedImmersionBySectionsProof
import Langlands.AlgebraicGeometry.Picard.ProperFibreAmpleSpreadingProof
import WeilConjectures.AlgebraicGeometry.AmpleImmersionAffineBase
import WeilConjectures.AlgebraicGeometry.AmpleIso
import WeilConjectures.AlgebraicGeometry.AmplePullback
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LinearCombination
import WeilConjectures.AlgebraicGeometry.Modules.SectionAvoidance
import WeilConjectures.AlgebraicGeometry.Modules.VeryAmple
import WeilConjectures.AlgebraicGeometry.SectionNonvanishingZeroLocus
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Fibre ampleness and very ample modules over an affine base -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules Langlands.AlgebraicGeometry.Picard

variable {X : Scheme.{u}}

/-- An invertible scheme module as a locally free rank-one line bundle. -/
noncomputable def modelLineBundle (L : X.Modules) [L.IsInvertible] : LineBundle X :=
  ⟨L, fun x ↦ by
    obtain ⟨U, hx, ⟨e⟩⟩ := IsInvertible.exists_isoUnit (M := L) x
    exact ⟨U, hx, ⟨(restrictFunctorIsoPullback U.ι).app L ≪≫ e⟩⟩⟩

private noncomputable def modelPowerIso (L : X.Modules) (n : ℕ) :
    L.tensorPow n ≅ Langlands.Scheme.Modules.tensorPow L n := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    exact whiskerLeftIso L ih ≪≫ Langlands.AlgebraicGeometry.Modules.monoidalTensorIso L _

private theorem modelTrivializationOpen (M : X.Modules) (s : Γ(M, ⊤)) :
    Langlands.SchemeModule.trivializationOpen M s = generatingLocus s := by
  open ProperAmpleClosedImmersionBySections in
  refine le_antisymm ?_ ?_
  · refine sSup_le fun W hW x hx ↦ ?_
    refine ⟨W, hx, fun V hV ↦ ?_⟩
    have h := frame_of_trivializesOn M s hW V hV
    rwa [presheaf_map_homOfLE_map_homOfLE]
  · apply le_trivializationOpen_of_frame
    intro V hV
    have h := isFreeGenerator_generatingLocus s V hV
    rwa [presheaf_map_homOfLE_map_homOfLE] at h

/-- The locally free rank-one and invertible-module formulations of ampleness
agree for the specified line bundle. -/
theorem modelLineBundle_isAmple_iff (L : X.Modules) [L.IsInvertible] :
    (modelLineBundle L).IsAmple ↔ Scheme.Modules.IsAmple X L := by
  constructor
  · rintro ⟨hqc, h⟩
    refine ⟨hqc, fun x ↦ ?_⟩
    obtain ⟨n, hn, s, hx, hU⟩ := h x
    let e := modelPowerIso L n
    let t := e.inv.app ⊤ s
    let U := (modelLineBundle L).sectionOpen s
    have hgen : generatingLocus t = U := by
      change generatingLocus t = Langlands.SchemeModule.trivializationOpen _ s
      rw [modelTrivializationOpen]
      exact generatingLocus_iso e.symm s
    exact ⟨n, hn, t, U, hx, hU, fun y ↦ hgen ▸ mem_generatingLocus_iff_nonvanishing _ t y⟩
  · rintro ⟨hqc, h⟩
    refine ⟨hqc, fun x ↦ ?_⟩
    obtain ⟨n, hn, s, U, hx, hU, hy⟩ := h x
    let t := (modelPowerIso L n).hom.app ⊤ s
    have heq : (modelLineBundle L).sectionOpen t = U := by
      change Langlands.SchemeModule.trivializationOpen _ t = U
      rw [modelTrivializationOpen, show generatingLocus t = generatingLocus s from
        generatingLocus_iso (modelPowerIso L n) s]
      ext y
      exact (mem_generatingLocus_iff_nonvanishing _ _ _).trans (hy y).symm
    exact ⟨n, hn, t, heq.symm ▸ hx, heq.symm ▸ hU⟩

/-- A fibre-ample invertible module on a proper scheme over a locally
Noetherian scheme is ample on the preimage of some affine neighbourhood. -/
theorem exists_moduleIsAmple_fibreNeighbourhood {S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] (L : X.Modules) [L.IsInvertible] (s : S)
    (hL : Scheme.Modules.IsAmple (f.fiber s) ((pullback (f.fiberι s)).obj L)) :
    ∃ V : S.Opens, s ∈ V ∧ IsAffineOpen V ∧
      Scheme.Modules.IsAmple (f ⁻¹ᵁ V).toScheme ((pullback (f ⁻¹ᵁ V).ι).obj L) := by
  let B := modelLineBundle L
  have hB : ((LineBundle.pullback (f.fiberι s)).obj B).IsAmple := by
    change (modelLineBundle ((pullback (f.fiberι s)).obj L)).IsAmple
    exact (modelLineBundle_isAmple_iff _).mpr hL
  obtain ⟨V, hsV, hV, h⟩ := properFibreAmpleSpreading X S f B s hB
  have h' : (modelLineBundle ((pullback (f ⁻¹ᵁ V).ι).obj L)).IsAmple := h
  exact ⟨V, hsV, hV, (modelLineBundle_isAmple_iff _).mp h'⟩

/-- On a proper scheme over a Noetherian local ring, a module ample on the
closed fibre is ample on the total scheme. -/
theorem moduleIsAmple_of_closedFibre {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules) [L.IsInvertible]
    (hL : Scheme.Modules.IsAmple (f.fiber (IsLocalRing.closedPoint R))
      ((pullback (f.fiberι (IsLocalRing.closedPoint R))).obj L)) : Scheme.Modules.IsAmple X L := by
  obtain ⟨V, hV, -, h⟩ := exists_moduleIsAmple_fibreNeighbourhood f L (IsLocalRing.closedPoint R) hL
  have hVtop : V = (⊤ : (Spec (.of R)).Opens) := (IsLocalRing.closedPoint_mem_iff V).mp hV
  have htop : f ⁻¹ᵁ V = ⊤ :=
    (congrArg (fun W : (Spec (.of R)).Opens ↦ f ⁻¹ᵁ W) hVtop).trans (Scheme.Hom.preimage_top f)
  let j := (f ⁻¹ᵁ V).ι
  have : IsIso j := Scheme.Opens.isIso_ι_of_eq_top htop
  have h' := isAmple_tensorPullback_of_isAffineHom (inv j) _ h
  have : ((tensorPullback (inv j)).obj ((pullback j).obj L)).IsInvertible :=
    ((invertible_pullback_tensor (inv j)).1 _).2
  obtain ⟨adj⟩ := nonempty_tensorPullbackAdjunction (inv j)
  let e := (adj.leftAdjointUniq (pullbackPushforwardAdjunction (inv j))).app ((pullback j).obj L) ≪≫
    (pullbackComp (inv j) j).app L ≪≫
    (pullbackCongr (IsIso.inv_hom_id j)).app L ≪≫ (pullbackId X).app L
  have : ((𝟭 X.Modules).obj L).IsInvertible := inferInstanceAs L.IsInvertible
  exact (isAmple_iff_of_iso e).mp h'

end Langlands.AbelianScheme
