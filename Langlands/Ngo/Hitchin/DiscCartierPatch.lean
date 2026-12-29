import Langlands.Ngo.Hitchin.BoundaryDisc
import Langlands.GroupScheme.TorsorCartierPatchProof
import Langlands.GroupScheme.TorsorModificationProof
import WeilConjectures.AlgebraicGeometry.Curve.ClosedPoint
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Unramified.Field

/-! # The Cartier patch of one coordinate disc on the original curve -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Scheme.IdealSheafData
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

-- The single disc version of the second truncation calculation in FamilyDiscPatchProof.
section
variable {A B : Type u} [CommRing A] [CommRing B]

private def ringIdeal (J : (Spec (CommRingCat.of A)).IdealSheafData) : Ideal A :=
  (J.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso _).hom.hom

private lemma ringIdeal_le {J L : (Spec (CommRingCat.of A)).IdealSheafData} :
    ringIdeal J ≤ ringIdeal L ↔ J ≤ L := by
  constructor
  · intro h
    apply le_of_isAffine
    have e (I : (Spec (CommRingCat.of A)).IdealSheafData) :
        (ringIdeal I).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = I.ideal ⟨⊤, isAffineOpen_top _⟩ := by
      rw [ringIdeal, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
        CommRingCat.hom_id, Ideal.map_id]
    rw [← e, ← e L]
    exact Ideal.map_mono h
  · exact fun h => Ideal.map_mono (h _)

private lemma ringIdeal_ker (f : A →+* B) :
    ringIdeal (Spec.map (CommRingCat.ofHom f)).ker = RingHom.ker f := by
  rw [ringIdeal, Scheme.Hom.ker_apply]
  let g := CommRingCat.ofHom f
  have e : RingHom.ker (Spec.map g).appTop.hom =
      Ideal.comap (Scheme.ΓSpecIso _).hom.hom (RingHom.ker g.hom) := by
    rw [RingHom.comap_ker, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_naturality,
      CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1]
  change Ideal.map _ (RingHom.ker (Spec.map g).appTop.hom) = _
  rw [e]
  exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).2 _

private abbrev zeroSection (A : Type u) [CommRing A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (PowerSeries A)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := A)))

private instance zero_closed : IsClosedImmersion (zeroSection A) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (PowerSeries.constantCoeff (R := A))) PowerSeries.constantCoeff_surj

private lemma zero_ideal : ringIdeal (zeroSection A).ker = Ideal.span {PowerSeries.X} := by
  rw [zeroSection, ringIdeal_ker]
  ext
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

private lemma zero_cartier : (zeroSection A).ker.IsInvertible := by
  apply IsInvertible.of_isAffine
  rw [Scheme.Hom.ker_apply]
  have h : (ringIdeal (zeroSection A).ker).IsRegularPrincipal := by
    rw [zero_ideal]
    exact Ideal.isRegularPrincipal_span_singleton_of_isRegular
      ⟨PowerSeries.X_mul_injective, PowerSeries.mul_X_injective⟩
  have h' := h.map_of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries A))).inv.hom)
    (ConcreteCategory.bijective_of_isIso _)
  rwa [ringIdeal, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
    CommRingCat.hom_id, Ideal.map_id, Scheme.Hom.ker_apply] at h'

end

section Truncation
variable {K : Type u} [Field K]

private lemma disc_ideal (J : (Spec (CommRingCat.of (PowerSeries K))).IdealSheafData)
    (h : J ≤ (zeroSection K).ker)
    (hn : ¬ J ≤ (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2})))).ker) :
    J = (zeroSection K).ker := by
  rw [← ringIdeal_le, zero_ideal] at h
  rw [← ringIdeal_le, ringIdeal_ker, Ideal.mk_ker] at hn
  obtain ⟨z, hz, hnz⟩ := Set.not_subset.mp hn
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp (h hz)
  have hw : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro he
    obtain ⟨u, rfl⟩ := PowerSeries.X_dvd_iff.mpr he
    exact hnz (Ideal.mem_span_singleton.mpr ⟨u, by rw [pow_two, mul_assoc]⟩)
  apply le_antisymm
  · rwa [← ringIdeal_le, zero_ideal]
  · rw [← ringIdeal_le, zero_ideal, Ideal.span_singleton_le_iff_mem]
    exact (Ideal.mul_unit_mem_iff_mem _ hw).mp hz

private lemma reduced_spec {B : Type u} [CommRing B] (f : Spec (CommRingCat.of B) ⟶
    Spec (CommRingCat.of K)) [FormallyUnramified f] [LocallyOfFiniteType f] :
    _root_.IsReduced B := by
  let g := Spec.preimage f
  have hu : FormallyUnramified (Spec.map g) := by simp [g]; infer_instance
  have ht : LocallyOfFiniteType (Spec.map g) := by simp [g]; infer_instance
  let := g.hom.toAlgebra
  have : Algebra.FiniteType K B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  have : Algebra.FormallyUnramified K B :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp hu
  exact Algebra.FormallyUnramified.isReduced_of_field K B

private lemma truncation_nonreduced :
    ¬ _root_.IsReduced (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2}) := by
  intro h
  let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2})
  have hn : IsNilpotent (q PowerSeries.X) := ⟨2, by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
  have he := hn.eq_zero
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_two] at he
  obtain ⟨z, hz⟩ := he
  have : (1 : PowerSeries K) = PowerSeries.X * z :=
    PowerSeries.X_mul_injective (by dsimp; rw [mul_one, ← mul_assoc, ← hz])
  simpa using congrArg PowerSeries.constantCoeff this

end Truncation

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {J K : CommGroupScheme X.left} {D : Support (X := X) K} {v : D.bad} (d : D.Disc v)
local notation "O" => PowerSeries k

private lemma centre_over : d.d.point ≫ X.hom = 𝟙 _ := by
  have he : (family X (Over.mk (𝟙 (Spec (.of k))))).hom ≫ X.hom =
      projection X (Over.mk (𝟙 (Spec (.of k)))) := by
    change pullback.snd (𝟙 _) X.hom ≫ X.hom = pullback.fst _ _
    rw [← pullback.condition, Category.comp_id]
  rw [FormalDisc.point, FormalDisc.toCurve, Category.assoc, Category.assoc, he, d.d.over,
    ← Spec.map_comp, ← Spec.map_id]
  congr 1

private lemma centre_comap : d.d.point.ker.comap d.p = (zeroSection k).ker := by
  have : IsClosedImmersion d.d.point := isClosedImmersion_of_comp_eq_id X.hom _ d.centre_over
  apply disc_ideal
  · rw [comap_le_ker_iff]
    exact le_rfl
  · rw [comap_le_ker_iff]
    intro h
    let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {(PowerSeries.X : O) ^ 2}))) ≫ d.p
    have hf : IsClosedImmersion f := by
      have : IsIso (family X (Over.mk (𝟙 (Spec (.of k))))).hom :=
        inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
      dsimp only [f, p, FormalDisc.toCurve]
      rw [← Category.assoc]
      have := d.d.isClosedImmersion 2
      infer_instance
    let g := IsClosedImmersion.lift d.d.point f h
    have : IsClosedImmersion (g ≫ d.d.point) := by
      rw [show g ≫ d.d.point = f from IsClosedImmersion.lift_fac _ _ _]
      exact hf
    have := IsClosedImmersion.of_comp g d.d.point
    exact truncation_nonreduced (K := k) (reduced_spec g)

private lemma centre_range : (d.d.point.ker.support : Set X.left) = {v.val} := by
  have : IsClosedImmersion d.d.point := isClosedImmersion_of_comp_eq_id X.hom _ d.centre_over
  rw [Scheme.Hom.support_ker, d.d.point.isClosedEmbedding.isClosed_range.closure_eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact (congrArg d.d.point (Subsingleton.elim z (IdentityComponent.basePoint k))).trans d.centre
  · exact Set.singleton_subset_iff.mpr ⟨_, d.centre⟩

private lemma centre_iso : IsIso (pullback.snd d.p d.d.point.ker.subschemeι) := by
  have : IsClosedImmersion d.d.point := isClosedImmersion_of_comp_eq_id X.hom _ d.centre_over
  let l := IsClosedImmersion.lift d.d.point.ker.subschemeι d.d.point (ker_subschemeι _).le
  have hl : IsIso l := IsClosedImmersion.isIso_lift _ _ (ker_subschemeι _)
  have hp := isPullback_of_isClosedImmersion (zeroSection k) d.d.point.ker.subschemeι l d.p
    (IsClosedImmersion.lift_fac _ _ _).symm (by rw [ker_subschemeι, d.centre_comap])
  rw [← hp.isoPullback_inv_snd]
  infer_instance

private lemma puncture_range {L : CommRingCat.{u}} (A : CommAlgCat.{u} L) :
    Set.range (puncture A).left = ((zeroSection A).ker.support :
      Set (Spec (CommRingCat.of (PowerSeries A))))ᶜ := by
  rw [Scheme.Hom.support_ker, (zeroSection A).isClosedEmbedding.isClosed_range.closure_eq]
  change Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries A) (LaurentSeries A))) =
    (Set.range (PrimeSpectrum.comap (PowerSeries.constantCoeff (R := A))))ᶜ
  have hk : RingHom.ker (PowerSeries.constantCoeff (R := A)) = Ideal.span {PowerSeries.X} := by
    ext
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  rw [PrimeSpectrum.localization_away_comap_range (LaurentSeries A) PowerSeries.X,
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    range_comap_of_surjective _ _ PowerSeries.constantCoeff_surj, hk, PrimeSpectrum.zeroLocus_span]

local notation "A" => CommAlgCat.of (CommRingCat.of k) k

/-- The complement of the mark and its coordinate disc form a Cartier patch. -/
theorem cartier [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] :
    FppfTorsor.IsCartierPatch d.d.point.ker d.toComplement d.toDisc := by
  have hu : IsOpenImmersion (Over.mk (D.complement v).ι).hom :=
    inferInstanceAs (IsOpenImmersion (D.complement v).ι)
  have hp : IsOpenImmersion d.toDisc.left :=
    IsOpenImmersion.of_isLocalization (R := O) (S := LaurentSeries k) PowerSeries.X
  have hU : Set.range (Over.mk (D.complement v).ι).hom = (d.d.point.ker.support : Set X.left)ᶜ := by
    rw [d.centre_range]
    exact Scheme.Opens.range_ι _
  refine ⟨Scheme.Hom.isInvertible_ker_of_smoothOfRelativeDimension_one X.hom _ d.centre_over,
    hu, Opens.ext hU, IsAffineHom.of_comp d.p X.hom, ?_, d.centre_iso, ?_⟩
  · change (d.d.point.ker.comap d.p).IsInvertible
    rw [d.centre_comap]
    exact zero_cartier
  · apply IsOpenImmersion.isPullback _ _ _ _ ((Over.w d.toDisc).trans (Over.w d.toComplement).symm)
    symm
    apply Opens.ext
    change Set.range (puncture A).left = d.p ⁻¹' Set.range (Over.mk (D.complement v).ι).hom
    rw [hU, Set.preimage_compl, ← coe_support_comap, d.centre_comap]
    exact puncture_range A

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
