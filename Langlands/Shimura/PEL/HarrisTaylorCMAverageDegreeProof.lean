import Langlands.Shimura.PEL.HarrisTaylorCMAverageDegreeStatement
import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeNaturalityProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion
import Langlands.CategoryTheory.RationalizationDenominators

/-! # Integral multiples of a CM average and their base changes -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization

open private Langlands.AbelianScheme.PolarizedFiniteLevel.isIsogeny_of_geometricFibre from
  Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
    {X : AbelianScheme S} {P : Prerequisites.{0}} {J : InitialPolarization P X}
    {M : Type} [Field M] [NumberField M] [IsCMField M] {ρ : M →ₐ[ℚ] End0 X} {H : CMTraceBasis M}
    {q : ℚ} {N : ℕ} {f : X ⟶ J.W.dual P}

private theorem pull_average
    (hf : homToHom0 f = q • J.W.cmAverage P ρ.toRingHom (homToHom0 J.lam) H) (b : T ⟶ S) :
    homToHom0 (J.W.pullbackMap P b (J.pull b).W f) = q • (J.pull b).W.cmAverage P
      ((rationalBaseChangeEnd b X).comp ρ).toRingHom (homToHom0 (J.pull b).lam) H := by
  let e := J.W.baseChangeIso P b (J.pull b).W
  let a := ((comp0 _ _ _).flip (homToHom0 e.hom)).comp (rationalBaseChangeHom b (A := X))
  have ha : a (homToHom0 f) = homToHom0 (J.W.pullbackMap P b (J.pull b).W f) := by
    change comp0 _ _ _ (rationalBaseChangeHom b (Rationalization.ofHom f)) (homToHom0 e.hom) = _
    rw [rationalBaseChangeHom_ofHom]
    exact comp0_homToHom0 _ _
  rw [← ha, hf, map_smul]
  simp only [DualWitness.cmAverage, map_sum, map_smul]
  apply congrArg (q • ·)
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (H.weight j • ·)
  exact J.W.rationalPullback_baseChange P J.W b (J.pull b).W (J.pull b).W
    dualAbelianBaseChangeNaturality (ρ (H.basis j)).asHom J.lam

/-- The multiplier and degree survive base change with the prescribed
comparison of dual presentations. -/
theorem IsAverageModel.pull (h : J.IsAverageModel ρ H q N f) (b : T ⟶ S) :
    (J.pull b).IsAverageModel ((rationalBaseChangeEnd b X).comp ρ) H q N
      (J.W.pullbackMap P b (J.pull b).W f) := by
  obtain ⟨hq, hN, he, hf, hdeg⟩ := h
  let e := J.W.baseChangeIso P b (J.pull b).W
  have hg := hf.baseChange b
  refine ⟨hq, hN, pull_average he b, hg.comp (isIsogeny_of_iso e), ?_⟩
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  let : IsFinite (hom ((baseChange b).map f)) := hg.1
  let : Flat (hom ((baseChange b).map f)) := hg.2.1
  unfold DualWitness.pullbackMap
  rw [hom_comp]
  exact (hdeg.of_isPullback (hom_baseChange_isPullback b f)).post_iso (underlyingSchemeIso e)

/-- A representative on a geometric fibre is an actual polarization. -/
theorem polarization_of_average {k : Type} [Field k] [IsAlgClosed k]
    {B : AbelianScheme (Spec (.of k))} (L : InitialPolarization P B)
    (σ : M →ₐ[ℚ] End0 B) (H : CMTraceBasis M)
    (hq : 0 < q) {g : B ⟶ L.W.dual P}
    (hg : homToHom0 g = q • L.W.cmAverage P σ.toRingHom (homToHom0 L.lam) H) :
    L.W.IsPolarization P g := by
  obtain ⟨m, μ, hm, hμ, he⟩ := L.W.cmAverage_isRationalPolarization P σ.toRingHom L.rational H
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  apply L.W.isPolarization_of_positive_rational_multiple P hμ (div_pos hq hm')
  rw [hg, he, smul_smul, div_mul_cancel₀ _ hm'.ne']

private theorem isogeny_of_average (hq : 0 < q)
    (hf : homToHom0 f = q • J.W.cmAverage P ρ.toRingHom (homToHom0 J.lam) H) : IsIsogeny f := by
  apply Langlands.AbelianScheme.PolarizedFiniteLevel.isIsogeny_of_geometricFibre
  intro k _ _ b
  have h := (polarization_of_average (J.pull b) ((rationalBaseChangeEnd b X).comp ρ) H hq
    (pull_average hf b)).1
  let e := J.W.baseChangeIso P b (J.pull b).W
  have h' := h.comp (isIsogeny_of_iso e.symm)
  change IsIsogeny (((baseChange b).map f ≫ e.hom) ≫ e.inv) at h'
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'

omit [QuasiSeparatedSpace S] in
private theorem constant_rank [IsLocallyNoetherian S] [ConnectedSpace S]
    {Y : AbelianScheme S} (g : X ⟶ Y) (hg : IsIsogeny g) :
    ∃ N : ℕ, 0 < N ∧ HasConstantDegree (hom g) N := by
  have : ConnectedSpace Y.X.left := GeometricallyConnected.connectedSpace Y.X.hom Y.X.hom.isOpenMap
  obtain ⟨z⟩ := (inferInstance : Nonempty Y.X.left)
  let : IsFinite (hom g) := hg.1
  let : Flat (hom g) := hg.2.1
  let : IsLocallyNoetherian Y.X.left := LocallyOfFiniteType.isLocallyNoetherian Y.X.hom
  exact ⟨(hom g).finrank z, (Scheme.Hom.one_le_finrank_iff_surjective _).mpr hg.2.2 z,
    fun y => (isLocallyConstant_finrank_of_isIsogeny g hg).apply_eq_of_preconnectedSpace y z⟩

/-- Square a signed denominator to obtain a positive common multiplier. -/
theorem averageDegree : AverageDegreeStatement := by
  intro S hs hl hc X P J M hM hnum hcm ρ H
  let a := J.W.cmAverage P ρ.toRingHom (homToHom0 J.lam) H
  obtain ⟨n, hn, f, hf⟩ := Rationalization.exists_integral_multiple a
  let m := (n * n).toNat
  have hm : (m : ℚ) = (n : ℚ) * n := by
    rw [← Int.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (mul_self_nonneg n)]
  have hp : (0 : ℚ) < m := hm.symm ▸ mul_self_pos.mpr (Int.cast_ne_zero.mpr hn)
  have he : homToHom0 (n • f) = (m : ℚ) • a := by
    rw [map_zsmul, show homToHom0 f = n • a from hf, hm, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  have hi := isogeny_of_average (J := J) (ρ := ρ) (H := H) hp he
  obtain ⟨N, hN, hdeg⟩ := constant_rank _ hi
  exact ⟨m, N, n • f, hp, hN, he, hi, hdeg⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization
