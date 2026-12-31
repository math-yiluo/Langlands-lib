import Langlands.Endoscopy.SimultaneousTransfer.TorusSpectrum
import Langlands.Endoscopy.SimultaneousTransfer.NormSupport
import Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.MaximalTorusRationalConjugacyFinitenessProof

/-! # Compact rational representatives for the norms of a compact set -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open StableRepresentatives
open scoped PointInstances
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace NormData
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormData α θ)
local notation "K" => AlgebraicClosure F
local notation "GK" => baseChanged F (AlgebraicClosure F) G
local notation "HK" => baseChanged F (AlgebraicClosure F) H
local notation "up" => rationalExtend F (AlgebraicClosure F) H
local notation "src" => rationalExtend F (AlgebraicClosure F) G
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

/-- The geometric target coordinate relative to the chart's central twisted origin. -/
def normalizedTarget (x : rationalPoints H) : rationalPoints HK := up x * N.chart.e'⁻¹

private theorem normalized_conj (g x : rationalPoints HK) :
    (twistK θ).conj g x * N.chart.e'⁻¹ = g⁻¹ * (x * N.chart.e'⁻¹) * g := by
  have h := conj_at_origin ((BC).mapIso θ) N.chart.e' g (x * N.chart.e'⁻¹)
  rw [inv_mul_cancel_right, N.chart.central, Iso.refl_hom, rationalPoints.map_apply (𝟙 _),
    Grp.id_hom_hom, Category.comp_id] at h
  exact mul_inv_eq_iff_eq_mul.mpr h

variable [CharZero F] [LocallyOfFiniteType H.X.hom]

private theorem place {n : ℕ} {T : Fin n → CommGroupScheme (Spec (CommRingCat.of F))}
    (j : ∀ a, (T a).toGrp ⟶ H)
    (cover : ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ H),
      IsMaximalTorus i → ∃ a, SubgroupConjugate i (j a))
    {x : rationalPoints H} (hx : N.Strong x) :
    ∃ (g : rationalPoints H) (a : Fin n), up ((rationalTwist θ).conj g x) * N.chart.e'⁻¹ ∈
      (rationalPoints.map ((BC).map (j a))).range := by
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ x).hom
  have hZ := N.target_torus hx hi
  let S : CommGroupScheme (Spec (CommRingCat.of F)) := { Z with comm := hZ.isCommMonObj }
  obtain ⟨M, m, hm, f, hf⟩ := exists_maximalTorus_extension_of_finiteType H (T := S) i hZ hc
  obtain ⟨a, g, e, hg⟩ := cover M m hm
  obtain ⟨z, hz⟩ := mem_range_of_fixed hi (up x * N.chart.e'⁻¹) (by
    apply (conj_eq_self_iff θ x _).mp
    apply mul_right_cancel (b := N.chart.e'⁻¹)
    rw [N.normalized_conj, inv_mul_cancel, one_mul])
  have he : i ≫ (H.innerIso g).hom = (f ≫ e.hom) ≫ j a := by
    rw [← hf, Category.assoc, hg, Category.assoc]
  refine ⟨g⁻¹, a, rationalPoints.map ((BC).map (f ≫ e.hom)) z, ?_⟩
  rw [conj_ext, N.normalized_conj, map_inv, inv_inv, ← hz]
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
    ← Grp.comp_hom_hom, ← Functor.map_comp, ← he, Functor.map_comp, baseChange_innerIso_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    rationalExtend_eq_baseChangeBasePoint]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Compact support up to rational twisted conjugacy, uniformly over a compact
set on the source. Neither compact set is required to avoid singular points. -/
theorem compact_representatives (hα : FiniteGeometricOuterOrder α)
    (hH : IsConnectedReductive H) {S : Set (rationalPoints G)} (hs : IsCompact S) :
    ∃ C : Set (rationalPoints H), IsCompact C ∧ ∀ p ∈ S, ∀ x, N.Strong x → N.Related x p →
      ∃ g, (rationalTwist θ).conj g x ∈ C := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have : IsAffine (GK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback G.X.hom (baseMap F K))
    infer_instance
  have : IsAffine (HK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback H.X.hom (baseMap F K))
    infer_instance
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  have : LocallyOfFiniteType (HK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd H.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
  let : TopologicalSpace (rationalPoints HK) := rationalPointTopology K (HK).X
  have := rationalPoint_isTopologicalGroup K HK
  have hsrc : Continuous src := (RegularSlice.closed_extend (J := G)
    (algebraMap_isometry F K).isClosedEmbedding).continuous
  obtain ⟨k, hk, L, hL, hpow⟩ := N.chart.compact_power hα (hs.image hsrc)
  obtain ⟨n, T, j, hj, cover⟩ := maximalTorusRationalConjugacyFiniteness F H hH
  let TK := fun a => (CommGroupScheme.baseChange (baseMap F K)).obj (T a)
  have ht (a : Fin n) : IsTorus (TK a).toGrp := (hj a).1.baseChange
  choose U hU bound using fun a => CompactSpectrum.torus_power (T := TK a) (G := HK)
    (ht a) ((BC).map (j a)) hL hk
  have hw : IsClosedEmbedding N.normalizedTarget :=
    (Homeomorph.mulRight N.chart.e'⁻¹).isClosedEmbedding.comp
    (RegularSlice.closed_extend (J := H) (algebraMap_isometry F K).isClosedEmbedding)
  refine ⟨_, hw.isCompact_preimage (isCompact_iUnion hU), ?_⟩
  intro p hp x hx hxp
  obtain ⟨g, a, ha⟩ := N.place j cover hx
  obtain ⟨y, hy⟩ := hpow (src p) ⟨p, hp, rfl⟩ (up x) (by
    rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint]
    exact hxp)
  refine ⟨g, Set.mem_iUnion.mpr ⟨a, bound a _ ha ((up g)⁻¹ * y) ?_⟩⟩
  unfold normalizedTarget
  rw [conj_ext, N.normalized_conj]
  have eq : ((up g)⁻¹ * (up x * N.chart.e'⁻¹) * up g) ^ k =
      (up g)⁻¹ * (up x * N.chart.e'⁻¹) ^ k * up g := by
    simpa only [inv_inv] using
      (conj_pow (a := (up g)⁻¹) (b := up x * N.chart.e'⁻¹) (i := k))
  rw [eq, mul_inv_rev, inv_inv]
  simpa only [mul_assoc, mul_inv_cancel_left] using hy

end NormData

/-- The geometric compact support hypothesis follows from rational compact
representatives for the strong norms. -/
theorem LocalMatching.boundedNorm {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y) : A.BoundedNorm := by
  intro S hs
  obtain ⟨C, hc, H⟩ := A.N.compact_representatives X.D.finiteOrder
    Y.E.downstairs.isConnectedReductive hs
  refine ⟨C, hc, ?_⟩
  intro p hp x hx hxp
  obtain ⟨g, hg⟩ := H p hp x hx hxp
  exact ⟨_, hg, (geometricConjugate_iff Y.θ _ _).mpr ⟨_, (conj_ext Y.θ g x).symm⟩⟩

end Langlands.Endoscopy.SimultaneousTransfer
