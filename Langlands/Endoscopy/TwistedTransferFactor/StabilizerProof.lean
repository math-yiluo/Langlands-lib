import Langlands.Endoscopy.TwistedTransferFactor.Stabilizer
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Absolute.RegularCocharacterBorel
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private theorem coroot_height (P : SplitPinning G) (a : P.Iso P) (i : P.rootIndex) :
    P.base.flip.height (a.indexEquiv i) = P.base.flip.height i := by
  classical
  obtain ⟨c, -, -, hc⟩ := P.base.flip.exists_root_eq_sum_int i
  have hs (j) : j ∈ P.base.flip.support ↔ a.indexEquiv j ∈ P.base.flip.support :=
    a.simple_iff j
  have hv : P.rootDatum.flip.root (a.indexEquiv i) =
      ∑ j ∈ P.base.flip.support, c (a.indexEquiv.symm j) • P.rootDatum.flip.root j := by
    let f := (cocharacterLattice.congr a.torusIso).toAddMonoidHom
    have hf (j) : f (P.rootDatum.flip.root j) = P.rootDatum.flip.root (a.indexEquiv j) :=
      a.coroot_eq j
    rw [← hf, hc, map_sum]
    exact Finset.sum_equiv a.indexEquiv hs fun j _ => by
      rw [map_zsmul, hf, Equiv.symm_apply_apply]
  rw [RootPairing.Base.height_eq_sum hv, RootPairing.Base.height_eq_sum hc]
  exact (Finset.sum_equiv a.indexEquiv hs fun j _ => by rw [Equiv.symm_apply_apply]).symm

private theorem fixed_regular (P : SplitPinning G) (a : P.Iso P) :
    ∃ ν : cocharacterLattice P.torus, IsRegularCocharacter P.inclusion ν ∧
      ν ≫ a.torusIso.hom = ν := by
  classical
  let := Fintype.ofFinite P.rootIndex
  let := P.isReduced
  refine ⟨BasedBorelExponent.positiveCorootSum P.rootDatum P.base, ?_, ?_⟩
  · intro α hα
    rw [← P.isRootDatum.2.1] at hα
    obtain ⟨i, rfl⟩ := hα
    rw [← P.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero _ _ _
  · rw [← cocharacterLattice.congr_apply]
    unfold BasedBorelExponent.positiveCorootSum Langlands.IntegralWeylVector.positiveRootSum
    rw [map_sum]
    apply Finset.sum_equiv a.indexEquiv
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RootPairing.Base.isPos_iff,
        coroot_height P a]
    · intro i _
      exact a.coroot_eq i

private theorem mem_torus_of_commutes [CharZero K] (P : SplitPinning G) (a : P.Iso P)
    (x : rationalPoints G)
    (hx : ∀ s, rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s = s →
      x * rationalPoints.map P.inclusion s = rationalPoints.map P.inclusion s * x) :
    x ∈ (rationalPoints.map P.inclusion).range := by
  obtain ⟨ν, hν, ha⟩ := fixed_regular P a
  let j := CommGroupScheme.groupHom ν ≫ P.inclusion
  have hc : x ∈ centralizerPoints j := by
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    rw [mem_centralizerPoints]
    apply Grp.hom_ext
    apply isSplitTorus_gm.hom_ext_kpoints
    intro z
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    let s := rationalPoints.map (CommGroupScheme.groupHom ν) z
    have hs : rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s = s := by
      change (z ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫
        (CommGroupScheme.groupHom a.torusIso.hom).hom.hom = _
      rw [Category.assoc, ← Grp.comp_hom_hom]
      change z ≫ (CommGroupScheme.groupHom (ν ≫ a.torusIso.hom)).hom.hom = _
      rw [ha]
      rfl
    have he : z ≫ j.hom.hom = rationalPoints.map P.inclusion s := by
      unfold j
      rw [Grp.comp_hom_hom, ← Category.assoc]
      rfl
    rw [he, hx s hs, mul_inv_cancel_right]
  have hm := centralizerPoints_le_torusCentralizer j hc
  unfold j at hm
  rw [torusCentralizer_gm_eq_dynamicCentralizer,
    centralizer_comp_eq_range_of_isRegular P.isConnectedReductive P.isSplitTorus
      P.inclusion P.isMaximalTorus ν hν] at hm
  exact SubgroupFunctor.mem_range.mp hm

private theorem pinning_injective (P : SplitPinning G) :
    Function.Injective (rationalPoints.map P.inclusion) := by
  have : Mono P.inclusion.hom.hom := P.isMaximalTorus.2.1.mono_overHom
  exact fun _ _ h => (cancel_mono P.inclusion.hom.hom).mp h

private theorem toral_action (θ : G ≅ G) (P : SplitPinning G) (e : rationalPoints G)
    (a : P.Iso P) (ha : a.groupIso = adjointAt θ e) (s t : rationalPoints P.torus.toGrp) :
    (rationalTwist θ).conj (rationalPoints.map P.inclusion s)
        (rationalPoints.map P.inclusion t * e) =
      rationalPoints.map P.inclusion
        (s⁻¹ * t * rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s) * e := by
  let i := rationalPoints.map P.inclusion
  have hs : rationalPoints.map (adjointAt θ e).hom (i s) =
      i (rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s) := by
    change (s ≫ P.inclusion.hom.hom) ≫ (adjointAt θ e).hom.hom.hom =
      (s ≫ (CommGroupScheme.groupHom a.torusIso.hom).hom.hom) ≫ P.inclusion.hom.hom
    rw [← ha, Category.assoc, ← Grp.comp_hom_hom, a.square, Grp.comp_hom_hom, Category.assoc]
  rw [map_mul, map_mul, map_inv, ← hs]
  change (i s)⁻¹ * (i t * e) * (i s ≫ θ.hom.hom.hom) = _
  rw [rationalPoints.map_apply (adjointAt θ e).hom, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  simp only [i, mul_assoc, inv_mul_cancel, mul_one]

private theorem toral_mem (θ : G ≅ G) (P : SplitPinning G) (e : rationalPoints G)
    (a : P.Iso P) (ha : a.groupIso = adjointAt θ e) (s t : rationalPoints P.torus.toGrp) :
    rationalPoints.map P.inclusion s ∈
      (rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e) ↔
    rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s = s := by
  change (rationalTwist θ).conj _ _ = _ ↔ _
  rw [toral_action θ P e a ha, mul_left_inj, (pinning_injective P).eq_iff,
    mul_comm s⁻¹ t, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]

/-- The entire twisted stabilizer of a toral representative with commutative
stabilizer is the image of the fixed points of the pinned torus. -/
theorem toral_stabilizer [CharZero K] (θ : G ≅ G) (P : SplitPinning G) (e : rationalPoints G)
    (a : P.Iso P) (ha : a.groupIso = adjointAt θ e) (t : rationalPoints P.torus.toGrp) :
    IsMulCommutative ((rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e)) ↔
      ∀ x, x ∈ (rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e) ↔
        ∃ s, rationalPoints.map P.inclusion s = x ∧
          rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s = s := by
  rw [isMulCommutative_iff_of_setLike]
  constructor
  · intro h x
    constructor
    · intro hx
      obtain ⟨s, rfl⟩ := mem_torus_of_commutes P a x fun u hu =>
        h x hx _ ((toral_mem θ P e a ha u t).mpr hu)
      exact ⟨s, rfl, (toral_mem θ P e a ha s t).mp hx⟩
    · rintro ⟨s, rfl, hs⟩
      exact (toral_mem θ P e a ha s t).mpr hs
  · intro h x hx y hy
    obtain ⟨s, rfl, _⟩ := (h x).mp hx
    obtain ⟨u, rfl, _⟩ := (h y).mp hy
    rw [← map_mul, ← map_mul, mul_comm]

variable {θ : G ≅ G} {β : H ≅ H}

private theorem in_torus_of_lift [CharZero K] (N : NormChart θ β)
    {t u : rationalPoints N.P.torus.toGrp}
    (ht : IsMulCommutative ((rationalTwist θ).centralizer (N.sourceT t * N.e)))
    (hu : N.ξPoints u = N.ξPoints t)
    (x : rationalPoints G) (hx : (rationalTwist θ).conj x N.e = N.e)
    (hx' : x⁻¹ * N.sourceT t * x = N.sourceT u) : x ∈ N.sourceT.range := by
  have hk : N.ξPoints (u * t⁻¹) = 1 := by rw [map_mul, map_inv, hu, mul_inv_cancel]
  obtain ⟨s, hs⟩ := (N.kernel _).mp hk
  have hconj : (rationalTwist θ).conj x (N.sourceT t * N.e) = N.sourceT u * N.e := by
    change x⁻¹ * N.e * rationalPoints.mapEquiv θ x = N.e at hx
    change x⁻¹ * (N.sourceT t * N.e) * rationalPoints.mapEquiv θ x = _
    rw [mul_assoc] at hx
    rw [← hx']
    simp only [mul_assoc, inv_mul_eq_iff_eq_mul.mp hx]
  have hmem : x * N.sourceT s ∈ (rationalTwist θ).centralizer (N.sourceT t * N.e) := by
    change (rationalTwist θ).conj _ _ = _
    rw [Endoscopy.TwistedSpace.conj_mul, hconj, toral_action θ N.P N.e N.a N.pinned,
      mul_inv_eq_iff_eq_mul.mp hs, ← mul_assoc, inv_mul_cancel_left, mul_comm _ t,
      mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨v, hv, _⟩ := ((toral_stabilizer θ N.P N.e N.a N.pinned t).mp ht _).mp hmem
  exact ⟨v * s⁻¹, by rw [map_mul, map_inv, hv, mul_inv_cancel_right]⟩

theorem stabilizer : StabilizerStatement.{u} := by
  constructor
  · intro K _ _ _ G _ θ P e a ha t
    exact toral_stabilizer θ P e a ha t
  intro K _ _ _ G H _ _ θ β N hW t ht y hy hc
  obtain ⟨x, hx, hlift⟩ := hW y
    (fun v => (Subgroup.mem_normalizer_iff''.mp hy _).mp ⟨v, rfl⟩)
    (fun v => (Subgroup.mem_normalizer_iff.mp hy _).mp ⟨v, rfl⟩)
  obtain ⟨u, hu, hu'⟩ := hlift t
  have hξ : N.ξPoints u = N.ξPoints t := by
    apply pinning_injective N.Q
    rw [← hu', mul_assoc, ← hc.eq, inv_mul_cancel_left]
  obtain ⟨s, rfl⟩ := in_torus_of_lift N ht hξ x hx hu
  apply mem_torus_of_commutes N.Q (SplitPinning.Iso.refl N.Q)
  intro v _
  obtain ⟨w, rfl⟩ := N.onto v
  obtain ⟨z, hz, hz'⟩ := hlift w
  have he : w = z := by
    apply pinning_injective N.P
    rw [← hz, ← map_inv, ← map_mul, ← map_mul, mul_comm s⁻¹ w, mul_assoc, inv_mul_cancel, mul_one]
  subst z
  exact (inv_mul_eq_iff_eq_mul.mp (by rwa [mul_assoc] at hz' : y⁻¹ *
    (N.targetT (N.ξPoints w) * y) = N.targetT (N.ξPoints w))).symm

end Langlands.Endoscopy.TwistedTransferFactor
