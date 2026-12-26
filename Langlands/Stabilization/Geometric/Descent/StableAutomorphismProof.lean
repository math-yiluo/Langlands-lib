import Langlands.Stabilization.Geometric.Descent.StableAutomorphism
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Rational automorphisms of a quasi-split descendant realizing stable components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison GroupScheme.GaloisPoint
open TwistedElliptic (Geom Gal geometricPoint overClosure geomEquiv)

namespace StableAutomorphismProof

variable {F : Type u} [Field F] [CharZero F]
    {A B D : GroupScheme (Spec (CommRingCat.of F))} (hB : IsConnectedReductive B)
    (s : rationalPoints B) (p : A ⟶ B) (k : D ⟶ A)

local notation "C" => (fullCentralizer hB s)

/-- Points of `A` whose image in `B` lies in the full centralizer of `s`. -/
abbrev centralizerPreimage : SubgroupFunctor A :=
  (SubgroupFunctor.range (C).hom).comap p

/-- The descendant is normalized by the preimage of the full centralizer,
because the neutral component of the centralizer is normal in it. -/
theorem isNormalizedBy_centralizerPreimage :
    (SubgroupFunctor.range (descendantι hB s p)).IsNormalizedBy
      (centralizerPreimage hB s p) := by
  intro T g y hg hy
  rw [range_descendantι] at hy ⊢
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range] at hg hy ⊢
  obtain ⟨c, hc⟩ := hg
  obtain ⟨v, hv⟩ := hy
  rw [neutralι, Grp.comp_hom_hom, ← Category.assoc] at hv
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp
    (isNormal_range_identityComponentι (C).group T c _ (Subgroup.mem_top _)
      (SubgroupFunctor.mem_range.mpr ⟨v, rfl⟩))
  refine ⟨w, ?_⟩
  rw [neutralι, Grp.comp_hom_hom, ← Category.assoc, hw, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, hv, hc, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]

variable {hB s p k}

local notation "bL" => toAlgebraicClosure F

/-- Conjugation by a geometric point of the centralizer preimage maps the base
change of the descendant into itself. -/
theorem range_comp_innerIso_le
    (hk : (SubgroupFunctor.range (descendantι hB s p)).IsRepresentedBy k)
    (g : rationalPoints (overClosure A))
    (hg : g ∈ ((centralizerPreimage hB s p).baseChange bL).carrier (Over.mk (𝟙 _))) :
    SubgroupFunctor.range ((GroupScheme.baseChange bL).map k ≫
        ((overClosure A).innerIso g).hom) ≤
      (SubgroupFunctor.range (descendantι hB s p)).baseChange bL := by
  intro T y hy
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  refine (isNormalizedBy_centralizerPreimage hB s p).baseChange bL T _ _ ?_ ?_
  · exact SubgroupFunctor.comp_mem _ _ hg
  · rw [← (hk.baseChange bL).2]
    exact SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩

/-- The restriction to the descendant of conjugation by a geometric point of
the centralizer preimage, as an automorphism over the algebraic closure. -/
def conjIso (hk : (SubgroupFunctor.range (descendantι hB s p)).IsRepresentedBy k)
    (g : rationalPoints (overClosure A))
    (hg : g ∈ ((centralizerPreimage hB s p).baseChange bL).carrier (Over.mk (𝟙 _))) :
    overClosure D ≅ overClosure D where
  hom := SubgroupFunctor.IsRepresentedBy.factorHom (hk.baseChange bL) _
    (range_comp_innerIso_le hk g hg)
  inv := SubgroupFunctor.IsRepresentedBy.factorHom (hk.baseChange bL) _
    (range_comp_innerIso_le hk g⁻¹ (Subgroup.inv_mem _ hg))
  hom_inv_id := by
    apply (hk.baseChange bL).hom_ext
    rw [Category.assoc, SubgroupFunctor.IsRepresentedBy.factorHom_comp, ← Category.assoc,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp, Category.assoc, innerIso_inv_hom,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (hk.baseChange bL).hom_ext
    rw [Category.assoc, SubgroupFunctor.IsRepresentedBy.factorHom_comp, ← Category.assoc,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp, Category.assoc, innerIso_inv_hom,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

theorem conjIso_points (hk : (SubgroupFunctor.range (descendantι hB s p)).IsRepresentedBy k)
    (g : rationalPoints (overClosure A))
    (hg : g ∈ ((centralizerPreimage hB s p).baseChange bL).carrier (Over.mk (𝟙 _)))
    (y : rationalPoints (overClosure D)) :
    rationalPoints.map ((GroupScheme.baseChange bL).map k)
        (rationalPoints.mapEquiv (conjIso hk g hg) y) =
      g * rationalPoints.map ((GroupScheme.baseChange bL).map k) y * g⁻¹ := by
  change (y ≫ (conjIso hk g hg).hom.hom.hom) ≫ _ = _
  rw [Category.assoc, ← Grp.comp_hom_hom, conjIso,
    SubgroupFunctor.IsRepresentedBy.factorHom_comp, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self]
  rfl

/-- On geometric points, `conjIso` is conjugation by the image of `g`. -/
theorem conjIso_geom (hk : (SubgroupFunctor.range (descendantι hB s p)).IsRepresentedBy k)
    (g : rationalPoints (overClosure A))
    (hg : g ∈ ((centralizerPreimage hB s p).baseChange bL).carrier (Over.mk (𝟙 _)))
    (y : rationalPoints (overClosure D)) :
    geomMap k (geomEquiv D (rationalPoints.mapEquiv (conjIso hk g hg) y)) =
      geomEquiv A g * geomMap k (geomEquiv D y) * (geomEquiv A g)⁻¹ := by
  have hm (z : rationalPoints (overClosure D)) :
      geomEquiv A (rationalPoints.map ((GroupScheme.baseChange bL).map k) z) =
        geomMap k (geomEquiv D z) :=
    baseChangeCoeffEquiv_map F (AlgebraicClosure F) k z
  rw [← hm, ← hm, conjIso_points, map_mul, map_mul, map_inv]

omit [CharZero F] in
/-- A geometric point whose image lies in the full centralizer gives a point of
the base-changed centralizer preimage. -/
theorem mem_centralizerPreimage_baseChange (g : rationalPoints (overClosure A))
    (b₀ : Geom (C).group) (hb : geomMap (C).hom b₀ = geomMap p (geomEquiv A g)) :
    g ∈ ((centralizerPreimage hB s p).baseChange bL).carrier (Over.mk (𝟙 _)) := by
  let e : Over.mk bL ≅ (Over.map bL).obj (Over.mk (𝟙 _)) := Over.isoMk (Iso.refl _) (by simp)
  have h0 : e.inv ≫ geomEquiv A g ∈
      (centralizerPreimage hB s p).carrier ((Over.map bL).obj (Over.mk (𝟙 _))) :=
    (centralizerPreimage hB s p).comp_mem e.inv ⟨b₀, hb⟩
  have h1 : e.inv ≫ geomEquiv A g = baseChangePointsEquiv bL A (Over.mk (𝟙 _)) g := by
    change e.inv ≫ e.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
    rfl
  rw [SubgroupFunctor.mem_baseChange, ← h1]
  exact h0

/-- Geometric points of the descendant lift the trivial component. -/
theorem one_geomMap_mem (hk : (SubgroupFunctor.range (descendantι hB s p)).IsRepresentedBy k)
    (z : Geom D) : ((1 : StableComponents hB s), geomMap k z) ∈ stableLifts hB s p := by
  have hz : geomMap k z ∈ (SubgroupFunctor.range (descendantι hB s p)).carrier _ := by
    rw [← hk.2]
    exact ⟨z, rfl⟩
  rw [range_descendantι, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range] at hz
  obtain ⟨v, hv⟩ := hz
  refine ⟨geomMap (identityComponentι (C).group) v, ?_, ?_⟩
  · change (v ≫ _) ≫ _ = _
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact hv
  · rw [show geometricPoint (1 : StableComponents hB s) = 1 by simp [geometricPoint]]
    exact ((Components.model (C).group).geomMap_eq_one _).mpr ⟨v, rfl⟩

/-- The Galois conjugate of `conjIso` differs from it by the inner automorphism
measuring the failure of `g` to be rational. -/
theorem conjIso_conjugate (hk : (SubgroupFunctor.range (descendantι hB s p)).IsRepresentedBy k)
    (g : rationalPoints (overClosure A))
    (hg : g ∈ ((centralizerPreimage hB s p).baseChange bL).carrier (Over.mk (𝟙 _)))
    (σ : Gal F) (v : Geom D)
    (hv : geomMap k v = geomEquiv A g * (conjugate F (AlgebraicClosure F) A σ (geomEquiv A g))⁻¹)
    (y : rationalPoints (overClosure D)) :
    rationalConjugate F (AlgebraicClosure F) D σ (rationalPoints.mapEquiv (conjIso hk g hg) y) =
      (geomEquiv D).symm v⁻¹ *
        rationalPoints.mapEquiv (conjIso hk g hg) (rationalConjugate F (AlgebraicClosure F) D σ y) *
          ((geomEquiv D).symm v⁻¹)⁻¹ := by
  let := hk.1
  apply (geomEquiv D).injective
  apply (show Function.Injective (geomMap k) from fun Y Y' hY => (cancel_mono k.hom.hom).mp hY)
  have hc (y : rationalPoints (overClosure D)) :
      geomEquiv D (rationalConjugate F (AlgebraicClosure F) D σ y) =
        conjugate F (AlgebraicClosure F) D σ (geomEquiv D y) :=
    baseChangeCoeffEquiv_rationalConjugate F (AlgebraicClosure F) D σ y
  have hσ : conjugate F (AlgebraicClosure F) A σ (geomEquiv A g) =
      (geomMap k v)⁻¹ * geomEquiv A g := by
    rw [hv]
    group
  rw [hc, geomMap_conjugate, conjIso_geom, map_mul, map_mul, map_inv, hσ]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [conjIso_geom, hc, geomMap_conjugate]
  group

/-- Removing an inner factor from an automorphism with an inner Galois
discrepancy leaves an automorphism with an inner Galois discrepancy. -/
theorem twist_discrepancy {R : Type*} [Group R] (τ : R ≃* R) (φ θ : R → R) (r w : R)
    (hr : ∀ y, φ y = r * θ y * r⁻¹) (hw : ∀ y, τ (φ y) = w * φ (τ y) * w⁻¹) (y : R) :
    τ (θ y) = ((τ r)⁻¹ * w * r) * θ (τ y) * ((τ r)⁻¹ * w * r)⁻¹ := by
  rw [show θ y = r⁻¹ * φ y * r by rw [hr]; group, map_mul, map_mul, map_inv, hw, hr]
  group

end StableAutomorphismProof

open StableAutomorphismProof in
theorem stableAutomorphism : StableAutomorphismStatement.{u} := by
  intro K _ _ Z A B D j p h s k hk hD hqs c
  obtain ⟨a, rfl⟩ := stableLiftProjection_surjective h.target s p h c
  obtain ⟨b₀, hb₀, -⟩ := a.property
  let g := (geomEquiv A).symm a.val.2
  have hg := mem_centralizerPreimage_baseChange (hB := h.target) (s := s) g b₀
    (by rw [MulEquiv.apply_symm_apply]; exact hb₀)
  let f := conjIso hk g hg
  let := hD.isAffineHom
  obtain ⟨d⟩ := quasiSplitClosurePinning K (AlgebraicClosure K) D hqs
  obtain ⟨i, r, hr⟩ := TwistedElliptic.PinnedTwist.exists_pinned d.pinning f
  have hrp (y : rationalPoints (overClosure D)) :
      rationalPoints.mapEquiv f y = r * rationalPoints.mapEquiv i.groupIso y * r⁻¹ := by
    rw [hr]
    change y ≫ (i.groupIso.hom ≫ _).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    rfl
  have hd (σ : Gal K) : ∃ n, ∀ y, rationalConjugate K (AlgebraicClosure K) D σ
      (rationalPoints.mapEquiv i.groupIso y) =
        n * rationalPoints.mapEquiv i.groupIso (rationalConjugate K (AlgebraicClosure K) D σ y) *
          n⁻¹ := by
    have hdisc := stableLifts.discrepancy a σ
    change _ ∈ (SubgroupFunctor.range (descendantι h.target s p)).carrier _ at hdisc
    rw [← hk.2] at hdisc
    obtain ⟨v, hv⟩ := show _ ∈ (geomMap k).range from hdisc
    have hw := conjIso_conjugate hk g hg σ v (by rw [hv, MulEquiv.apply_symm_apply])
    exact ⟨_, twist_discrepancy (rationalConjugate K (AlgebraicClosure K) D σ)
      (rationalPoints.mapEquiv f) (rationalPoints.mapEquiv i.groupIso) r _ hrp hw⟩
  obtain ⟨ψ, hψ⟩ := TwistedElliptic.PinnedTwist.descends d i (fun σ =>
    ⟨(hd σ).choose, TwistedElliptic.PinnedTwist.inner_on_schemes d.pinning.isConnectedReductive σ
      i.groupIso _ (hd σ).choose_spec⟩)
  refine ⟨ψ, (geomMap k (geomEquiv D r))⁻¹ * a.val.2, ?_, fun Y => ?_⟩
  · have hmem := (stableLifts h.target s p).mul_mem
      (one_geomMap_mem hk ((geomEquiv D r)⁻¹)) a.property
    convert hmem using 1
    refine Prod.ext ?_ ?_
    · exact (one_mul _).symm
    · change _ = geomMap k (geomEquiv D r)⁻¹ * a.val.2
      rw [map_inv]
  · obtain ⟨y, rfl⟩ := (geomEquiv D).surjective Y
    have hψy : geomMap ψ.hom (geomEquiv D y) =
        geomEquiv D (rationalPoints.mapEquiv i.groupIso y) := by
      rw [hψ]
      exact (baseChangeCoeffEquiv_map K (AlgebraicClosure K) ψ.hom y).symm
    have hiy : rationalPoints.mapEquiv i.groupIso y = r⁻¹ * rationalPoints.mapEquiv f y * r := by
      rw [hrp]
      group
    rw [hψy, hiy]
    simp only [map_mul, map_inv]
    rw [conjIso_geom, show geomEquiv A g = a.val.2 from MulEquiv.apply_symm_apply _ _]
    group

end Langlands.Stabilization.Geometric.Descent
