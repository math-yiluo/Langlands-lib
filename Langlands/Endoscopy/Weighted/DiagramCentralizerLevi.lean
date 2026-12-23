import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestriction
import Langlands.Endoscopy.Weighted.LeviCoverRestrictionProof

/-! # Levi subgroups of the barred centralizer and its ambient cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.RepresentedParabolicLeviIntersection
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g v p n : DiagramPinned F K} {L : DiagramLieData m a h b g}

/-- Pullback of characters along the identification of the barred
endoscopic torus with the torus of the full simply connected cover. -/
def diagramAmbientPull (L : DiagramLieData m a h b g) (v : DiagramPinned F K)
    (e : L.E.Y ≃ₗ[ℤ] v.datum.Y) : v.datum.X ≃ₗ[ℤ] h.datum.X :=
  v.datum.datum.toPerfPair.trans
    ((L.C.h.trans e).dualMap.trans h.datum.datum.toPerfPair.symm)

theorem diagramAmbientPull_pair (e : L.E.Y ≃ₗ[ℤ] v.datum.Y) (χ : v.datum.X) (y : h.datum.Y) :
    h.datum.datum.toLinearMap (diagramAmbientPull L v e χ) y =
      v.datum.datum.toLinearMap χ (e (L.C.h y)) := by
  have he : h.datum.datum.toPerfPair (diagramAmbientPull L v e χ) =
      (L.C.h.trans e).dualMap (v.datum.datum.toPerfPair χ) :=
    LinearEquiv.apply_symm_apply _ _
  exact LinearMap.congr_fun he y

/-- The ambient pinned cover, the direction of the original parabolic,
and placement of the barred endoscopic roots and Galois corrections
in its zero face. -/
structure DiagramLeviPosition (L : DiagramLieData m a h b g) (v : DiagramPinned F K) where
  π : v.group ⟶ g.group
  e : L.E.Y ≃ₗ[ℤ] v.datum.Y
  index : v.datum.I ≃ g.datum.I
  cover : IsDiagramLieCover v.pin g.pin π (L.C.e.comp e.symm.toLinearMap) index
  based : ∀ i, i ∈ v.datum.simple ↔ index i ∈ g.datum.simple
  ν : v.datum.Y
  dominant : ∀ i ∈ v.datum.simple, 0 ≤ v.datum.datum.root' i ν
  fixed : ∀ σ : K ≃ₐ[F] K, (pinningStar v.pin σ).val.coweightEquiv ν = ν
  face : ∀ i, g.datum.datum.root' (L.C.barredIndex i) (L.C.e (e.symm ν)) = 0
  coroot : ∀ i, L.C.e (L.C.h (h.datum.datum.coroot (L.C.secondIndex (L.P.matchRoot i)))) =
    g.datum.datum.coroot (L.C.barredIndex i)
  star : ∀ σ : K ≃ₐ[F] K, ∃ w ∈ leviWeyl v.datum {i | v.datum.datum.root' i ν = 0},
    ∀ χ, diagramAmbientPull L v e (w ((pinningStar v.pin σ).val.weightEquiv χ)) =
      (pinningStar h.pin σ).val.weightEquiv (diagramAmbientPull L v e χ)

namespace DiagramLeviPosition

variable (A : DiagramLeviPosition L v)

theorem root (i : a.datum.I) :
    diagramAmbientPull L v A.e
      (v.datum.datum.root (A.index.symm (L.C.barredIndex i))) =
        h.datum.datum.root (L.C.secondIndex (L.P.matchRoot i)) := by
  apply h.datum.datum.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change h.datum.datum.toLinearMap
    (diagramAmbientPull L v A.e (v.datum.datum.root (A.index.symm (L.C.barredIndex i)))) y =
      h.datum.datum.root' (L.C.secondIndex (L.P.matchRoot i)) y
  rw [diagramAmbientPull_pair, L.C.second]
  have he := A.cover.roots (A.index.symm (L.C.barredIndex i)) (A.e (L.C.h y))
  simp only [Equiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at he
  exact he.symm

/-- Restriction of the ambient simply connected cover to the two
cocharacter centralizers, with the full preimage on the covering side. -/
theorem restrict (P : DiagramStandardFace v p A.ν)
    (N : DiagramStandardFace g n (L.C.e (A.e.symm A.ν)))
    (he : (CommGroupScheme.groupHom P.cochar ≫ v.pin.inclusion) ≫ A.π =
      CommGroupScheme.groupHom N.cochar ≫ g.pin.inclusion) :
    SubgroupFunctor.range P.incl = (SubgroupFunctor.range N.incl).comap A.π ∧
    ∃! f : p.group ⟶ n.group,
      P.incl ≫ A.π = f ≫ N.incl ∧ IsAmbientLeviCover (p := p) (n := n) f := by
  obtain ⟨D, d, π, hcov, hπ⟩ := A.cover.cover
  have : Mono d.hom.hom := hcov.isDerivedSubgroup.isRepresentedBy.1
  have : IsAffine v.group.X.left := isAffine_of_isAffineHom v.group.X.hom
  let χ := CommGroupScheme.groupHom P.cochar ≫ v.pin.inclusion
  have hj : (Dynamic.centralizer (χ ≫ A.π)).IsRepresentedBy N.incl := by
    rw [show χ ≫ A.π = _ from he]
    exact N.centralizer
  have hrange : SubgroupFunctor.range P.incl = (SubgroupFunctor.range N.incl).comap A.π := by
    rw [P.centralizer.2, hj.2, hπ, ← torusCentralizer_gm_eq_dynamicCentralizer,
      ← torusCentralizer_gm_eq_dynamicCentralizer, ← Category.assoc, SubgroupFunctor.comap_comp,
      torusCentralizer_comp_comap_of_mono,
      hcov.isSimplyConnectedCover.isCentralIsogeny.torusCentralizer_comap isSplitTorus_gm.isTorus]
  have hf : SubgroupFunctor.range (P.incl ≫ A.π) ≤ Dynamic.centralizer (χ ≫ A.π) := by
    rw [range_comp_eq_map, SubgroupFunctor.map_le_iff_le_comap, ← hj.2, hrange]
  let f := hj.factorHom (P.incl ≫ A.π) hf
  have hsq : f ≫ N.incl = P.incl ≫ A.π := hj.factorHom_comp _ _
  obtain ⟨T, t, ht, hN⟩ := N.split
  have hi := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer χ P.centralizer
  refine ⟨hrange, f, ⟨hsq.symm, g.group, D, v.group, d, π, T, t, N.incl, P.incl,
    hcov, ht, hN, hi, ?_, ?_⟩, fun _ h => hj.factorHom_unique _ _ h.1.symm⟩
  · rw [← hπ, hsq]
  · rw [← hπ, hrange]

end DiagramLeviPosition

/-- Construct the rational standard Levi and its preimage, with the torus
coordinates and pinning of the shift induced by the ambient diagram. -/
def DiagramCentralizerLeviStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g v : DiagramPinned F K} {L : DiagramLieData m a h b g}
    (A : DiagramLeviPosition L v), v.RationalChamber → g.RationalChamber →
    ∃ p n : DiagramPinned F K, ∃ P : DiagramStandardFace v p A.ν,
    ∃ N : DiagramStandardFace g n (L.C.e (A.e.symm A.ν)),
    ∃ I : DiagramInnerData L p, ∃ S : DiagramShiftData I n,
      S.Based ∧ P.incl ≫ A.π = S.f ≫ N.incl ∧
      SubgroupFunctor.range P.incl = (SubgroupFunctor.range N.incl).comap A.π ∧
      (∀ y, P.push (I.inner y) = A.e y) ∧
      (∀ χ, I.pull (P.pull χ) = diagramAmbientPull L v A.e χ) ∧
      (∀ j, I.ambient j = A.index (P.index j)) ∧
      (∀ i, I.ambient (I.index (L.C.secondIndex (L.P.matchRoot i))) = L.C.barredIndex i) ∧
      (∀ y, N.push (S.inner y) = y) ∧ (∀ j, N.index (S.index j) = I.ambient j)


end Langlands.Endoscopy.Weighted
