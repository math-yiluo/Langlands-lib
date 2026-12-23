import Langlands.Endoscopy.Weighted.DiagramInnerLeviRoots
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Endoscopy.Weighted.DiagramMatchingGalois

/-! # Coroots and the split centralizer on the elliptic face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection LocalDuality
open LieTorusTwist GaloisPointComparison

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

section Full
variable {P G : BasedDatum.{0,0,0}} (e : P.Y →ₗ[ℤ] G.Y) (idx : P.I ↪ G.I)
  (cover : LinearMap.range e = corootLattice G)
  (root : ∀ k y, P.datum.root' k y = G.datum.root' (idx k) (e y))
  (surj : Function.Surjective idx)

include root surj in
private theorem maps_roots (i : P.I) (z : P.Y) (hz : e z = G.datum.coroot (idx i)) :
    Set.MapsTo (Module.preReflection (P.datum.root i) (P.datum.flip.toLinearMap z))
      (Set.range P.datum.root) (Set.range P.datum.root) := by
  rintro _ ⟨j, rfl⟩
  obtain ⟨k, hk⟩ := surj (G.datum.reflectionPerm (idx i) (idx j))
  refine ⟨k, ?_⟩
  apply P.datum.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change P.datum.root' k y = P.datum.toLinearMap
    (P.datum.root j - P.datum.root' j z • P.datum.root i) y
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  change P.datum.root' k y = P.datum.root' j y - P.datum.root' j z • P.datum.root' i y
  rw [root, root, root, root, hz, hk, RootPairing.root'_coroot_eq_pairing]
  change G.datum.toLinearMap (G.datum.root (G.datum.reflectionPerm _ _)) (e y) = _
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, map_sub,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply]

include cover root surj in
/-- A root correspondence onto the full ambient root set already determines
    the coroot comparison, provided the image is the coroot lattice. -/
theorem DiagramLeviRoots.coroot_of_surjective (i : P.I) :
    e (P.datum.coroot i) = G.datum.coroot (idx i) := by
  have hm : G.datum.coroot (idx i) ∈ LinearMap.range e := by
    rw [cover]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hm
  have ht : P.datum.flip.toLinearMap z (P.datum.root i) = 2 := by
    change P.datum.root' i z = 2
    rw [root, hz]
    exact G.datum.root_coroot_two _
  have he := Module.Dual.eq_of_preReflection_mapsTo' (Set.finite_range P.datum.root)
    (Submodule.subset_span (Set.mem_range_self (f := P.datum.root) i) :
      P.datum.root i ∈ P.datum.rootSpan ℤ)
    (P.datum.coroot_root_two i) (P.datum.mapsTo_reflection_root i)
    ht (maps_roots e idx root surj i z hz)
  have h (j : G.I) : G.datum.root' j (e (P.datum.coroot i) - G.datum.coroot (idx i)) = 0 := by
    obtain ⟨k, rfl⟩ := surj j
    rw [← hz, map_sub, ← root, ← root, sub_eq_zero]
    exact DFunLike.congr_fun he ⟨P.datum.root k, Submodule.subset_span ⟨k, rfl⟩⟩
  let := Fintype.ofFinite G.I
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp G.datum.flip.disjoint_rootSpan_ker_rootForm
  · change _ ∈ corootLattice G
    rw [← cover, ← hz, ← map_sub]
    exact LinearMap.mem_range_self e _
  · rw [LinearMap.mem_ker]
    ext y
    have h' : ∀ j, G.datum.flip.coroot' j (e (P.datum.coroot i) - G.datum.coroot (idx i)) = 0 := h
    simp only [G.datum.flip.rootForm_apply_apply, h', zero_mul, Finset.sum_const_zero,
      LinearMap.zero_apply]

end Full

variable {F L K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p r : DiagramPinned F K} {X : DiagramLieData m a h b g}
  {I : DiagramInnerData X p} (E : DiagramForwardEllipticFace I r)

namespace DiagramForwardEllipticFace

/-- In the torus of the covering Levi the ambient map is the old one
    composed with inclusion and the inverse Weyl change of coordinates. -/
theorem small_map (z : r.datum.Y) : E.small.lattice.e z =
    I.lattice.e (E.w.val.coweightEquiv (E.face.push z)) := by
  obtain ⟨x, rfl⟩ := E.small.inner.surjective z
  rw [E.inner, LinearEquiv.apply_symm_apply]
  change X.C.e (E.small.inner.symm (E.small.inner x)) = X.C.e (I.inner.symm (I.inner x))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable (full : Function.Surjective I.ambient)

private theorem full_root (i : p.datum.I) (y : p.datum.Y) : p.datum.datum.root' i y =
    g.datum.datum.root' (I.ambient i) (I.lattice.e y) := by
  have hr := I.ambientRoot i (I.inner.symm y)
  rw [LinearEquiv.apply_symm_apply] at hr
  exact hr

include full in
/-- Restrict the coroot comparison to the roots of the elliptic face. -/
theorem small_coroot (k : r.datum.I) : E.small.lattice.e (r.datum.datum.coroot k) =
    g.datum.datum.coroot (E.small.ambient k) := by
  rw [E.small_map, E.face.coroots, E.ambient]
  have hw := DiagramForwardEllipticLeviProof.coweight_symm_coroot (P := p.datum) E.w.val
    (E.w.val.indexEquiv.symm (E.face.index k))
  rw [Equiv.apply_symm_apply, LinearEquiv.symm_apply_eq] at hw
  rw [← hw]
  exact DiagramLeviRoots.coroot_of_surjective I.lattice.e I.ambient I.lattice.cover
    (full_root (I := I)) full _

/-- The defining cocharacter, in the lattice of the Levi. -/
def axis : r.datum.Y := E.face.push.symm E.ν

theorem push_axis : E.face.push E.axis = E.ν := E.face.push.apply_symm_apply _

theorem axis_central : E.axis ∈ centralLattice r.datum := by
  apply DiagramCentersProof.mem_centralLattice.mpr
  intro i
  rw [DiagramForwardShiftRestrictionProof.face_root E.face, E.push_axis]
  have hi : E.face.index i ∈ Set.range E.face.index := ⟨i, rfl⟩
  rw [E.face.image] at hi
  exact hi

theorem axis_star (τ : K ≃ₐ[F] K) : (pinningStar r.pin τ).val.coweightEquiv E.axis = E.axis := by
  symm
  rw [← LinearEquiv.symm_apply_eq]
  apply E.face.push.injective
  rw [DiagramForwardShiftRestrictionProof.face_star, E.push_axis, LinearEquiv.symm_apply_eq,
    E.fixed]

variable [NormedField L] [Algebra F L] [IsGalois F L] [Algebra L K] [IsScalarTower F L K]
  [IsGalois F K] {U : LieTorusTwist r.datum (L ≃ₐ[F] L)}
  (hp : ∀ τ, U.pin (galoisMap F L K τ) = (pinningStar r.pin τ).val)
  {S T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : DiagramRootChart E.small.lattice L S} {Z : U.Coordinates T₀}
  (B : DiagramMatchingTori R Z)

include hp in
theorem axis_fixed (σ : L ≃ₐ[F] L) : U.original σ E.axis = E.axis := by
  obtain ⟨w, hw⟩ := U.weyl σ⁻¹
  obtain ⟨τ, hτ⟩ := DiagramPinned.restriction_surjective F L K σ⁻¹
  have hc := DiagramActionsProof.weyl_central (Q := r.datum) w.property E.axis_central
  rw [LinearEquiv.symm_apply_eq] at hc
  change (U.torus σ⁻¹).coweightMap E.axis = _
  rw [hw, ← hτ, hp]
  change (pinningStar r.pin τ).val.coweightEquiv (w.val.coweightEquiv E.axis) = _
  rw [← hc, E.axis_star]

include full hp B in
/-- The split part of the matching torus cuts out a centralizer contained
    in the Levi. It suffices to test the single defining cocharacter. -/
theorem small_centralizer (j : g.datum.I)
    (hj : ∀ y, (∀ σ, R.act σ y = y) → g.datum.datum.root' j y = 0) :
    j ∈ Set.range E.small.ambient := by
  obtain ⟨i, rfl⟩ := full j
  have hv := hj (E.small.lattice.e E.axis) (fun σ => by
    rw [← B.cover, E.axis_fixed hp])
  rw [E.small_map, E.push_axis, ← full_root] at hv
  change p.datum.datum.toLinearMap (p.datum.datum.root i) (E.w.val.coweightEquiv E.ν) = 0 at hv
  rw [← RootPairing.Equiv.toLinearMap_weightEquiv, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply] at hv
  have hi : E.w.val.indexEquiv i ∈ Set.range E.face.index := by
    rw [E.face.image]
    exact hv
  obtain ⟨k, hk⟩ := hi
  exact ⟨k, by rw [E.ambient, hk, Equiv.symm_apply_apply]⟩

/-- The full comparison on the elliptic face requires no additional
    coroot or symmetric support hypotheses. -/
def leviRoots (full : Function.Surjective I.ambient)
    (hp : ∀ τ, U.pin (galoisMap F L K τ) = (pinningStar r.pin τ).val)
    (B : DiagramMatchingTori R Z) : DiagramLeviRoots R :=
  E.small.leviRoots R (E.small_coroot full) (E.small_centralizer full hp B)

end DiagramForwardEllipticFace
end Langlands.Endoscopy.Weighted
