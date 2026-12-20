import Langlands.Endoscopy.Weighted.WeylUnitCentralizer
import Langlands.Ngo.ToralStabilizerNormalizer
import Langlands.Ngo.ToralStabilizerWeyl
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Dynamic.AffineInclusionCriterion

/-! # Full toral centralizers when the Weyl order is a unit: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite Langlands.Ngo
open Langlands.Ngo.ToralStabilizer
open scoped CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

section Tests

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {A : Type u} [CommRing A] [Algebra k A]
    {ξ : lieKernel p.torus.toGrp A} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}

/-- If a base point of the torus normalizer fixes the toral vector after scalar
extension, the inverse of its conjugation on the torus fixes the dual-number point. -/
theorem normalizingAut_inv_fixes (n : normalizerPoints p.inclusion)
    (hg : adjoint G A (G.constantPoint n.val ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k A)))) (toralVector p ξ) = toralVector p ξ) :
    ξ.val ≫ (CommGroupScheme.groupHom (normalizingAut p.inclusion n).inv).hom.hom = ξ.val := by
  have h := congrArg (fun v : Additive (lieKernel G A) => v.toMul.val) (fixed_inv p hg)
  rw [adjoint_val, ← G.constantPoint_inv, Lie.constant, Lie.affineMap_apply,
    G.constantPoint_naturality] at h
  let : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  apply (cancel_mono p.inclusion.hom.hom).mp
  exact ((isNormalizingPoint_normalizingAut p.inclusion n).inv.conj_comp _ ξ.val).symm.trans h

/-- When the Weyl order is a unit in `k`, a base point of the torus normalizer
fixing a regular toral vector after scalar extension to a nonzero algebra
centralizes the torus. -/
theorem constant_centralizes_of_weylUnit [Nontrivial A]
    (hW : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) (n : normalizerPoints p.inclusion)
    (hg : adjoint G A (G.constantPoint n.val ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k A)))) (toralVector p ξ) = toralVector p ξ) :
    n.val ∈ centralizerPoints p.inclusion := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨himage, hker⟩ := weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hwmem, he⟩ := Subgroup.mem_map.mp hmem
  let v : p.rootDatum.weylGroup := ⟨w, hwmem⟩
  have hv : v = 1 := by
    apply weyl_eq_one_of_fixed p hW hu v
    apply toralAlgHom_ext
    intro χ
    have hχ : v • χ = (normalizingAut p.inclusion n).inv ≫ χ := DFunLike.congr_fun he χ
    rw [AlgHom.comp_apply, toralAction_linear, hχ, hx, hx, Lie.characterValue_comp,
      normalizingAut_inv_fixes p n hg]
  change n ∈ (centralizerPoints p.inclusion).subgroupOf (normalizerPoints p.inclusion)
  rw [← hker, MonoidHom.mem_ker, ← he]
  exact (congrArg (RootPairing.Equiv.weightHom p.rootDatum) (congrArg Subtype.val hv)).trans
    (map_one _)

/-- When the Weyl order is a unit in `k`, every point over a `k`-algebra fixing a
regular toral vector lies in the torus. -/
theorem mem_range_of_toralVector_fixed (hW : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    {g : Lie.AffinePoints G A} (hg : adjoint G A g (toralVector p ξ) = toralVector p ξ) :
    g ∈ (SubgroupFunctor.range p.inclusion).carrier
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) := by
  have hn := normalizes p hx hu hg
  have hz : g ∈ (torusCentralizer p.inclusion).carrier
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) := by
    apply centralizes_of_fields p hn
    intro K _ _ f
    have hx' := tangent_map p hx f
    have hg' := fixed_map p hg f
    exact centralizes_of_constant p (normalizes p hx' (hu.map f) hg') hg'
      (constant_centralizes_of_weylUnit p hW hx' (hu.map f))
  rwa [maximalTorusCentralizer k G p.isConnectedReductive _ _ p.isMaximalTorus] at hz

end Tests

/-- Over a field in which the split Weyl order is invertible, the pinned torus
inclusion represents the full centralizer of a regular toral Lie vector. -/
theorem weylUnitCentralizer {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (p : SplitPinning G) :
    WeylUnitCentralizerStatement G p := by
  intro hW ξ x hx hu
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hmono : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  refine ⟨hmono, le_antisymm (Lie.range_le_elementCentralizer_target p.inclusion ξ) ?_⟩
  obtain ⟨H, i, hi, hcl⟩ :=
    Lie.elementCentralizer_isClosedRepresentable G (toralVector p ξ).toMul
  apply SubgroupFunctor.le_of_closed_isRepresentedBy_of_affine_tests i hi hcl
  intro B f g hg
  let : Algebra k B := (Spec.preimage f).hom.toAlgebra
  let U := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B))
  have hU : U.hom = f := Spec.map_preimage f
  let e : U ≅ Over.mk f := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ f = U.hom
    simpa only [Category.id_comp] using hU.symm)
  let φ := Algebra.ofId k B
  have hc := (Lie.elementCentralizer G (toralVector p ξ).toMul).comp_mem e.hom hg
  rw [Lie.mem_elementCentralizer_adjoint_iff] at hc
  have hφ : lieKernelMapLinear G φ (toralVector p ξ) =
      toralVector p (lieKernelMap p.torus.toGrp φ ξ) :=
    congrArg Additive.ofMul (lieKernelMap_target p.inclusion φ ξ)
  change adjoint G B (e.hom ≫ g) (lieKernelMapLinear G φ (toralVector p ξ)) =
    lieKernelMapLinear G φ (toralVector p ξ) at hc
  rw [hφ] at hc
  have hm := mem_range_of_toralVector_fixed p hW (tangent_map p hx φ) (hu.map φ) hc
  simpa only [Iso.inv_hom_id_assoc] using (SubgroupFunctor.range p.inclusion).comp_mem e.inv hm

end Langlands.Endoscopy.Weighted.GeometricLie
