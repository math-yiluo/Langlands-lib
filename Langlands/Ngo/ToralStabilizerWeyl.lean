import Langlands.Ngo.ToralStabilizerConjugation
import Langlands.Ngo.ToralWeylFree
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # Constant normalizer representatives fixing a regular toral vector -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.ToralStabilizer

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {A : Type u} [CommRing A] [Algebra k A]
    {ξ : lieKernel p.torus.toGrp A} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}

/-- Inverse conjugation on the torus fixes the actual dual-number point. -/
private theorem inv_fixes (n : normalizerPoints p.inclusion)
    (hg : adjoint G A (G.constantPoint n.val ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k A)))) (toralVector p ξ) = toralVector p ξ) :
    ξ.val ≫ (CommGroupScheme.groupHom (normalizingAut p.inclusion n).inv).hom.hom = ξ.val := by
  have h := congrArg (fun v : Additive (lieKernel G A) => v.toMul.val) (fixed_inv p hg)
  rw [adjoint_val, ← G.constantPoint_inv, Lie.constant, Lie.affineMap_apply,
    G.constantPoint_naturality] at h
  let : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  apply (cancel_mono p.inclusion.hom.hom).mp
  exact ((isNormalizingPoint_normalizingAut p.inclusion n).inv.conj_comp _ ξ.val).symm.trans h

/-- The fixed scheme of a nonidentity Weyl element cannot meet the regular locus
on a nonzero test ring. -/
private theorem weyl_eq_one [Nontrivial A] (hw : ToralWeylFreeStatement.{u,u,u,u})
    (hc : GoodCharacteristic k p.base) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (w : p.rootDatum.weylGroup) (h : x.comp (toralAction k p.rootDatum w) = x) : w = 1 := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := p.isSplitTorus
  let eT : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eX : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eT).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let eY : cocharacterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr eT).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice p.torus) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv eX.symm
  let : Module.Free ℤ (cocharacterLattice p.torus) := Module.Free.of_equiv eY.symm
  let : Module.Finite ℤ (cocharacterLattice p.torus) := Module.Finite.equiv eY.symm
  let : p.rootDatum.IsReduced := p.isReduced
  by_contra hn
  obtain ⟨i, hi⟩ := hw k p.rootIndex _ _ p.rootDatum p.base hc w hn
  have hle : Ideal.span (Set.range fun a => toralAction k p.rootDatum w a - a) ≤
      RingHom.ker x := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change x (toralAction k p.rootDatum w a - a) = 0
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h a
  have hz := RingHom.mem_ker.mp (hle hi)
  exact (root_unit p hu i).ne_zero hz

/-- A base point of the normalizer fixing the given regular vector after scalar
extension to a nonzero algebra centralizes the whole torus. -/
theorem constant_centralizes [Nontrivial A] (hw : ToralWeylFreeStatement.{u,u,u,u})
    (hc : GoodCharacteristic k p.base) (hx : IsToralTangent ξ x)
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
    apply weyl_eq_one p hw hc hu v
    apply toralAlgHom_ext
    intro χ
    have hχ : v • χ = (normalizingAut p.inclusion n).inv ≫ χ := DFunLike.congr_fun he χ
    rw [AlgHom.comp_apply, toralAction_linear, hχ, hx, hx, Lie.characterValue_comp,
      inv_fixes p n hg]
  change n ∈ (centralizerPoints p.inclusion).subgroupOf (normalizerPoints p.inclusion)
  rw [← hker, MonoidHom.mem_ker, ← he]
  exact (congrArg (RootPairing.Equiv.weightHom p.rootDatum) (congrArg Subtype.val hv)).trans
    (map_one _)

end Langlands.Ngo.ToralStabilizer
