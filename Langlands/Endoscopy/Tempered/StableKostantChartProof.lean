import Langlands.Endoscopy.Tempered.StableKostantChartStatement
import Langlands.Endoscopy.Weighted.SeparableKostantProof
import Langlands.Ngo.ChevalleyRestrictionProof

/-! # Descent of the slice representative using Galois stability of the orbit -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted
open scoped _root_.CategoryTheory.MonObj GeometricLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

section Split

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} (z : RegularCartan p)

private theorem discriminant_unit : IsUnit (z.x (rootDiscriminant k p.rootDatum).val) := by
  let := Fintype.ofFinite p.rootIndex
  change IsUnit (z.x (∏ i, toralLinear k (p.rootDatum.root i)))
  rw [map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ => z.regular i

private theorem cartan_of_conjugate {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    (hχ : IsCharacteristicMap p χ) (ξ : lieKernel p.torus.toGrp k)
    (g : Lie.AffinePoints G k) (hg : adjoint G k g z.vector = toralVector p ξ) :
    ∃ z' : RegularCartan p, toralVector p ξ = z'.vector ∧
      z'.x.comp (toralInvariants k p.rootDatum).val = z.x.comp (toralInvariants k p.rootDatum).val := by
  obtain ⟨e, he, -⟩ := toralTangent k p.torus p.isSplitTorus
  have h := hχ.adjoint_eq g z.vector
  rw [hg] at h
  unfold RegularCartan.vector toralVector at h
  rw [hχ.toral_eq (he k ξ), hχ.toral_eq z.tangent, toralCover, ← Functor.map_comp,
    ← Functor.map_comp] at h
  have hcomp : (e k ξ).comp (toralInvariants k p.rootDatum).val =
      z.x.comp (toralInvariants k p.rootDatum).val := by
    have heq := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h
    have heq' := congrArg Quiver.Hom.unop heq
    exact congrArg CommAlgCat.Hom.hom heq'
  refine ⟨⟨ξ, e k ξ, he k ξ, ?_⟩, rfl, hcomp⟩
  have hu : IsUnit (e k ξ (rootDiscriminant k p.rootDatum).val) := by
    change IsUnit (((e k ξ).comp (toralInvariants k p.rootDatum).val) (rootDiscriminant k p.rootDatum))
    rw [hcomp]
    exact discriminant_unit z
  let := Fintype.ofFinite p.rootIndex
  change IsUnit (e k ξ (∏ i, toralLinear k (p.rootDatum.root i))) at hu
  rw [map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hu
  exact fun i => hu i (Finset.mem_univ i)

private theorem unique_slice_orbit [IsSepClosed k] (hc : GoodCharacteristic k p.base)
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum} (hχ : IsCharacteristicMap p χ) :
    ∃! Y, InKostantSlice p Y ∧ ∃ g : Lie.AffinePoints G k, adjoint G k g z.vector = Y := by
  obtain ⟨Y, ⟨hY, hχY, g, hg⟩, hu⟩ :=
    separableKostant k G p hc z.ξ z.x z.tangent (discriminant_unit z) χ hχ
  refine ⟨Y, ⟨hY, g, hg⟩, ?_⟩
  rintro Z ⟨hZ, a, rfl⟩
  exact hu _ ⟨hZ, (hχ.adjoint_eq a z.vector).symm, a, rfl⟩

end Split

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

theorem stableKostantChart : StableKostantChartStatement.{u} := by
  intro F K _ _ _ _ _ M _ _ P _ hp hc p e z hstable
  let MK := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
  let d := Lie.affineBaseChangeEquiv F K M K
  obtain ⟨r, hr, -⟩ := chevalleyRestriction K MK p hc
  let χ := characteristicMapOf p r
  have hχ : IsCharacteristicMap p χ := ⟨r, hr, rfl⟩
  have act (g : GeometricLie.Points K M) (x : Additive (lieKernel M K)) :
      e.symm (g • x) = adjoint MK K (d.symm g) (e.symm x) := by
    apply e.symm_apply_eq.mpr
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  have trans (σ : K ≃ₐ[F] K) : ∃ g : Lie.AffinePoints MK K,
      adjoint MK K g z.vector = Lie.baseChangeGaloisEquiv F K M σ z.vector := by
    obtain ⟨g, hg⟩ := hstable σ
    refine ⟨d.symm g, ?_⟩
    have h := act g (e z.vector)
    rw [hg, LinearEquiv.symm_apply_apply] at h
    exact h.symm
  refine ⟨⟨d.symm, e.symm.toEquiv, act, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro σ g hg
    have he := KostantGalois.point_mem σ (M := M) (U := Dynamic.unipotent p.positiveGm)
      (g := d.symm g) hg
    rw [KostantGalois.positive σ P (hp σ), KostantGalois.point, MulEquiv.apply_symm_apply] at he
    exact he
  · intro σ g hg
    have he := KostantGalois.point_mem σ (M := M)
      (U := Dynamic.unipotent (Dynamic.oppositeCocharacter p.positiveGm)) (g := d.symm g) hg
    rw [KostantGalois.negative σ P (hp σ), KostantGalois.point, MulEquiv.apply_symm_apply] at he
    exact he
  · intro σ
    obtain ⟨g, hg⟩ := trans σ
    have ht : Lie.baseChangeGaloisEquiv F K M σ z.vector =
        toralVector p (KostantGalois.tangent σ P.torus z.ξ) :=
      KostantGalois.toralVector_tangent σ P z.ξ
    obtain ⟨z', hz', hi⟩ := cartan_of_conjugate z hχ _ g (hg.trans ht)
    exact ⟨z', ht.trans hz', hi⟩
  obtain ⟨Y, ⟨hY, g, hg⟩, hu⟩ := unique_slice_orbit z hc hχ
  have hf : e Y ∈ GeometricLie.Fixed K M := by
    intro σ
    apply e.symm_apply_eq.mp
    apply hu
    refine ⟨KostantGalois.slice σ P (hp σ) hc hY, ?_⟩
    obtain ⟨a, ha⟩ := trans σ
    refine ⟨KostantGalois.point σ g * a, ?_⟩
    change adjoint MK K _ z.vector = Lie.baseChangeGaloisEquiv F K M σ Y
    rw [map_mul, Module.End.mul_apply, ha, ← KostantGalois.adjoint_point, hg]
  obtain ⟨y, hy⟩ := (GeometricLie.fixedEquiv K M).surjective ⟨_, hf⟩
  have he : e.symm (GeometricLie.extend K M y).val = Y :=
    e.symm_apply_eq.mpr (congrArg Subtype.val hy)
  refine ⟨y, ⟨⟨?_, χ, hχ, ?_⟩, ?_⟩, ?_⟩
  · exact he.symm ▸ hY
  · change _ = Lie.vectorPoints MK K (e.symm (GeometricLie.extend K M y).val) ≫ χ
    rw [he, ← hg, hχ.adjoint_eq]
  · refine ⟨(d g)⁻¹, ?_⟩
    rw [inv_smul_eq_iff]
    apply e.symm.injective
    rw [he, act, LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hg]
  · rintro y' ⟨hY', g', hg'⟩
    apply (GeometricLie.fixedEquiv K M).injective
    apply Subtype.ext
    apply e.symm.injective
    refine Eq.trans (hu _ ⟨hY'.1, d.symm g'⁻¹, ?_⟩) he.symm
    have h := act g'⁻¹ (e z.vector)
    rw [LinearEquiv.symm_apply_apply, ← hg', inv_smul_smul] at h
    exact h.symm

end Langlands.Endoscopy.Tempered
