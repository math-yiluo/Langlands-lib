import Langlands.Endoscopy.Weighted.DiagramRestrictedTransport
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.Torus.SplitCocharacterGeneration
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Restricting a torus comparison after the Weyl change -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

namespace DiagramRestrictedTransportProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The normalizer action on cocharacters is the inverse of the transpose
of the action on characters. -/
private theorem representative_symm (n : DiagramPinned F K) (w : n.datum.datum.weylGroup) :
    ∃ (z : rationalPoints (baseChanged F K n.group))
      (σ : n.pin.toSplitPinning.torus ≅ n.pin.toSplitPinning.torus),
      IsNormalizingPoint n.pin.toSplitPinning.inclusion z σ ∧
      ∀ l : n.datum.Y, l ≫ σ.hom = w.val.coweightEquiv.symm l := by
  let p := n.pin.toSplitPinning
  let := p.isConnectedReductive.isAffineHom
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have hw : RootPairing.Equiv.weightHom p.rootDatum w.val ∈ weylImage p.inclusion := by
    rw [(Langlands.GroupScheme.weylGroup K _ p.isConnectedReductive p.torus p.isSplitTorus
      p.inclusion p.isMaximalTorus _ p.rootDatum p.isRootDatum).1]
    exact ⟨w.val, w.property, rfl⟩
  obtain ⟨z, hz⟩ := hw
  let σ := normalizingAut p.inclusion z
  refine ⟨z, σ, isNormalizingPoint_normalizingAut p.inclusion z, fun l => ?_⟩
  apply w.val.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  apply p.rootDatum.flip.toPerfPair.injective
  ext χ
  change p.rootDatum.toLinearMap χ (w.val.coweightEquiv (l ≫ σ.hom)) =
    p.rootDatum.toLinearMap χ l
  refine (RootPairing.Equiv.toLinearMap_weightEquiv w.val χ (l ≫ σ.hom)).symm.trans ?_
  have hχ : w.val.weightEquiv χ = characterLattice.congr σ χ :=
    DFunLike.congr_fun hz.symm χ
  erw [hχ, p.isRootDatum.1]
  exact latticePairing_congr σ χ l

/-- Applied to `w⁻¹`, the previous lemma gives a normalizer point acting
on cocharacters by the coweight map of `w` itself. -/
private theorem representative (n : DiagramPinned F K) (w : n.datum.datum.weylGroup) :
    ∃ (z : rationalPoints (baseChanged F K n.group))
      (σ : n.pin.toSplitPinning.torus ≅ n.pin.toSplitPinning.torus),
      IsNormalizingPoint n.pin.toSplitPinning.inclusion z σ ∧
      ∀ l : n.datum.Y, l ≫ σ.hom = w.val.coweightEquiv l := by
  obtain ⟨z, σ, hz, hσ⟩ := representative_symm n w⁻¹
  refine ⟨z, σ, hz, fun l => ?_⟩
  rw [hσ l, Subgroup.coe_inv, RootPairing.Equiv.coweightEquiv_inv]
  rfl

/-- Realize a lattice isomorphism by a chart of split tori. -/
private theorem chart (g s : DiagramPinned F K) (e : g.datum.Y ≃ₗ[ℤ] s.datum.Y) :
    ∃ d : g.pin.toSplitPinning.torus ≅ s.pin.toSplitPinning.torus,
      ∀ l : g.datum.Y, l ≫ d.hom = e l := by
  obtain ⟨f, hf⟩ := IsSplitTorus.exists_hom_of_cocharacterMap
    (A := g.pin.toSplitPinning.torus) (C := s.pin.toSplitPinning.torus)
    g.pin.isSplitTorus e.toLinearMap
  obtain ⟨j, hj⟩ := IsSplitTorus.exists_hom_of_cocharacterMap
    (A := s.pin.toSplitPinning.torus) (C := g.pin.toSplitPinning.torus)
    s.pin.isSplitTorus e.symm.toLinearMap
  refine ⟨⟨f, j, ?_, ?_⟩, hf⟩
  · apply IsSplitTorus.hom_ext_of_cocharacters_over_field
      (A := g.pin.toSplitPinning.torus) g.pin.isSplitTorus
    intro l
    rw [← Category.assoc, hf, hj, Category.comp_id]
    exact e.symm_apply_apply l
  · apply IsSplitTorus.hom_ext_of_cocharacters_over_field
      (A := s.pin.toSplitPinning.torus) s.pin.isSplitTorus
    intro l
    rw [← Category.assoc, hj, hf, Category.comp_id]
    exact e.apply_symm_apply l

/-- The target of the comparison can be noncommutative. The equalizer
on points is a submonoid containing all cocharacter values. -/
private theorem detect [Infinite K] {T : CommGroupScheme (Spec (CommRingCat.of K))}
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hT : IsSplitTorus T.toGrp) {f g : T.toGrp ⟶ G}
    (h : ∀ l : cocharacterLattice T,
      CommGroupScheme.groupHom l ≫ f = CommGroupScheme.groupHom l ≫ g) : f = g := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine Grp.hom_ext _ _ (hT.hom_ext_kpoints ?_)
  intro t
  change t ∈ MonoidHom.eqLocus (rationalPoints.map f) (rationalPoints.map g)
  obtain ⟨J, _, ν, hν⟩ := hT.exists_cocharacterPoints_prod
  obtain ⟨x, hx⟩ := hν t
  rw [hx]
  apply Submonoid.prod_mem
  intro j _
  let b := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm (x j)
  change (b ≫ (CommGroupScheme.groupHom (ν j)).hom.hom) ≫ f.hom.hom =
    (b ≫ (CommGroupScheme.groupHom (ν j)).hom.hom) ≫ g.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

end DiagramRestrictedTransportProof

open DiagramRestrictedTransportProof in
/-- A normalizer representative corrects the torus map in the larger group.
Its image changes only the auxiliary factor in `N`. -/
theorem diagramRestrictedTransport : DiagramRestrictedTransportStatement := by
  intro F K _ _ _ _ _ M _ m a h b g p n r s L I D E T i f N y hy hu
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsAffineHom (baseChanged F K n.group).X.hom :=
    n.pin.toSplitPinning.isConnectedReductive.isAffineHom
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  obtain ⟨d, hd, u, hu, he⟩ := hu
  obtain ⟨z, σ, hz, hσ⟩ := representative n T.w
  obtain ⟨c, hc⟩ := chart g s T.small.inner
  have hs : CommGroupScheme.groupHom c.hom ≫ s.pin.toSplitPinning.inclusion ≫
      B.map T.face.incl = CommGroupScheme.groupHom d.hom ≫ n.pin.toSplitPinning.inclusion ≫
        ((baseChanged F K n.group).innerIso z).hom := by
    unfold IsNormalizingPoint at hz
    rw [hz]
    apply detect (T := g.pin.toSplitPinning.torus) g.pin.isSplitTorus
    intro l
    rw [← Category.assoc, ← Category.assoc (CommGroupScheme.groupHom l)
      (CommGroupScheme.groupHom d.hom), ← Category.assoc _ (CommGroupScheme.groupHom σ.hom)]
    change CommGroupScheme.groupHom (l ≫ c.hom) ≫ s.pin.toSplitPinning.inclusion ≫
      B.map T.face.incl = CommGroupScheme.groupHom ((l ≫ d.hom) ≫ σ.hom) ≫
        n.pin.toSplitPinning.inclusion
    erw [hc l, hd l, hσ (D.inner l), ← T.inner l]
    exact T.face.torus _
  have hm : baseChangeCoeffEquiv F K M (z ≫ (B.map f).hom.hom) ∈
      N.map (MulAut.conj y).toMonoidHom := by
    rw [← hy]
    exact ⟨baseChangeCoeffEquiv F K n.group z, (baseChangeCoeffEquiv_map F K f z).symm⟩
  obtain ⟨v, hv, hv'⟩ := hm
  refine ⟨c, hc, v * u, N.mul_mem hv hu, ?_⟩
  have hm : (z ≫ (B.map f).hom.hom) * (baseChangeCoeffEquiv F K M).symm (y * u) =
      (baseChangeCoeffEquiv F K M).symm (y * (v * u)) := by
    change y * v * y⁻¹ = baseChangeCoeffEquiv F K M (z ≫ (B.map f).hom.hom) at hv'
    apply (baseChangeCoeffEquiv F K M).injective
    simp only [map_mul, MulEquiv.apply_symm_apply, ← hv', mul_assoc, inv_mul_cancel_left]
  rw [B.map_comp, ← Category.assoc _ (B.map T.face.incl), ← Category.assoc, hs,
    Category.assoc, Category.assoc, innerIso_hom_comp, ← Category.assoc _ (B.map f),
    ← Category.assoc, he, Category.assoc, ← innerIso_mul_hom, hm]

end Langlands.Endoscopy.Weighted
