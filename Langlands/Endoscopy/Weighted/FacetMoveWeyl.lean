import Langlands.Endoscopy.Weighted.FacetChartHeightProof
import Langlands.Endoscopy.Weighted.FacetVertex
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Rational.DynamicCentralizerCocenterComparison
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.Torus.SplitDescent

/-! # Central extension of tame character heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginMove

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {L : Type u} [Field L] {G : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)

omit [LocallyOfFiniteType G.X.hom] in
theorem torus_injective : Function.Injective (torusCharacterRestrict p.inclusion) := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨A, a, ha⟩ := (splitComponentStatement L G p.isConnectedReductive).1
  obtain ⟨j, hj⟩ := ha.1.2.exists_factor_of_isMaximalTorus ha.1.1.1.isTorus p.isMaximalTorus
  intro χ ψ he
  have h : characterRestrict p.inclusion χ = characterRestrict p.inclusion ψ :=
    (rationalCharacters.equivCharacterLattice _).injective he
  apply (characterRestriction L G p.isConnectedReductive A a ha).1
  rw [← hj, characterRestrict_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h]

/-- Apply the cocenter comparison to the zero cocharacter. All roots belong
 to its centralizer, so annihilating the coroots suffices. -/
private theorem extend_weight (χ : characterLattice p.torus)
    (hχ : ∀ j, p.rootDatum.toLinearMap χ (p.rootDatum.coroot j) = 0) :
    ∃ ψ : rationalCharacters G, torusCharacterRestrict p.inclusion ψ = χ := by
  obtain ⟨H, d, -, -, hd⟩ := derivedSubgroupRepresentability L G
  obtain ⟨Q, q, -, hq, -, hs⟩ := cocenterQuotientExistence L G H d p.isConnectedReductive hd
  have hQ : IsSplitTorus Q.toGrp := by
    have : IsIso (algebraBaseMap L L) :=
      isIso_SpecMap_iff.mpr (Function.bijective_id (α := L))
    apply IsSplitTorus.of_baseChange_of_isIso (algebraBaseMap L L)
    exact (hs p.torus p.inclusion p.isMaximalTorus L
      (p.isSplitTorus.baseChange (algebraBaseMap L L))).1
  have h := characterLattice.cocenter_coweight_comparison_of_structuralInputs
    rootDatumExistence derivedSubgroupSemisimple derivedMaximalTorusProductSurjectivity
    derivedMaximalTorusIntersection p.isRootDatum p.isRootDatum (𝟙 G) (Category.comp_id _)
    p.isConnectedReductive d hd p.isMaximalTorus p.isMaximalTorus.2.1 q hq p.isSplitTorus hQ
    0 (by ext α; simp)
  obtain ⟨ψ, hψ⟩ := (h.2 χ).mpr (fun j _ => hχ j)
  refine ⟨Additive.ofMul (q ≫ CommGroupScheme.groupHom ψ), ?_⟩
  change (Additive.ofMul (p.inclusion ≫ q ≫ CommGroupScheme.groupHom ψ) :
    characterLattice p.torus) = χ
  rw [← Category.assoc]
  exact hψ

omit [LocallyOfFiniteType G.X.hom] in
private theorem weyl_fixed (ψ : rationalCharacters G) (w : p.rootDatum.weylGroup) :
    w • torusCharacterRestrict p.inclusion ψ = torusCharacterRestrict p.inclusion ψ := by
  obtain ⟨g, hg⟩ := w
  change g • torusCharacterRestrict p.inclusion ψ = _
  induction hg using RootPairing.weylGroup.induction with
  | one => rw [one_smul]
  | mul g h _ _ hg hh => rw [mul_smul, hh, hg]
  | mem j =>
    let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    obtain ⟨n, σ, hn, hσ⟩ := p.isRootDatum.2.2 j
    let n' : normalizerPoints p.inclusion := ⟨n, σ, hn⟩
    have e : normalizingAut p.inclusion n' = σ :=
      (isNormalizingPoint_normalizingAut p.inclusion n').unique p.inclusion hn
    change p.rootDatum.reflection j _ = _
    rw [← hσ, ← e]
    exact weylAction_torusCharacterRestrict _ _ _

/-- Extend an additive character height, with denominators prime to `l`, to
 the weight lattice so that it vanishes on every root. -/
theorem central_extension {l : ℕ} (hl : l.Prime) (hw : ¬ l ∣ Nat.card p.rootDatum.weylGroup)
    (f : rationalCharacters G →+ ℚ) (hf : ∀ ψ, ¬ l ∣ (f ψ).den) :
    ∃ u : characterLattice p.torus →ₗ[ℤ] ℚ, (∀ x, ¬ l ∣ (u x).den) ∧
      (∀ j, u (p.rootDatum.root j) = 0) ∧ ∀ ψ, u (torusCharacterRestrict p.inclusion ψ) = f ψ := by
  classical
  let := Ngo.finite_weylGroup p.rootDatum
  let := Fintype.ofFinite p.rootDatum.weylGroup
  rw [Nat.card_eq_fintype_card] at hw
  let m := Fintype.card p.rootDatum.weylGroup
  let s (x : characterLattice p.torus) := ∑ w : p.rootDatum.weylGroup, w • x
  have hs (x : characterLattice p.torus) (g : p.rootDatum.weylGroup) : g • s x = s x := by
    unfold s
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun w => (mul_smul g w x).symm)
  have ha (x : characterLattice p.torus) (j : p.rootIndex) :
      p.rootDatum.toLinearMap (s x) (p.rootDatum.coroot j) = 0 := by
    have h : p.rootDatum.reflection j (s x) = s x := hs x (RootPairing.weylGroup.ofIdx _ j)
    rw [RootPairing.reflection_apply, sub_eq_self] at h
    have he := congrArg (p.rootDatum.coroot' j) h
    rw [map_smul, map_zero, show p.rootDatum.coroot' j (p.rootDatum.root j) = 2 from
      p.rootDatum.coroot_root_two j, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  choose t ht using fun x => extend_weight p (s x) (ha x)
  let T : characterLattice p.torus →+ rationalCharacters G := AddMonoidHom.mk' t (by
    intro x y
    apply torus_injective p
    rw [map_add, ht, ht, ht]
    simp only [s, smul_add, Finset.sum_add_distrib])
  let u := ((m : ℚ)⁻¹ • (f.comp T)).toIntLinearMap
  have hu (x) : u x = (m : ℚ)⁻¹ * f (T x) := rfl
  have hT (x) : torusCharacterRestrict p.inclusion (T x) = s x := ht x
  refine ⟨u, fun x => by rw [hu]; exact primeDen_mul hl (primeDen_inv_nat hw) (hf _), ?_, ?_⟩
  · intro j
    let g := RootPairing.weylGroup.ofIdx p.rootDatum j
    have h : g • p.rootDatum.root j = -p.rootDatum.root j := p.rootDatum.reflection_apply_self j
    have he : T (g • p.rootDatum.root j) = T (p.rootDatum.root j) := by
      apply torus_injective p
      rw [hT, hT]
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun w => (mul_smul w g _).symm)
    have hu' : u (g • p.rootDatum.root j) = u (p.rootDatum.root j) := by rw [hu, hu, he]
    rw [h, map_neg] at hu'
    exact neg_eq_self.mp hu'
  · intro ψ
    have he : T (torusCharacterRestrict p.inclusion ψ) = m • ψ := by
      apply torus_injective p
      rw [hT, map_nsmul]
      simp only [s, weyl_fixed, Finset.sum_const, Finset.card_univ, m]
    have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hu, he, map_nsmul, nsmul_eq_mul, inv_mul_cancel_left₀ hm]

end Langlands.Endoscopy.Weighted.Facet.OriginMove
