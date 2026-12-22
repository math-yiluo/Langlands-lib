import Langlands.Stabilization.Elliptic.DualModel.Embeddings
import Langlands.GroupScheme.Reductive.TitsKernelIndexData
import Langlands.GroupScheme.Torus.CharacterIsomorphism

/-! # Geometric conjugation of tori and conjugation in the dual group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.LocalDuality

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

section Transpose

variable {k : Type} [Field k] {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {J J' : Type} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
  {P' : RootDatum J' (characterLattice T') (cocharacterLattice T')}

/-- For an equivalence of root data whose pairings are the lattice pairings, a weight map given
by an isomorphism of tori forces the coweight map, and conversely. -/
theorem weightMap_iff_coweightMap (hP : P.toLinearMap = latticePairing T)
    (hP' : P'.toLinearMap = latticePairing T') (e : RootPairing.Equiv P P') (φ : T ≅ T') :
    (∀ χ, e.weightMap χ = φ.inv ≫ χ) ↔ (∀ ν, e.coweightEquiv ν = ν ≫ φ.inv) := by
  have htr : ∀ χ ν, P'.toLinearMap (e.weightMap χ) ν = P.toLinearMap χ (e.coweightEquiv ν) := by
    intro χ ν
    have := LinearMap.congr_fun
      (RootPairing.Hom.weight_coweight_transpose_apply P P' ν e.toHom) χ
    simpa using this
  constructor
  · intro h ν
    apply P.flip.toPerfPair.injective
    ext χ
    change P.toLinearMap χ (e.coweightEquiv ν) = P.toLinearMap χ (ν ≫ φ.inv)
    rw [← htr, h, hP, hP', latticePairing_precomp]
  · intro h χ
    apply P'.toPerfPair.injective
    ext ν
    change P'.toLinearMap (e.weightMap χ) ν = P'.toLinearMap (φ.inv ≫ χ) ν
    rw [htr, h, hP, hP', latticePairing_precomp]

end Transpose

section Normalizing

variable {K : Type} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]

/-- For a split pinning, a torus automorphism is induced by a normalizing point exactly when its
action on characters is given by an element of the Weyl group. -/
theorem exists_normalizing_iff (p : SplitPinning H) (ψ : p.torus ≅ p.torus) :
    (∃ n, IsNormalizingPoint p.inclusion n ψ) ↔
      ∃ w ∈ p.rootDatum.weylGroup, ∀ χ, w.weightMap χ = ψ.inv ≫ χ := by
  constructor
  · rintro ⟨n, hn⟩
    exact StarActionIndependence.exists_weyl_of_isNormalizingPoint p hn
  · rintro ⟨w, hw, hwχ⟩
    let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have hW := (weylGroup K H p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
      p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
    have hmem : w.weightEquiv ∈ weylImage p.inclusion := by
      rw [hW]
      exact Subgroup.mem_map.2 ⟨w, hw, rfl⟩
    obtain ⟨m, hm⟩ := MonoidHom.mem_range.1 hmem
    have hτ := isNormalizingPoint_normalizingAut p.inclusion m
    have heq : normalizingAut p.inclusion m = ψ := by
      have hinv : (normalizingAut p.inclusion m).inv = ψ.inv := by
        apply IsSplitTorus.hom_ext_of_characters p.isSplitTorus
        intro χ
        have h1 := LinearEquiv.congr_fun hm χ
        rw [weylAction_apply] at h1
        rw [h1]
        exact hwχ χ
      exact Iso.ext ((Iso.inv_eq_inv _ _).mp hinv)
    exact ⟨m, heq ▸ hτ⟩

end Normalizing

section Compare

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (a₀ : Choice F G)

local notation "K" => AlgebraicClosure F

/-- The transport conjugator is a conjugation comparison from the base choice. -/
theorem transport_comparison (a : Choice F G) :
    a₀.IsConjugationComparison K a (transport hG a₀ a).g (transport hG a₀ a).iso :=
  (transport hG a₀ a).conj

/-- The coweight map of the transport equivalence is precomposition with the inverse torus
isomorphism. -/
theorem transport_coweight (a : Choice F G) (ν : a.lattice K) :
    (transport hG a₀ a).equiv.coweightEquiv ν = ν ≫ (transport hG a₀ a).iso.inv :=
  (weightMap_iff_coweightMap (pin hG a₀).toSplitPinning.isRootDatum.1
    (pin hG a).toSplitPinning.isRootDatum.1 (transport hG a₀ a).equiv
    (transport hG a₀ a).iso).mp (fun χ => congrFun (transport hG a₀ a).weight χ) ν

theorem transport_coweight_symm (a : Choice F G) (ν : a₀.lattice K) :
    (transport hG a₀ a).equiv.coweightEquiv.symm ν = ν ≫ (transport hG a₀ a).iso.hom := by
  apply (transport hG a₀ a).equiv.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply, transport_coweight, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The automorphism of the base torus obtained from `e` through the two transports. -/
abbrev baseAut (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (pin hG a₀).toSplitPinning.torus ≅ (pin hG a₀).toSplitPinning.torus :=
  ((transport hG a₀ b).iso ≪≫ e.symm) ≪≫ (transport hG a₀ a).iso.symm

omit [LocallyOfFiniteType G.X.hom] in
theorem isNormalizingPoint_iff (n : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (ψ : (pin hG a₀).toSplitPinning.torus ≅ (pin hG a₀).toSplitPinning.torus) :
    IsNormalizingPoint (pin hG a₀).toSplitPinning.inclusion n ψ ↔
      a₀.IsConjugationComparison K a₀ n ψ := Iff.rfl

/-- Geometric conjugation from `a` to `b` through `e` amounts to a normalizing point of the
base torus. -/
theorem exists_comparison_iff (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (∃ g, a.IsConjugationComparison K b g e) ↔
      ∃ n, a₀.IsConjugationComparison K a₀ n (baseAut hG a₀ a b e) := by
  have ha := transport_comparison hG a₀ a
  have hb := transport_comparison hG a₀ b
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(transport hG a₀ a).g⁻¹ * (g⁻¹ * (transport hG a₀ b).g),
      (hb.trans hg.symm).trans ha.symm⟩
  · rintro ⟨n, hn⟩
    have h := (hb.symm.trans hn).trans ha
    have he : ((transport hG a₀ b).iso.symm ≪≫ baseAut hG a₀ a b e) ≪≫
        (transport hG a₀ a).iso = e.symm := by
      ext
      simp
    rw [he] at h
    exact ⟨_, h.symm⟩

/-- Geometric conjugation from `a` to `b` through `e` amounts to a Weyl element of the base
datum acting on cocharacters through the induced automorphism of the base torus. -/
theorem exists_comparison_iff_weyl (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (∃ g, a.IsConjugationComparison K b g e) ↔
      ∃ w ∈ (pin hG a₀).toSplitPinning.rootDatum.weylGroup,
        ∀ ν, w.coweightEquiv ν = ν ≫ (baseAut hG a₀ a b e).inv := by
  refine (exists_comparison_iff hG a₀ a b e).trans ?_
  refine (exists_congr fun n => (isNormalizingPoint_iff hG a₀ n (baseAut hG a₀ a b e)).symm).trans ?_
  refine (exists_normalizing_iff (pin hG a₀).toSplitPinning (baseAut hG a₀ a b e)).trans ?_
  exact exists_congr fun w => and_congr_right fun _ =>
    weightMap_iff_coweightMap (pin hG a₀).toSplitPinning.isRootDatum.1
      (pin hG a₀).toSplitPinning.isRootDatum.1 w (baseAut hG a₀ a b e)

/-- The lattice automorphism through which the dual pullback along `e` acts on the base
dual torus. -/
def compareLattice (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (baseDatum hG a₀).Y ≃ₗ[ℤ] (baseDatum hG a₀).Y :=
  (transport hG a₀ a).equiv.coweightEquiv.symm.trans
    ((cocharacterLattice.congr e).toIntLinearEquiv.trans (transport hG a₀ b).equiv.coweightEquiv)

theorem compareLattice_apply (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) (ν : (baseDatum hG a₀).Y) :
    compareLattice hG a₀ a b e ν = ν ≫ (baseAut hG a₀ a b e).inv := by
  change (transport hG a₀ b).equiv.coweightEquiv
    ((transport hG a₀ a).equiv.coweightEquiv.symm ν ≫ e.hom) = _
  rw [transport_coweight_symm, transport_coweight]
  simp [Category.assoc]

theorem dualTransport_dualPullback (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) (z : TorusDualPoints b) :
    dualTransport hG a₀ a (dualPullback a b e.hom z) =
      (dualTransport hG a₀ b z).comp
        (compareLattice hG a₀ a b e).toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun y => ?_
  induction y using Multiplicative.rec with
  | ofAdd ν =>
    change z (Multiplicative.ofAdd ((transport hG a₀ a).equiv.coweightEquiv.symm ν ≫ e.hom)) =
      z (Multiplicative.ofAdd ((transport hG a₀ b).equiv.coweightEquiv.symm
        ((transport hG a₀ b).equiv.coweightEquiv
          ((transport hG a₀ a).equiv.coweightEquiv.symm ν ≫ e.hom))))
    rw [LinearEquiv.symm_apply_apply]

/-- The dual torus of the base datum inside the matrix dual group. -/
def baseEmbed : DualTorus (baseDatum hG a₀) →* ComplexGL (theLGroup hG a₀).n :=
  (rep (baseDatum hG a₀) (outerIncl hG a₀)).comp (dualSection (baseDatum hG a₀))

theorem embed_eq_baseEmbed (a : Choice F G) (z : TorusDualPoints a) :
    embed hG a₀ a z = baseEmbed hG a₀ (dualTransport hG a₀ a z) := rfl

theorem baseEmbed_conj_iff_weyl (f : (baseDatum hG a₀).Y ≃ₗ[ℤ] (baseDatum hG a₀).Y) :
    (∃ x ∈ (theLGroup hG a₀).dual, ∀ y, x * baseEmbed hG a₀ y * x⁻¹ =
      baseEmbed hG a₀ (y.comp f.toAddMonoidHom.toMultiplicative)) ↔
      ∃ w ∈ (baseDatum hG a₀).datum.weylGroup, ∀ y, w.coweightEquiv y = f y := by
  rw [theLGroup_dual]
  exact exists_conj_iff_weyl (baseDatum hG a₀) (outerIncl hG a₀) f

theorem embed_conj_iff (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    (x : ComplexGL (theLGroup hG a₀).n) :
    (∀ z, x * embed hG a₀ b z * x⁻¹ = embed hG a₀ a (dualPullback a b e.hom z)) ↔
      ∀ y, x * baseEmbed hG a₀ y * x⁻¹ = baseEmbed hG a₀
        (y.comp (compareLattice hG a₀ a b e).toAddMonoidHom.toMultiplicative) := by
  constructor
  · intro h y
    have := h ((dualTransport hG a₀ b).symm y)
    rwa [embed_eq_baseEmbed, embed_eq_baseEmbed, dualTransport_dualPullback,
      MulEquiv.apply_symm_apply] at this
  · intro h z
    rw [embed_eq_baseEmbed, embed_eq_baseEmbed, dualTransport_dualPullback]
    exact h _

/-- Geometric conjugation of maximal tori corresponds to conjugation of their dual
embeddings inside the matrix dual group. -/
theorem embed_compare (a b : Choice F G)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (∃ g, a.IsConjugationComparison K b g e) ↔
      ∃ x ∈ (theLGroup hG a₀).dual, ∀ z,
        x * embed hG a₀ b z * x⁻¹ = embed hG a₀ a (dualPullback a b e.hom z) := by
  refine (exists_comparison_iff_weyl hG a₀ a b e).trans (Iff.trans ?_
    (exists_congr fun x => and_congr_right fun _ => embed_conj_iff hG a₀ a b e x).symm)
  refine Iff.trans ?_ (baseEmbed_conj_iff_weyl hG a₀ (compareLattice hG a₀ a b e)).symm
  exact exists_congr fun w => and_congr_right fun _ => forall_congr' fun ν => by
    rw [compareLattice_apply]
    exact Iff.rfl

end Compare

end Langlands.Stabilization.Elliptic.DualModelConstruction
