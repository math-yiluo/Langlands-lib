import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetOriginMatrices
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Rational.DynamicCentralizerCocenterComparison
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.Torus.SplitDescent
import Langlands.GroupScheme.MatrixRepresentation.CharacterDifferential

/-! # Detecting small tangent vectors at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing OriginCoords
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

namespace TangentDetection

section Weights

variable {L : Type u} [Field L] {G : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)

/-- The cocenter comparison at cocharacter zero gives extension of any
character annihilating all coroots. -/
private theorem extend (χ : characterLattice p.torus)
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
private theorem fixed (V : Type*) [AddCommGroup V] (f : characterLattice p.torus →ₗ[ℤ] V)
    (hf : ∀ j, f (p.rootDatum.root j) = 0)
    (w : p.rootDatum.weylGroup) (χ : characterLattice p.torus) : f (w • χ) = f χ := by
  obtain ⟨g, hg⟩ := w
  change f (g • χ) = f χ
  induction hg using RootPairing.weylGroup.induction generalizing χ with
  | mem j =>
    change f (p.rootDatum.reflection j χ) = f χ
    rw [RootPairing.reflection_apply, map_sub, map_smul, hf, smul_zero, sub_zero]
  | one => rw [one_smul]
  | mul g h _ _ hg hh => rw [mul_smul, hg, hh]

/-- Test a toral linear form on roots and on restrictions of group characters.
The Weyl orbit sum belongs to the second family. -/
private theorem weight_zero {E : Type*} [Field E] (f : characterLattice p.torus →ₗ[ℤ] E)
    (hw : (Nat.card p.rootDatum.weylGroup : E) ≠ 0)
    (hr : ∀ j, f (p.rootDatum.root j) = 0)
    (hc : ∀ ψ : rationalCharacters G, f (torusCharacterRestrict p.inclusion ψ) = 0)
    (χ : characterLattice p.torus) : f χ = 0 := by
  classical
  let := Ngo.finite_weylGroup p.rootDatum
  let := Fintype.ofFinite p.rootDatum.weylGroup
  let s := ∑ w : p.rootDatum.weylGroup, w • χ
  have hs (g : p.rootDatum.weylGroup) : g • s = s := by
    unfold s
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun w => (mul_smul g w χ).symm)
  have ha (j : p.rootIndex) : p.rootDatum.toLinearMap s (p.rootDatum.coroot j) = 0 := by
    have h : p.rootDatum.reflection j s = s := hs (RootPairing.weylGroup.ofIdx _ j)
    rw [RootPairing.reflection_apply, sub_eq_self] at h
    have he := congrArg (p.rootDatum.coroot' j) h
    rw [map_smul, map_zero, show p.rootDatum.coroot' j (p.rootDatum.root j) = 2 from
      p.rootDatum.coroot_root_two j, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  obtain ⟨ψ, hψ⟩ := extend p s ha
  have h := hc ψ
  rw [hψ] at h
  unfold s at h
  simp only [map_sum, fixed p E f hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Nat.card_eq_fintype_card] at hw
  exact (mul_eq_zero.mp h).resolve_left hw

end Weights

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "Ω" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

attribute [local instance] originAffineExtension originFiniteExtension
local instance {S : Set D.I} : Fintype S := Fintype.ofFinite S

private theorem weyl_nonzero (C : Chart R P) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) :
    (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : Ω) ≠ 0 := by
  let := Ngo.finite_weylGroup D.datum
  have hn : ¬ ringChar k ∣ Nat.card D.datum.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom D.datum).comp D.datum.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective D.datum).comp Subtype.val_injective)
  refine fun h => hn (dvd_trans ?_ C.L.weyl_dvd)
  rw [Algebra.ringChar_eq k Ω]
  exact (ringChar.spec Ω _).mp h

private theorem bound (C : Chart R P) (X : Additive (lieKernel C.G K)) : C.splitBound 0 0 X ↔
    (∀ χ, (C.expand.symm X).1 χ ∈ O) ∧ ∀ a, (C.expand.symm X).2 a ∈ O := by
  simp only [mem_sepClosureIntegers_iff_addValuation]
  simp [Chart.splitBound, rootDepth]

private theorem bound_coroot (C : Chart R P) (a : R) :
    C.splitBound 0 0 (C.expand (toralCoroot K a, 0)) := by
  rw [bound, LinearEquiv.symm_apply_apply]
  exact ⟨fun χ => by rw [toralCoroot_apply]; exact intCast_mem _ _, fun _ => zero_mem _⟩

private theorem bound_root (C : Chart R P) (a : R) : C.splitBound 0 0 (C.root a) := by
  classical
  rw [← C.expand_single_one, bound, LinearEquiv.symm_apply_apply]
  refine ⟨fun _ => zero_mem _, fun b => ?_⟩
  change (Pi.single a 1 : R → K) b ∈ O
  by_cases h : b = a
  · rw [h, Pi.single_eq_same]; exact one_mem _
  · rw [Pi.single_eq_of_ne h]; exact zero_mem _

private theorem toral_root (C : Chart R P) (v : ToralPoint D K) (a : R) :
    ⁅C.expand (v, 0), C.root a⁆ = v (D.datum.root a) • C.root a := by
  obtain ⟨ξ, hξ, hv⟩ := C.toral v
  unfold Chart.root
  rw [hv, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ (C.mem a), ← hξ, C.L.coordinates_apply, map_smul, map_smul]

private theorem toral_toral (C : Chart R P) (v w : ToralPoint D K) :
    ⁅C.expand (v, 0), C.expand (w, 0)⁆ = 0 := by
  obtain ⟨ξ, -, hv⟩ := C.toral v
  obtain ⟨ζ, -, hw⟩ := C.toral w
  have hζ : toralVector C.p.toSplitPinning ζ ∈ weightSpace C.p.toSplitPinning.inclusion 0 :=
    Lie.targetMap_mem_weightSpace_zero C.p.toSplitPinning.inclusion ζ
  rw [hv, hw, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ hζ, Lie.characterValue_zero, Units.val_one,
    TrivSqZeroExt.snd_one, zero_smul, map_zero, map_zero]

private def coeff (C : Chart R P) (a : R) : Additive (lieKernel C.G K) →ₗ[K] K :=
  (LinearMap.proj a).comp ((LinearMap.snd K _ _).comp C.expand.symm.toLinearMap)

private theorem coeff_expand (C : Chart R P) (a : R) (v : ToralPoint D K) (w : R → K) :
    coeff C a (C.expand (v, w)) = w a := by
  change (C.expand.symm (C.expand (v, w))).2 a = w a
  rw [LinearEquiv.symm_apply_apply]

private theorem coeff_root [DecidableEq R] (C : Chart R P) (a b : R) :
    coeff C a (C.root b) = (Pi.single b 1 : R → K) a := by
  rw [← C.expand_single_one b, coeff_expand]

private theorem decompose (C : Chart R P) (v : ToralPoint D K) (w : R → K) :
    C.expand (v, w) = C.expand (v, 0) + ∑ b, w b • C.root b := by
  rw [show (v, w) = (v, (0 : R → K)) + (0, w) by simp, map_add, C.roots]
  rfl

private theorem coeff_toral (C : Chart R P) (a : R) (v : ToralPoint D K)
    (X : Additive (lieKernel C.G K)) :
    coeff C a ⁅C.expand (v, 0), X⁆ = v (D.datum.root a) * coeff C a X := by
  classical
  obtain ⟨⟨t, w⟩, rfl⟩ := C.expand.surjective X
  rw [coeff_expand, decompose C t w, lie_add, toral_toral, zero_add, lie_sum, map_sum,
    Finset.sum_eq_single a]
  · rw [lie_smul, toral_root, map_smul, map_smul, coeff_root, Pi.single_eq_same,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  · intro b _ h
    rw [lie_smul, toral_root, map_smul, map_smul, coeff_root, Pi.single_eq_of_ne h.symm,
      smul_zero, smul_zero]
  · simp

/-- Jacobi, applied with the coroot of the first root, shows that a
bracket of two root vectors has zero coefficient at the second root. -/
private theorem coeff_bracket (C : Chart R P) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a b : R) : coeff C a ⁅C.root b, C.root a⁆ = 0 := by
  have h := coeff_toral C a (toralCoroot K b) ⁅C.root b, C.root a⁆
  rw [leibniz_lie, toral_root, toral_root, smul_lie, lie_smul, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_eq_right,
    toralCoroot_apply, RootPairing.root_coroot_two, Int.cast_ofNat] at h
  exact (mul_eq_zero.mp h).resolve_left (two_ne_zero_sep A hp hr b)

private theorem coeff_ad_root (C : Chart R P) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : R) (X : Additive (lieKernel C.G K)) :
    coeff C a ⁅X, C.root a⁆ = (C.expand.symm X).1 (D.datum.root a) := by
  classical
  obtain ⟨⟨v, w⟩, rfl⟩ := C.expand.surjective X
  rw [LinearEquiv.symm_apply_apply, decompose C v w, add_lie, toral_root, sum_lie,
    map_add, map_smul, coeff_root, Pi.single_eq_same, smul_eq_mul, mul_one, map_sum]
  simp only [smul_lie, map_smul, coeff_bracket C hp hr, smul_zero, Finset.sum_const_zero, add_zero]

private theorem same_residue {x : K} {a b : Ω} (ha : B.ReducesTo x a) (hb : B.ReducesTo x b) :
    a = b := by
  obtain ⟨-, rfl⟩ := ha
  exact hb.choose_spec

private theorem root_residue (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (X : Additive (lieKernel C.G K)) {z : Residues R k}
    (hz : B.ReducesCoords (C.expand.symm X) z)
    (had : ∀ Y, C.splitBound 0 0 Y → B.ReducesCoords (C.expand.symm ⁅X, Y⁆) 0)
    (a : R) : z.2 a = 0 := by
  have h : B.ReducesTo (coeff C a ⁅X, C.expand (toralCoroot K a, 0)⁆) 0 :=
    (had _ (bound_coroot C a)).2 a
  rw [← lie_skew, map_neg, coeff_toral, toralCoroot_apply, RootPairing.root_coroot_two,
    Int.cast_ofNat, ← neg_mul] at h
  have htwo : B.ReducesTo (-(2 : K)) (-(2 : Ω)) := by
    refine ⟨by rw [← one_add_one_eq_two]; exact neg_mem (add_mem (one_mem _) (one_mem _)), ?_⟩
    change B.integerResidue (-(2 : O)) = _
    rw [map_neg, map_ofNat]
  exact (mul_eq_zero.mp (same_residue (reduces_mul htwo (hz.2 a)) h)).resolve_left
    (neg_ne_zero.mpr (two_ne_zero_bar hp hr a))

private theorem weight_residue (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (X : Additive (lieKernel C.G K)) {z : Residues R k}
    (hz : B.ReducesCoords (C.expand.symm X) z)
    (had : ∀ Y, C.splitBound 0 0 Y → B.ReducesCoords (C.expand.symm ⁅X, Y⁆) 0)
    (a : R) : z.1 (D.datum.root a) = 0 := by
  have h : B.ReducesTo (coeff C a ⁅X, C.root a⁆) 0 := (had _ (bound_root C a)).2 a
  rw [coeff_ad_root C hp hr] at h
  exact same_residue (hz.1 _) h

private theorem commutative_bracket {L : Type u} [Field L]
    (T : CommGroupScheme (Spec (CommRingCat.of L)))
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    (x y : Additive (lieKernel T.toGrp L)) : ⁅x, y⁆ = 0 := by
  let c := Lie.finiteCoordinates T.toGrp
  apply (c.equiv (.of L L)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket c, map_zero]
  have h := Lie.adjointDifferentialFamily_targetMap_targetMap c (T := T) (𝟙 T.toGrp)
    y.toMul x.toMul
  change Lie.adjointDifferentialFamily c (Lie.targetMapLinear (𝟙 T.toGrp) L x)
    (c.equiv (.of L L) (Lie.targetMapLinear (𝟙 T.toGrp) L y)) = 0 at h
  rw [Lie.targetMapLinear_id, LinearMap.id_apply, LinearMap.id_apply] at h
  exact h

private theorem target_conjugate (C : Chart R P) (ψ : rationalCharacters (extG C.G))
    (x : Additive (lieKernel (extG C.G) K)) :
    Lie.targetMapLinear ψ.toMul K ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm
      (adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K x))) =
      Lie.targetMapLinear ψ.toMul K x := by
  obtain ⟨g, hg⟩ := (Lie.affineBaseChangeEquiv F K C.G K).surjective C.g
  rw [← hg, ← Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.symm_apply_apply,
    SplitExistence.targetMapLinear_adjoint]
  apply Additive.toMul.injective
  apply Subtype.ext
  let t := Lie.constant (Gm (Spec (CommRingCat.of K))).toGrp (g ≫ ψ.toMul.hom.hom)
  change t * (Lie.targetMapLinear ψ.toMul K x).toMul.val * t⁻¹ = _
  rw [mul_comm t, mul_inv_cancel_right]

private theorem target_root (C : Chart R P) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (ψ : rationalCharacters (extG C.G)) (a : R) :
    Lie.targetMapLinear ψ.toMul K ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm
      (C.root a)) = 0 := by
  obtain ⟨ξ, hξ, -⟩ := C.toral (toralCoroot K a)
  have h := PinnedOrbit.toral_bracket ξ (C.mem a)
  rw [← hξ, C.L.coordinates_apply, toralCoroot_apply, RootPairing.root_coroot_two,
    Int.cast_ofNat] at h
  have h' := congrArg (Lie.targetMapLinear ψ.toMul K) h
  rw [Lie.targetMapLinear_lie, commutative_bracket, map_smul] at h'
  rw [Chart.root, target_conjugate]
  exact (smul_eq_zero.mp h'.symm).resolve_left (two_ne_zero_sep A hp hr a)

private theorem character_value (C : Chart R P) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (ψ : rationalCharacters (extG C.G))
    (X : Additive (lieKernel C.G K)) :
    MatrixRepresentation.characterTangentScalar ψ
        ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm X).toMul =
      (C.expand.symm X).1 (C.L.weight.symm (torusCharacterRestrict C.p.toSplitPinning.inclusion ψ)) := by
  obtain ⟨⟨v, w⟩, rfl⟩ := C.expand.surjective X
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨ξ, hξ, hv⟩ := C.toral v
  have hd : Lie.targetMapLinear ψ.toMul K ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm
      (C.expand (v, w))) = Lie.targetMapLinear ψ.toMul K (toralVector C.p.toSplitPinning ξ) := by
    rw [decompose C v w, hv, map_add, map_add, target_conjugate]
    simp only [map_sum, map_smul, target_root C hp hr, smul_zero, Finset.sum_const_zero, add_zero]
  let χ := torusCharacterRestrict C.p.toSplitPinning.inclusion ψ
  have hval : (Lie.targetMapLinear ψ.toMul K (toralVector C.p.toSplitPinning ξ)).toMul.val =
      ξ.val ≫ (CommGroupScheme.groupHom χ).hom.hom := by
    change (ξ.val ≫ C.p.toSplitPinning.inclusion.hom.hom) ≫ ψ.toMul.hom.hom = _
    rw [Category.assoc]
    rfl
  change (Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K (DualNumber K))
    (Lie.targetMapLinear ψ.toMul K ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm
       (C.expand (v, w)))).toMul.val : DualNumber K).snd = v (C.L.weight.symm χ)
  rw [hd, hval, ← C.L.coordinates_apply, LinearEquiv.apply_symm_apply, hξ]
  rfl

private theorem small (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (X : Additive (lieKernel C.G K)) (hX : C.splitBound 0 0 X)
    (had : ∀ Y, C.splitBound 0 0 Y → B.ReducesCoords (C.expand.symm ⁅X, Y⁆) 0)
    (hχ : ∀ χ : rationalCharacters (extG C.G), B.ReducesTo
      (MatrixRepresentation.characterTangentScalar χ ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm X).toMul) 0) :
    B.ReducesCoords (C.expand.symm X) 0 := by
  obtain ⟨z, hz⟩ := (OriginCoords.bound_iff C X).mp hX
  have ht (χ : D.X) : z.1 χ = 0 := by
    let f := z.1.comp C.L.weight.symm.toLinearMap
    have ha (j : C.p.rootIndex) : f (C.p.toSplitPinning.rootDatum.root j) = 0 := by
      change z.1 (C.L.weight.symm _) = 0
      rw [← C.L.root, LinearEquiv.symm_apply_apply]
      exact weight_residue hp hr X hz had _
    have hb (ψ : rationalCharacters (extG C.G)) :
        f (torusCharacterRestrict C.p.toSplitPinning.inclusion ψ) = 0 := by
      have h := hχ ψ
      rw [character_value C hp hr] at h
      exact same_residue (hz.1 _) h
    have he := weight_zero C.p.toSplitPinning f (weyl_nonzero C hp hr) ha hb (C.L.weight χ)
    change z.1 (C.L.weight.symm (C.L.weight χ)) = 0 at he
    rwa [LinearEquiv.symm_apply_apply] at he
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · change B.ReducesTo _ (0 : Ω)
    rw [← ht χ]
    exact hz.1 χ
  · change B.ReducesTo _ (0 : Ω)
    rw [← root_residue hp hr X hz had a]
    exact hz.2 a

/-- A finite family in the maximal ideal of a valuation ring has a common
divisor in that ideal, including when the family is empty. -/
private theorem divisor {J : Type*} [Fintype J] (f : J → O) (hf : ∀ i, f i ∈ maximalIdeal O) :
    ∃ d : O, d ∈ maximalIdeal O ∧ ∀ i, d ∣ f i := by
  classical
  suffices h : ∀ s : Finset J, ∃ d : O, d ∈ maximalIdeal O ∧ ∀ i ∈ s, d ∣ f i by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Ideal.zero_mem _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, hd, h⟩ := ih
    rcases ValuationRing.dvd_total d (f i) with hi | hi
    · refine ⟨d, hd, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact h j hj
    · refine ⟨f i, hf i, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact dvd_refl _
      · exact hi.trans (h j hj)

private theorem coords_divisor {J : Type*} [Fintype J] (f : J → K)
    (hf : ∀ i, B.ReducesTo (f i) 0) : ∃ d : O, d ∈ maximalIdeal O ∧
    ∀ i, (d : K)⁻¹ * f i ∈ O ∧ f i = (d : K) * ((d : K)⁻¹ * f i) := by
  let g : J → O := fun i => ⟨f i, (hf i).choose⟩
  have hg (i : J) : g i ∈ maximalIdeal O := by
    apply (residue_eq_zero_iff _).mp
    apply B.extensionIntegersResidue.injective
    rw [map_zero]
    exact (hf i).choose_spec
  obtain ⟨d, hd, hh⟩ := divisor g hg
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨t, ht⟩ := hh i
  have he : f i = (d : K) * (t : K) := congrArg Subtype.val ht
  rw [he]
  by_cases hz : (d : K) = 0
  · simp [hz]
  · rw [inv_mul_cancel_left₀ hz]
    exact ⟨t.property, rfl⟩

private theorem factor (X : Additive (lieKernel C.G K)) (hx : B.ReducesCoords (C.expand.symm X) 0) :
    ∃ d : O, d ∈ maximalIdeal O ∧ ∃ Z, C.splitBound 0 0 Z ∧ X = (d : K) • Z := by
  classical
  let b := Module.finBasis ℤ D.X
  let f : Fin (Module.finrank ℤ D.X) ⊕ R → K :=
    Sum.elim (fun i => (C.expand.symm X).1 (b i)) (C.expand.symm X).2
  have hf : ∀ i, B.ReducesTo (f i) 0 := by
    rintro (i | a)
    · exact hx.1 (b i)
    · exact hx.2 a
  obtain ⟨d, hd, h⟩ := coords_divisor f hf
  let Z := (d : K)⁻¹ • X
  have ht (i) : (C.expand.symm Z).1 (b i) ∈ O := by
    rw [show Z = (d : K)⁻¹ • X from rfl, map_smul]
    exact (h (.inl i)).1
  refine ⟨d, hd, Z, (bound C Z).mpr ⟨?_, ?_⟩, ?_⟩
  · intro χ
    rw [← b.sum_repr χ, map_sum]
    apply sum_mem
    intro i _
    rw [map_smul]
    exact zsmul_mem (ht i) _
  · intro a
    rw [show Z = (d : K)⁻¹ • X from rfl, map_smul]
    exact (h (.inr a)).1
  · apply C.expand.symm.injective
    rw [map_smul, show Z = (d : K)⁻¹ • X from rfl, map_smul]
    apply Prod.ext
    · apply b.ext
      intro i
      exact (h (.inl i)).2
    · funext a
      exact (h (.inr a)).2

end TangentDetection

open TangentDetection

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

attribute [local instance] originAffineExtension originFiniteExtension

/-- An integral vector whose adjoint and character differentials vanish
modulo the maximal ideal is a small multiple of an integral vector. -/
theorem detects_tangent (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (X : Additive (lieKernel C.G K)) (hX : C.splitBound 0 0 X)
    (had : ∀ Y, C.splitBound 0 0 Y → B.ReducesCoords (C.expand.symm ⁅X, Y⁆) 0)
    (hχ : ∀ χ : rationalCharacters (extG C.G), B.ReducesTo
      (MatrixRepresentation.characterTangentScalar χ
        ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm X).toMul) 0) :
    ∃ d : O, d ∈ maximalIdeal O ∧ ∃ Z, C.splitBound 0 0 Z ∧ X = (d : K) • Z :=
  factor X (small hp hr X hX had hχ)

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
