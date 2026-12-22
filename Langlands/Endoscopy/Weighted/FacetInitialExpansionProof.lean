import Langlands.Endoscopy.Weighted.FacetInitial
import Langlands.Endoscopy.Weighted.KostantCorrectionRankOne
import Langlands.Endoscopy.Weighted.KostantCorrectionTransport
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.Ngo.CameralToralPart
import Langlands.Ngo.CameralWallRegular
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Common root words and Lie expansions for paired pinnings -/

noncomputable section

universe i x y r u v

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.InitialExpansion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

/-! ### Simple reflections of the ambient datum -/

/-- The composite of the reflections of the ambient datum along a list of
root indices, the first entry acting last. -/
def reflectionWord {D : BasedDatum.{i,x,y}} (l : List D.I) : D.X ≃ₗ[ℤ] D.X :=
  (l.map D.datum.reflection).prod

section Levi

variable {K : Type u} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom M.X.hom] {D : BasedDatum.{i,x,y}} {S : Set D.I}

/-- Levi coordinates carry composites of ambient reflections to the composites
of the corresponding reflections of the split pinning. -/
theorem weight_reflectionWord {p : SplitPinning M} (L : LeviCoordinates p D S)
    (l : List p.rootIndex) (χ : D.X) :
    L.weight (reflectionWord (l.map fun j => (L.index j : D.I)) χ) =
      (l.map p.rootDatum.reflection).prod (L.weight χ) := by
  have h : L.conjugate (reflectionWord (l.map fun j => (L.index j : D.I))) =
      (l.map p.rootDatum.reflection).prod := by
    rw [reflectionWord, List.map_map, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun j _ => L.reflection j
  rw [← L.conjugate_apply, h]

/-- The ambient root of a reflected index is the reflected ambient root. -/
theorem root_reflectionPerm {p : SplitPinning M} (L : LeviCoordinates p D S)
    (j l : p.rootIndex) :
    D.datum.root (L.index (p.rootDatum.reflectionPerm j l)) =
      D.datum.reflection (L.index j) (D.datum.root (L.index l)) := by
  apply L.weight.injective
  rw [L.root, RootPairing.root_reflectionPerm, ← L.root l, ← L.reflection j, L.conjugate_apply]

/-- Every root of the pinning is a composite of simple reflections applied to
a simple root, written in the ambient datum. -/
theorem exists_word {p : SplitPinning M} (L : LeviCoordinates p D S) (l₀ : p.rootIndex) :
    ∃ (s : p.base.support) (l : List p.base.support),
      D.datum.root (L.index l₀) =
        reflectionWord (l.map fun j => (L.index j.val : D.I)) (D.datum.root (L.index s.val)) := by
  let := p.isReduced
  refine p.base.induction_reflect l₀ (p := fun l₀ => ∃ (s : p.base.support)
      (l : List p.base.support), D.datum.root (L.index l₀) =
        reflectionWord (l.map fun j => (L.index j.val : D.I)) (D.datum.root (L.index s.val)))
    ?_ ?_ ?_
  · rintro j ⟨s, l, h⟩
    refine ⟨s, l ++ [s], ?_⟩
    rw [root_reflectionPerm, RootPairing.reflection_apply_self, h]
    simp [reflectionWord, List.prod_append, map_neg]
  · intro j hj
    exact ⟨⟨j, hj⟩, [], by simp [reflectionWord]⟩
  · rintro j m ⟨s, l, h⟩ hm
    refine ⟨s, ⟨m, hm⟩ :: l, ?_⟩
    rw [root_reflectionPerm, h]
    simp [reflectionWord]

/-- A system of words on the roots indexed by `S`, with base the images of the
simple roots of the pinning. -/
theorem exists_words {p : SplitPinning M} (L : LeviCoordinates p D S) :
    ∃ (w : Words S) (b : w.base ≃ p.base.support), (∀ j, L.index (b j).val = j.val) ∧
      ∀ a : S, D.datum.root a.val =
        reflectionWord ((w.word a).map fun j => j.val.val) (D.datum.root (w.start a).val.val) := by
  classical
  let f : p.base.support → S := fun s => L.index s.val
  have hf : Function.Injective f := fun s t h => Subtype.ext (L.index.injective h)
  let e := Equiv.ofInjective f hf
  choose s l h using fun a : S => exists_word L (L.index.symm a)
  refine ⟨⟨Set.range f, fun a => e (s a), fun a => (l a).map e⟩, e.symm, fun j => ?_,
    fun a => ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply j)
  · have ha := h a
    rw [L.index.apply_symm_apply] at ha
    rw [ha, List.map_map]
    rfl

end Levi

/-! ### The simple lifts on weight spaces -/

section Algebra

variable {R H : Type*} [CommRing R] [Group H] (A B : R → H) (D : Rˣ → H)
    (addA : ∀ x y, A (x+y) = A x * A y) (addB : ∀ x y, B (x+y) = B x * B y)
    (rel : ∀ x y (v : Rˣ), v.val = 1 + x*y →
      A x * B y = B ((v⁻¹).val * y) * D v * A ((v⁻¹).val * x))

include addA addB rel in
/-- The braid relation for two additive families satisfying the rank-one
relation, when two is a unit. -/
theorem braid (v : Rˣ) (hv : v.val = 2) (na : ∀ x, A (-x) = (A x)⁻¹)
    (nb : ∀ x, B (-x) = (B x)⁻¹) :
    A 1 * B (-1) * A 1 = B (-1) * A 1 * B (-1) := by
  have hp := congrArg Inv.inv (rel 1 1 v (by rw [hv]; ring))
  have hm := congrArg Inv.inv (rel (-1) (-1) v (by rw [hv]; ring))
  simp only [mul_neg_one, mul_one, mul_inv_rev, ← na, ← nb, neg_neg] at hp hm
  have half : (v⁻¹).val + (v⁻¹).val = 1 := by
    rw [← mul_two, ← hv, Units.inv_mul]
  have key : A 1 * (B (-1) * A (-1)) = B 1 * A 1 * B (-1) := by
    rw [hp, hm, ← mul_assoc, ← addA, show 1 + -(v⁻¹).val = (v⁻¹).val by linear_combination -half,
      mul_assoc, mul_assoc, ← addB, show (v⁻¹).val + -1 = -(v⁻¹).val by linear_combination half]
  rw [na, ← mul_assoc, mul_inv_eq_iff_eq_mul] at key
  rw [nb 1] at key ⊢
  rw [mul_assoc (B 1)⁻¹]
  exact (show A 1 * (B 1)⁻¹ * A 1 = (B 1)⁻¹ * (B 1 * A 1 * (B 1)⁻¹ * A 1) by group).trans
    (congrArg ((B 1)⁻¹ * ·) key.symm)

end Algebra

section RankOne

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)

/-- The rank-one relation of the root maps, on scalar points. -/
theorem gauss (Z : Over (Spec (CommRingCat.of k))) (x y : Γ(Z.left, ⊤)) (v : Γ(Z.left, ⊤)ˣ)
    (hv : v.val = 1 + x*y) :
    rootPoint (r.pos a) Z x * rootPoint (r.neg a) Z y =
    rootPoint (r.neg a) Z ((v⁻¹).val * y) *
      cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v *
      rootPoint (r.pos a) Z ((v⁻¹).val * x) := by
  let q := VectorGroup.scalarPoint (CommRingCat.of k) Z
  have h (b : Γ(Z.left, ⊤)) : RootCell.crd (q b) = b := by
    rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
  exact r.relation a Z (q x) (q y) (q ((v⁻¹).val * x)) (q ((v⁻¹).val * y)) v (by rwa [h, h])
    (by rw [h, h]) (by rw [h, h])

/-- When two is invertible, the simple lift is the normalizing Weyl point of the
two root maps. -/
theorem simpleLift_eq (h2 : (2 : k) ≠ 0) :
    r.simpleLift a = G.constantPoint (LocalSplitCell.weylPoint (r.pos a) (r.neg a))
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) := by
  let v := Units.map (secMap k).toMonoidHom (Units.mk0 2 h2)
  have hv : v.val = 2 := map_ofNat (secMap k) 2
  simp only [KostantRootMaps.simpleLift, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint,
    map_neg, map_one, constantPoint_weylPoint]
  let Z := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  exact braid (rootPoint (r.pos a) Z) (rootPoint (r.neg a) Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a))
    (rootPoint_add _ _) (rootPoint_add _ _) (gauss r a Z) v hv
    (rootPoint_neg _ _) (rootPoint_neg _ _)

/-- A simple lift carries a weight space to the weight space of the reflected
character. -/
theorem simpleLift_mem_weightSpace (h2 : (2 : k) ≠ 0) {χ : characterLattice p.torus}
    {X : Additive (lieKernel G k)} (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (r.simpleLift a) X ∈ weightSpace p.inclusion (p.rootDatum.reflection a χ) := by
  have h := (KostantTransition.normalizes r a).adjoint_mem_weightSpace hX
  have he : p.rootDatum.reflection a χ = (latticeReflectionIso (p.rootDatum.root a)
      (p.rootDatum.coroot a) (KostantTransition.pairing_two a)).inv ≫ χ := by
    change _ = characterAut (latticeReflectionIso _ _ _) χ
    rw [characterAut_latticeReflectionIso, ← p.isRootDatum.1, RootPairing.reflection_apply]
    rfl
  rw [simpleLift_eq r a h2, he]
  exact h

/-- A product of simple lifts carries a weight space to the weight space of the
character moved by the product of the simple reflections. -/
theorem simpleLifts_mem_weightSpace (h2 : (2 : k) ≠ 0) (l : List p.base.support)
    {χ : characterLattice p.torus} {X : Additive (lieKernel G k)}
    (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (l.map r.simpleLift).prod X ∈ weightSpace p.inclusion
      ((l.map fun s : p.base.support => p.rootDatum.reflection s.val).prod χ) := by
  induction l with
  | nil => simpa using hX
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [map_mul, Module.End.mul_apply, LinearEquiv.mul_apply]
    exact simpleLift_mem_weightSpace r s h2 ih

/-- The same statement for a word whose letters are indexed through a map to
the simple roots. -/
theorem simpleWord_mem_weightSpace (h2 : (2 : k) ≠ 0) {β : Type*} (f : β → p.base.support)
    (l : List β) {χ : characterLattice p.torus} {X : Additive (lieKernel G k)}
    (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (l.map fun j => r.simpleLift (f j)).prod X ∈ weightSpace p.inclusion
      ((l.map fun j => p.rootDatum.reflection (f j).val).prod χ) := by
  induction l with
  | nil => simpa using hX
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [map_mul, Module.End.mul_apply, LinearEquiv.mul_apply]
    exact simpleLift_mem_weightSpace r (f s) h2 ih

end RankOne

/-! ### Two is nonzero in good characteristic -/

/-- In a characteristic that is good for the rank, two is nonzero as soon as the
ambient datum has a root. -/
theorem two_ne_zero_of_good {D : BasedDatum.{i,x,y}} {k : Type r} [Field k] {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hN : Module.finrank ℤ D.X ≤ N) (a : D.I) :
    (2 : k) ≠ 0 := by
  have : Nontrivial D.X := ⟨⟨_, 0, D.datum.ne_zero a⟩⟩
  have hpos : 0 < Module.finrank ℤ D.X := Module.finrank_pos
  have h3 := hp.2.1
  intro h
  have hdvd : ringChar k ∣ 2 := (ringChar.spec k 2).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd two_pos hdvd
  omega

/-- Two is nonzero in a separable closure of a local field whose residue field
has two nonzero. -/
theorem two_ne_zero_closure {k : Type r} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (A : FieldFrame k F)
    (h : (2 : k) ≠ 0) : (2 : SeparableClosure F) ≠ 0 := by
  intro he
  have hF : (2 : F) = 0 := (algebraMap F (SeparableClosure F)).injective (by
    rw [map_ofNat, map_zero]
    exact he)
  have e : (2 : FML.ringOfIntegers F) = 0 := Subtype.ext hF
  apply h
  let f := A.residue.toRingHom.comp (IsLocalRing.residue (FML.ringOfIntegers F))
  simpa only [map_ofNat, map_zero] using congrArg f e

/-! ### Toral coordinates -/

section Toral

open SplitCharacterPoint

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom T.X.hom]

/-- The differential at the identity of a character of the torus. -/
def differential (χ : characterLattice T) : Additive (lieKernel T.toGrp k) →ₗ[k] k where
  toFun z := (value χ z.toMul.val : DualNumber k).snd
  map_add' x y := by
    have h : value χ (x.toMul.val * y.toMul.val) = value χ x.toMul.val * value χ y.toMul.val := by
      rw [value, value, value, MonObj.mul_comp, map_mul]
    change (value χ (x.toMul.val * y.toMul.val) : DualNumber k).snd = _
    rw [h, Units.val_mul, TrivSqZeroExt.snd_mul, Cameral.Wall.tangent_fst,
      Cameral.Wall.tangent_fst]
    rw [one_smul, MulOpposite.op_one, one_smul, add_comm]
  map_smul' c x := by
    rw [lieKernel_smul_toMul, lieKernelScale_val, value_affineMap]
    exact GeneralLinear.DualNumber.epsilonScale_snd c (value χ x.toMul.val)

theorem differential_add (χ ψ : characterLattice T) (z : Additive (lieKernel T.toGrp k)) :
    differential (χ + ψ) z = differential χ z + differential ψ z := by
  change (value (χ + ψ) z.toMul.val : DualNumber k).snd =
    (value χ z.toMul.val : DualNumber k).snd + (value ψ z.toMul.val : DualNumber k).snd
  rw [value_add, Units.val_mul, TrivSqZeroExt.snd_mul, Cameral.Wall.tangent_fst,
    Cameral.Wall.tangent_fst, one_smul, MulOpposite.op_one, one_smul, add_comm]

/-- The differentials of the characters, read through a lattice identification. -/
def toralMap {D : BasedDatum.{i,x,y}} (W : D.X ≃ₗ[ℤ] characterLattice T) :
    Additive (lieKernel T.toGrp k) →ₗ[k] ToralPoint D k where
  toFun z := (AddMonoidHom.mk' (fun χ => differential χ z)
    fun χ ψ => differential_add χ ψ z).toIntLinearMap.comp W.toLinearMap
  map_add' y z := LinearMap.ext fun χ => map_add (differential (W χ)) y z
  map_smul' c z := LinearMap.ext fun χ => map_smul (differential (W χ)) c z

theorem toralMap_apply {D : BasedDatum.{i,x,y}} (W : D.X ≃ₗ[ℤ] characterLattice T)
    (z : Additive (lieKernel T.toGrp k)) (χ : D.X) :
    toralMap W z χ = differential (W χ) z := rfl

end Toral

section ToralLevi

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} [IsAffineHom p.torus.X.hom]
  {D : BasedDatum.{i,x,y}} {S : Set D.I} (L : LeviCoordinates p D S)

theorem isToralTangent_toralMap (z : Additive (lieKernel p.torus.toGrp k)) :
    IsToralTangent z.toMul (L.coordinates (toralMap L.weight z)) := by
  intro χ
  obtain ⟨χ', rfl⟩ := L.weight.surjective χ
  rw [L.coordinates_apply]
  rfl

theorem toralMap_bijective : Function.Bijective (toralMap (k := k) L.weight) := by
  constructor
  · intro y z h
    have hy := isToralTangent_toralMap L y
    rw [h] at hy
    exact Additive.toMul.injective
      (IsToralTangent.eq_of_isSplitTorus p.isSplitTorus hy (isToralTangent_toralMap L z))
  · intro X
    obtain ⟨ξ, hξ⟩ := exists_isToralTangent p.isSplitTorus (L.coordinates X)
    refine ⟨Additive.ofMul ξ, LinearMap.ext fun χ => ?_⟩
    rw [toralMap_apply, ← L.coordinates_apply X χ, hξ]
    rfl

/-- Toral coordinates of the tangent space of the split torus. -/
def toralEquiv : Additive (lieKernel p.torus.toGrp k) ≃ₗ[k] ToralPoint D k :=
  LinearEquiv.ofBijective (toralMap L.weight) (toralMap_bijective L)

theorem isToralTangent_toralEquiv_symm (X : ToralPoint D k) :
    IsToralTangent ((toralEquiv L).symm X).toMul (L.coordinates X) := by
  have h := isToralTangent_toralMap L ((toralEquiv L).symm X)
  have he : toralMap L.weight ((toralEquiv L).symm X) = X := (toralEquiv L).apply_symm_apply X
  rwa [he] at h

end ToralLevi

/-! ### Weight decomposition -/

section Decomposition

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) [IsAffineHom p.torus.X.hom]
  {D : BasedDatum.{i,x,y}} {S : Set D.I} [Fintype S] (L : LeviCoordinates p D S)
  (v : S → Additive (lieKernel G k))

/-- A tangent vector of the torus plus a linear combination of the vectors `v`. -/
def combination :
    (Additive (lieKernel p.torus.toGrp k) × (S → k)) →ₗ[k] Additive (lieKernel G k) :=
  (Lie.targetMapLinear p.inclusion k).coprod (Fintype.linearCombination k v)

theorem combination_apply (ξ : Additive (lieKernel p.torus.toGrp k)) (z : S → k) :
    combination p v (ξ, z) = Lie.targetMapLinear p.inclusion k ξ + ∑ a, z a • v a := by
  rw [combination, LinearMap.coprod_apply, Fintype.linearCombination_apply]

theorem combination_injective (hv : ∀ a : S, v a ≠ 0)
    (hm : ∀ a : S, v a ∈ weightSpace p.inclusion (L.weight (D.datum.root a))) :
    Function.Injective (combination p v) := by
  classical
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨ξ, z⟩ h
  rw [combination_apply] at h
  let f : Option S → characterLattice p.torus := fun o =>
    o.elim 0 fun a => L.weight (D.datum.root a)
  have hne (a : S) : L.weight (D.datum.root a) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact D.datum.ne_zero a
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | c) hac
    · rfl
    · exact absurd hac.symm (hne c)
    · exact absurd hac (hne a)
    · exact congrArg some (Subtype.ext (D.datum.root.injective (L.weight.injective hac)))
  have hind := (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
    p.inclusion).submodule_iSupIndep.comp hf
  let u : Option S → Additive (lieKernel G k) := fun o =>
    o.elim (Lie.targetMapLinear p.inclusion k ξ) fun a => z a • v a
  have hu := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind Finset.univ u
    (by
      rintro (_ | a) -
      · exact Lie.targetMap_mem_weightSpace_zero p.inclusion ξ.toMul
      · exact Submodule.smul_mem _ _ (hm a))
    (by rw [Fintype.sum_option]; exact h)
  have h0 : Lie.targetMapLinear p.inclusion k ξ = 0 := hu none (Finset.mem_univ _)
  have hz (a : S) : z a = 0 := by
    have ha : z a • v a = 0 := hu (some a) (Finset.mem_univ _)
    exact (smul_eq_zero.mp ha).resolve_right (hv a)
  have hξ : ξ = 0 := Lie.targetMapLinear_injective p.inclusion k (h0.trans (map_zero _).symm)
  rw [hξ, show z = 0 from funext hz]
  rfl

include L in
theorem finrank_combination :
    Module.finrank k (Additive (lieKernel p.torus.toGrp k) × (S → k)) =
      Module.finrank k (Additive (lieKernel G k)) := by
  have : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    p.isRootDatum.finrank_lie_eq_torus_add_card p.isConnectedReductive p.isSplitTorus
      p.isMaximalTorus, Nat.card_congr L.index, Nat.card_eq_fintype_card]

/-- The decomposition of the Lie algebra into the toral part and the lines of
nonzero root vectors. -/
def decomposition (hv : ∀ a : S, v a ≠ 0)
    (hm : ∀ a : S, v a ∈ weightSpace p.inclusion (L.weight (D.datum.root a))) :
    (Additive (lieKernel p.torus.toGrp k) × (S → k)) ≃ₗ[k] Additive (lieKernel G k) :=
  haveI : Smooth G.X.hom := p.isConnectedReductive.smooth
  haveI : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
  LinearMap.linearEquivOfInjective (combination p v) (combination_injective p L v hv hm)
    (finrank_combination p L)

theorem decomposition_apply (hv : ∀ a : S, v a ≠ 0)
    (hm : ∀ a : S, v a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (x : Additive (lieKernel p.torus.toGrp k) × (S → k)) :
    decomposition p L v hv hm x = combination p v x := rfl

end Decomposition

/-! ### Expansions at one pinning -/

section Pinned

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

attribute [local instance] Facet.affineBaseChange Facet.rootsFinite

/-- Conjugation by a geometric point, as a linear equivalence. -/
def conjugateEquiv (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (g : GeometricLie.Points (SeparableClosure F) G) :
    Additive (lieKernel G (SeparableClosure F)) ≃ₗ[SeparableClosure F]
      Additive (lieKernel G (SeparableClosure F)) :=
  LinearEquiv.ofLinearMap (adjoint G (SeparableClosure F) g) (adjoint G (SeparableClosure F) g⁻¹)
    (by
      change adjoint G _ g * adjoint G _ g⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one])
    (by
      change adjoint G _ g⁻¹ * adjoint G _ g = 1
      rw [← map_mul, inv_mul_cancel, map_one])

/-- Root words with the prescribed simple roots give an expansion at one
pinning. -/
theorem exists_expansion (C : PinnedData R P) (w : Words R)
    (b : w.base ≃ C.p.base.support) (hidx : ∀ j, C.L.index (b j).val = j.val)
    (hw : ∀ a : R, D.datum.root a.val =
      reflectionWord ((w.word a).map fun j => j.val.val) (D.datum.root (w.start a).val.val))
    (h2 : R → (2 : SeparableClosure F) ≠ 0) :
    ∃ e : C.Expansion w, e.b = b := by
  let p := C.p.toSplitPinning
  let := p.isSplitTorus.isAffineHom
  have hweight (a : R) : C.L.weight (D.datum.root a) =
      ((w.word a).map fun j => C.p.toSplitPinning.rootDatum.reflection (b j).val).prod
        (C.p.toSplitPinning.rootDatum.root (b (w.start a)).val) := by
    have hl : ((w.word a).map fun j => ((b j).val : C.p.toSplitPinning.rootIndex)).map
        (fun j => (C.L.index j : D.I)) = (w.word a).map fun j => j.val.val := by
      rw [List.map_map]
      exact List.map_congr_left fun j _ => congrArg Subtype.val (hidx j)
    have hs : C.L.weight (D.datum.root (w.start a).val.val) =
        C.p.toSplitPinning.rootDatum.root (b (w.start a)).val := by
      rw [← C.L.root, hidx]
    rw [hw a, ← hl, weight_reflectionWord, hs, List.map_map]
    rfl
  have hmem (a : R) : C.vector w b a ∈
      weightSpace C.p.toSplitPinning.inclusion (C.L.weight (D.datum.root a)) := by
    rw [hweight a]
    exact simpleWord_mem_weightSpace C.m (h2 a) b (w.word a)
      (C.p.pinning.rootVector_mem (b (w.start a)))
  have hne (a : R) : C.vector w b a ≠ 0 := by
    intro h
    unfold PinnedData.vector at h
    apply C.p.pinning.rootVector_ne_zero (b (w.start a))
    have h' := congrArg (adjoint _ (SeparableClosure F)
      (((w.word a).map fun j => C.m.simpleLift (b j)).prod)⁻¹) h
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at h'
  let E := ((toralEquiv C.L).symm.prodCongr (LinearEquiv.refl _ (R → SeparableClosure F))).trans
    (decomposition p C.L (C.vector w b) hne hmem)
  have hE (X : ToralPoint D (SeparableClosure F)) (z : R → SeparableClosure F) :
      E (X, z) = Lie.targetMapLinear p.inclusion _ ((toralEquiv C.L).symm X) +
        ∑ a, z a • C.vector w b a := by
    change decomposition p C.L (C.vector w b) hne hmem ((toralEquiv C.L).symm X, z) = _
    rw [decomposition_apply, combination_apply]
  refine ⟨⟨b, hidx, hne, hmem,
    E.trans ((Lie.kernelBaseChangeLinearEquiv F (SeparableClosure F) C.G
      (SeparableClosure F)).trans (conjugateEquiv C.G C.g)),
    fun X => ⟨((toralEquiv C.L).symm X).toMul, isToralTangent_toralEquiv_symm C.L X, ?_⟩,
    fun z => ?_⟩, rfl⟩
  · change adjoint C.G _ C.g (Lie.kernelBaseChangeLinearEquiv F _ C.G _ (E (X, 0))) = _
    rw [hE]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  · change adjoint C.G _ C.g (Lie.kernelBaseChangeLinearEquiv F _ C.G _ (E (0, z))) = _
    rw [hE, map_zero, map_zero, zero_add, map_sum, map_sum]
    simp only [map_smul]

end Pinned

/-! ### Common words at both pinnings -/

attribute [local instance] Facet.affineBaseChange in
/-- One system of simple words gives Lie expansions at both initial pinnings,
with the simple roots matched by the given bijection. -/
theorem _root_.Langlands.Endoscopy.Weighted.Facet.pinnedExpansion :
    PinnedExpansionStatement.{i,x,y,r,u,v} := by
  intro D R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E bm N hp hN hm
  obtain ⟨w, b, hidx, hw⟩ := exists_words C.L
  have h2 (a : R) : (2 : k) ≠ 0 := two_ne_zero_of_good hp hN a.val
  obtain ⟨e, he⟩ := exists_expansion C w b hidx hw fun a => two_ne_zero_closure A (h2 a)
  have hidx' (j : w.base) : E.L.index ((b.trans bm) j).val = j.val :=
    (hm.index (b j)).symm.trans (hidx j)
  obtain ⟨e', he'⟩ := exists_expansion E w (b.trans bm) hidx' hw
    fun a => two_ne_zero_closure A' (h2 a)
  exact ⟨w, e, e', he'.trans (congrArg (fun c => Equiv.trans c bm) he.symm)⟩

end Langlands.Endoscopy.Weighted.Facet.InitialExpansion
