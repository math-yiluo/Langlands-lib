import Langlands.Endoscopy.Rigid.Global.QuadraticLattice
import Langlands.Endoscopy.Rigid.Global.OrdinaryDuality

/-! # Local and global cohomology of the quadratic norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois LocalDuality CocharacterData
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)

section Local

variable (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp)

/-- Local Tate–Nakayama with the target in the global lattice at the selected position. -/
def ordinaryLocalCoordinates : TorusH1 L M (baseChanged F L S) ≃
    (torusCoefficients K (𝟙 S)).LocalTor ((absoluteSystem ιF).dot v) :=
  (localOrdinaryTate S v hS).toEquiv.trans (Multiplicative.toAdd.trans
    (((completionPlusEquiv ιF v (𝟙 S) hS hS).trans
      (ordinaryPlusEquiv (baseChanged F L S) M (q := completionMap v (𝟙 S))
        (_root_.CategoryTheory.Functor.map_id _ _))).symm.toEquiv))

theorem ordinaryLocalCoordinates_one : ordinaryLocalCoordinates ιF v S hS 1 = 0 := by
  let e := (completionPlusEquiv ιF v (𝟙 S) hS hS).trans
    (ordinaryPlusEquiv (baseChanged F L S) M (q := completionMap v (𝟙 S))
      (_root_.CategoryTheory.Functor.map_id _ _))
  change e.symm (Multiplicative.toAdd (localOrdinaryTate S v hS 1)) = 0
  rw [map_one]
  exact e.symm.map_zero

theorem ordinaryLocalCoordinates_eq (a : TorusH1 L M (baseChanged F L S))
    (x : TorusPlusTor ιF (𝟙 S)) (ha : localOrdinaryTate S v hS a =
      Multiplicative.ofAdd (ordinaryLatticeLocalization S ιF v hS x)) :
    ordinaryLocalCoordinates ιF v S hS a = cocharacterLocalization ιF (torusCoefficients K (𝟙 S)) v x := by
  let e := (completionPlusEquiv ιF v (𝟙 S) hS hS).trans
    (ordinaryPlusEquiv (baseChanged F L S) M (q := completionMap v (𝟙 S))
      (_root_.CategoryTheory.Functor.map_id _ _))
  change e.symm (Multiplicative.toAdd (localOrdinaryTate S v hS a)) = _
  rw [ha]
  exact e.symm_apply_apply _

private theorem ordinary_surjective (N : OrdinaryTateMap ιF S) (a : TorusH1 F K S) :
    ∃ x, (N x).toMul = a := by
  obtain ⟨x, hx⟩ := N.surjective (Additive.ofMul a)
  exact ⟨x, congrArg Additive.toMul hx⟩

end Local

namespace QuadraticNormOne

variable {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]
  (hE : Module.finrank F E = 2) (τ : E →ₐ[F] AlgebraicClosure F)

local notation "T" => torus F E
local notation "C" => torusCoefficients (AlgebraicClosure F) (𝟙 (torus F E))
local notation "Y" => Ylat F (AlgebraicClosure F) (torus F E)
local notation "P₀" => absoluteSystem ιF
local notation "Tv" => baseChanged F (Completion v) (torus F E)

private theorem torsionFree : Module.IsTorsionFree ℤ Y :=
  RationalCocharacterLift.torsionFree_cocharacterLattice K
    (IsTorus.baseChange («K» := K) isTorus)

open Classical in
/-- The indicator of a nontrivial local class. -/
def localParity (a : TorusH1 L M Tv) : ZMod 2 := if a = 1 then 0 else 1

theorem localParity_eq (a : TorusH1 L M Tv) :
    localParity v a = (signLattice hE τ).torsionParity ((P₀).dot v)
      (ordinaryLocalCoordinates ιF v T isTorus a) := by
  have : Module.IsTorsionFree ℤ Y := torsionFree
  let e := ordinaryLocalCoordinates ιF v T isTorus
  let p := (signLattice hE τ).torsionParity ((P₀).dot v)
  have e1 : e 1 = 0 := ordinaryLocalCoordinates_one _ _ _ _
  change localParity v a = p (e a)
  unfold localParity
  split_ifs with ha
  · rw [ha, e1, map_zero]
  · have hn : p (e a) ≠ 0 := fun h => ha (e.injective
      ((signLattice hE τ).torsionParity_injective _ (h.trans (by rw [e1, map_zero]))))
    exact (show ∀ x : ZMod 2, x ≠ 0 → 1 = x by decide) _ hn

include hE in
theorem localParity_injective : Function.Injective (localParity (E := E) v) := by
  have : Module.IsTorsionFree ℤ Y := torsionFree
  let j : E →ₐ[F] K := IsAlgClosed.lift
  intro a b he
  rw [localParity_eq (admissibleEmbeddings F) v hE j, localParity_eq (admissibleEmbeddings F) v hE j]
    at he
  exact (ordinaryLocalCoordinates (admissibleEmbeddings F) v T isTorus).injective
    ((signLattice hE j).torsionParity_injective _ he)

include hE in
theorem local_trivial (hs : Nonempty (E →ₐ[F] L)) (a : TorusH1 L M Tv) : a = 1 := by
  have : Module.IsTorsionFree ℤ Y := torsionFree
  let j : E →ₐ[F] K := IsAlgClosed.lift
  let i := admissibleEmbeddings F
  apply (ordinaryLocalCoordinates i v T isTorus).injective
  rw [ordinaryLocalCoordinates_one]
  exact (signLattice hE j).torsion_zero ((not_negatesAt_iff hE j i v).mpr hs) _

include hE in
theorem localParity_bijective (hs : ¬Nonempty (E →ₐ[F] L)) :
    Function.Bijective (localParity (E := E) v) := by
  let j : E →ₐ[F] K := IsAlgClosed.lift
  let i := admissibleEmbeddings F
  have ha := not_not.mp (mt (not_negatesAt_iff hE j i v).mp hs)
  refine ⟨localParity_injective v hE, fun b => ?_⟩
  obtain ⟨x, hx⟩ := (signLattice hE j).torsionParity_surjective ha b
  obtain ⟨a, rfl⟩ := (ordinaryLocalCoordinates i v T isTorus).surjective x
  exact ⟨a, (localParity_eq i v hE j a).trans hx⟩

/-- The local parities of an ordinary global norm-one torus class. -/
def globalParity (x : TorusH1 F K T) (w : Place F) : ZMod 2 :=
  localParity w (ordinaryH1Localization T ιF w x)

/-- A finite set of nonzero entries, all at nonsplit places, with even cardinality. -/
def Allowed (F E : Type u) [Field F] [NumberField F] [Field E] [Algebra F E]
    (b : Place F → ZMod 2) : Prop :=
  (∀ w, Nonempty (E →ₐ[F] Completion w) → b w = 0) ∧
    ∃ S : Finset (Place F), (∀ w ∉ S, b w = 0) ∧ ∑ w ∈ S, b w = 0

variable {ιF} {B : Tower F} (hc : CanonicalClassStatement.{u}) (ht : TorusDualityStatement.{u})
  (hB : B.Admissible ιF)

include hc ht hB in
theorem parity_formula : ∃ N : OrdinaryTateMap ιF T, IsOrdinaryTate N ∧
    ∀ x, globalParity ιF (N x).toMul = (signLattice hE τ).parities P₀ x := by
  obtain ⟨N, hn, hl⟩ := ordinaryDuality T hc ht hB isTorus
  refine ⟨N, hn, fun x => funext fun w => ?_⟩
  exact (localParity_eq ιF w hE τ _).trans (congrArg
    ((signLattice hE τ).torsionParity ((P₀).dot w))
    (ordinaryLocalCoordinates_eq ιF w T isTorus _ x (hl w x)))

include hE hc ht hB in
theorem allowed_globalParity (x : TorusH1 F K T) : Allowed F E (globalParity ιF x) := by
  have : Module.IsTorsionFree ℤ Y := torsionFree
  let j : E →ₐ[F] K := IsAlgClosed.lift
  obtain ⟨N, _, hn⟩ := parity_formula hE j hc ht hB
  obtain ⟨z, hz⟩ := ordinary_surjective ιF T N x
  rw [← hz, hn]
  have h := (signLattice hE j).allowed_parities P₀ z
  unfold SignLattice.Allowed at h
  simp only [not_negatesAt_iff hE j ιF] at h
  exact h

include hE hc ht hB in
/-- The nonzero localizations identify the ordinary cohomology classes with the
finite even sets of nonsplit places. -/
theorem globalParity_iff (b : Place F → ZMod 2) :
    Allowed F E b ↔ ∃! x : TorusH1 F K T, globalParity ιF x = b := by
  have : Module.IsTorsionFree ℤ Y := torsionFree
  let j : E →ₐ[F] K := IsAlgClosed.lift
  let s := signLattice hE j
  obtain ⟨a, ha⟩ := exists_negatesAt hE j ιF hB
  obtain ⟨N, _, hn⟩ := parity_formula hE j hc ht hB
  have he : Allowed F E b ↔ SignLattice.Allowed P₀ C b := by
    unfold Allowed SignLattice.Allowed
    simp only [not_negatesAt_iff hE j ιF]
  rw [he]
  constructor
  · intro hb
    obtain ⟨x, hx, hu⟩ := s.existsUnique_parities P₀ ha b hb
    refine ⟨(N x).toMul, (hn x).trans hx, fun y hy => ?_⟩
    obtain ⟨z, hz'⟩ := ordinary_surjective ιF T N y
    rw [← hz'] at hy ⊢
    rw [hu z ((hn z).symm.trans hy)]
  · rintro ⟨x, rfl, _⟩
    exact he.mp (allowed_globalParity hE hc ht hB x)

include hE hc ht hB in
theorem globalParity_injective : Function.Injective (globalParity (E := E) ιF) := by
  intro x y he
  have hu := (globalParity_iff hE hc ht hB _).mp (allowed_globalParity hE hc ht hB y)
  exact hu.unique he rfl

include hE hc ht hB in
/-- The same existence and uniqueness criterion for a prescribed family of classes. -/
theorem localization_iff (c : ∀ w : Place F, TorusH1 (Completion w)
    (AlgebraicClosure (Completion w)) (baseChanged F (Completion w) T)) :
    Allowed F E (fun w => localParity w (c w)) ↔
      ∃! x : TorusH1 F K T, ∀ w, ordinaryH1Localization T ιF w x = c w := by
  rw [globalParity_iff hE hc ht hB]
  apply existsUnique_congr
  intro x
  exact ⟨fun h w => localParity_injective w hE (congrFun h w),
    fun h => funext fun w => congrArg (localParity w) (h w)⟩

end QuadraticNormOne

end Langlands.Endoscopy.Rigid.Global
