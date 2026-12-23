import Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReduction
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.GroupScheme.Reductive.RootDatumWeylLift
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.KernelCentralizerLie
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Rational.LeviFactorization
import Mathlib.LinearAlgebra.Reflection

/-! # Proof of the reduction of the endoscopic centralizer step -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Lattice

/-- The pairing of a character `χ` of `T'` with the image `ν ≫ f` of a cocharacter of `T` is the
pairing of the pulled-back character `f ≫ χ` with `ν`. -/
theorem latticePairing_comp_hom {k : Type u} [Field k]
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))} (f : T ⟶ T')
    (χ : characterLattice T') (ν : cocharacterLattice T) :
    latticePairing T' χ (ν ≫ f) = latticePairing T (f ≫ χ) ν := by
  rw [latticePairing_apply, latticePairing_apply, Category.assoc]

/-- `2 ^ n = 1` in `ℂˣ` only for `n = 0`. -/
theorem eq_zero_of_two_zpow_eq_one {n : ℤ} (h : Units.mk0 (2 : ℂ) two_ne_zero ^ n = 1) :
    n = 0 := by
  have ht := congrArg (fun v : ℂˣ => ‖(v : ℂ)‖) h
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa [Units.val_zpow_eq_zpow_val, norm_zpow] using ht

/-- Let `P` be a root pairing over `ℤ` on `X × Y`, `A : Y' → Y` additive and `d` an injective
homomorphism on `Hom(Y, ℂ^×)` that factors through restriction along `A`. Then a weight `χ`
pairing to zero with the image of `A` is zero. -/
theorem eq_zero_of_pairing_comp_eq_zero {I X Y Y' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Y'] (P : RootPairing I ℤ X Y) (A : Y' →+ Y) {M : Type*} [Group M]
    (d : (Multiplicative Y →* ℂˣ) →* M) (hd : Function.Injective d)
    (j : (Multiplicative Y' →* ℂˣ) →* M) (hj : ∀ t, d t = j (t.comp A.toMultiplicative))
    {χ : X} (hχ : ∀ y, P.toLinearMap χ (A y) = 0) : χ = 0 := by
  let z : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
  let s : Multiplicative Y →* ℂˣ :=
    { toFun := fun y => z ^ (P.toLinearMap χ (Multiplicative.toAdd y))
      map_one' := by simp
      map_mul' := by intro y y'; simp [zpow_add] }
  have hcomp : s.comp A.toMultiplicative = 1 := by
    ext y
    simp [s, hχ]
  have hs : s = 1 := hd (by rw [hj s, hcomp, map_one, map_one])
  apply P.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change P.toLinearMap χ y = P.toLinearMap 0 y
  rw [map_zero, LinearMap.zero_apply]
  apply eq_zero_of_two_zpow_eq_one
  have h := congrArg (fun t : Multiplicative Y →* ℂˣ => t (Multiplicative.ofAdd y)) hs
  simpa [s] using h

/-- A reflection of a root pairing over `ℤ` is not the identity. -/
theorem RootPairing.reflection_ne_one' {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing I ℤ X Y) (i : I) : P.reflection i ≠ 1 := by
  intro h
  have h1 : P.reflection i (P.root i) = P.root i := by rw [h]; rfl
  rw [RootPairing.reflection_apply_self] at h1
  have h2 := congrArg (fun x => P.toLinearMap x (P.coroot i)) h1
  simp only [map_neg, LinearMap.neg_apply, P.root_coroot_two] at h2
  omega

end Lattice

section Weyl

/-- If every reflection of a root pairing `P` on `M` is realized, through a map `φ` from the
characters of `T` to `M`, by a point normalizing `i : T ⟶ G`, then so is every element of the
Weyl group of `P`. -/
theorem exists_normalizingPoint_of_mem_weylGroup {S : Scheme.{u}} {T : CommGroupScheme S}
    {G : GroupScheme S} {i : T.toGrp ⟶ G} {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing J ℤ M N} (φ : characterLattice T → M)
    (hrefl : ∀ j, ∃ n θ, IsNormalizingPoint i n θ ∧
      ∀ χ, φ (characterAut θ χ) = P.reflection j (φ χ))
    {w : RootPairing.Aut P} (hw : w ∈ P.weylGroup) :
    ∃ n θ, IsNormalizingPoint i n θ ∧
      ∀ χ, φ (characterAut θ χ) = RootPairing.Equiv.weightHom P w (φ χ) := by
  induction hw using RootPairing.weylGroup.induction with
  | mem j =>
    obtain ⟨n, θ, hn, hθ⟩ := hrefl j
    refine ⟨n, θ, hn, fun χ => ?_⟩
    rw [hθ, RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
  | one =>
    refine ⟨1, Iso.refl T, IsNormalizingPoint.one, fun χ => ?_⟩
    rw [map_one, characterAut_apply, Iso.refl_inv, Category.id_comp]
    rfl
  | mul x y _ _ hx hy =>
    obtain ⟨n, θ, hn, hθ⟩ := hx
    obtain ⟨m, τ, hm, hτ⟩ := hy
    refine ⟨n * m, τ ≪≫ θ, hn.mul hm, fun χ => ?_⟩
    have h : characterAut (τ ≪≫ θ) χ = characterAut θ (characterAut τ χ) := by
      rw [characterAut_apply, characterAut_apply, characterAut_apply, Iso.trans_inv,
        Category.assoc]
    rw [h, hθ, hτ, map_mul, LinearEquiv.mul_apply]

end Weyl

section Matching

/-- Let `P` be a root pairing on `(X_H, Y_H)` with finitely many roots and `Q` one on `(X, Y)`,
linked by additive maps `φ : X → X_H` and `ψ : Y_H → Y` adjoint for the two pairings, such that
`φ` maps the roots of `Q` onto the roots of `P`. If the coroot of `Q` at `k` is the image under `ψ`
of the coroot of `P` at `j`, then the root of `P` at `j` is the image under `φ` of the root of `Q`
at `k`. -/
theorem root_eq_of_coroot {J IH XH YH X Y : Type*} [AddCommGroup XH] [AddCommGroup YH]
    [AddCommGroup X] [AddCommGroup Y] [Finite J]
    (P : RootPairing J ℤ XH YH) (Q : RootPairing IH ℤ X Y) (φ : X →+ XH) (ψ : YH →+ Y)
    (hadj : ∀ x ν, Q.toLinearMap x (ψ ν) = P.toLinearMap (φ x) ν)
    (hmaps : ∀ k, φ (Q.root k) ∈ Set.range P.root)
    (hsurj : ∀ z ∈ Set.range P.root, ∃ k, φ (Q.root k) = z)
    {j : J} {k : IH} (hc : Q.coroot k = ψ (P.coroot j)) : P.root j = φ (Q.root k) := by
  have : Module.IsReflexive ℤ XH := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv XH := .of_isTorsionFree ℤ XH
  have hyk : ∀ x, P.toLinearMap (φ x) (P.coroot j) = Q.toLinearMap x (Q.coroot k) := by
    intro x
    rw [hc, hadj]
  have h2 : P.coroot' j (φ (Q.root k)) = 2 := by
    change P.toLinearMap (φ (Q.root k)) (P.coroot j) = 2
    rw [hyk]
    exact Q.root_coroot_two k
  refine Module.eq_of_mapsTo_reflection_of_mem (f := P.coroot' j) (g := P.coroot' j)
    (Set.finite_range P.root) (P.root_coroot_two j) h2 (P.root_coroot_two j) h2
    (P.mapsTo_reflection_root j) ?_ (hmaps k)
  rintro - ⟨l, rfl⟩
  obtain ⟨m, hm⟩ := hsurj _ ⟨l, rfl⟩
  rw [← hm, Module.preReflection_apply]
  change φ (Q.root m) - P.toLinearMap (φ (Q.root m)) (P.coroot j) • φ (Q.root k) ∈ _
  rw [hyk, ← map_zsmul, ← map_sub]
  have hr : Q.root m - Q.toLinearMap (Q.root m) (Q.coroot k) • Q.root k =
      Q.root (Q.reflectionPerm k m) := by
    rw [Q.root_reflectionPerm, Q.reflection_apply]
    rfl
  rw [hr]
  exact hmaps _

/-- Counting: let `φ : X → X_H` be injective and map a family `r_Q : I ↪ X` into a finite family
`r_P : J ↪ X_H`. If some `I'` embeds into `I` and is equivalent to `J`, then every member of `r_P`
is the image of a member of `r_Q`. -/
theorem exists_eq_of_mem_range_of_card {I J I' X XH : Type*} [Finite I] [Finite J]
    (rQ : I ↪ X) (rP : J ↪ XH) (φ : X → XH) (hφ : Function.Injective φ)
    (hmaps : ∀ k, φ (rQ k) ∈ Set.range rP) (e : I' ↪ I) (eJ : I' ≃ J) :
    ∀ z ∈ Set.range rP, ∃ k, φ (rQ k) = z := by
  have hsub : Set.range (φ ∘ rQ) ⊆ Set.range rP := by
    rintro - ⟨k, rfl⟩
    exact hmaps k
  have hle : (Set.range rP).ncard ≤ (Set.range (φ ∘ rQ)).ncard := by
    rw [Set.ncard_range_of_injective rP.injective,
      Set.ncard_range_of_injective (hφ.comp rQ.injective), ← Nat.card_congr eJ]
    exact Nat.card_le_card_of_injective e e.injective
  have heq := Set.eq_of_subset_of_ncard_le hsub hle (Set.finite_range rP)
  intro z hz
  rw [← heq] at hz
  obtain ⟨k, hk⟩ := hz
  exact ⟨k, hk⟩

end Matching

section Fixed

/-- Let `t` be a base point of `T` whose image under `i : T ⟶ G` has its centralizer in `G(S)`
inside `i(T(S))`. If `n` normalizes `i` through an automorphism `θ` of `T` fixing `t`, then `θ`
is the identity (when the underlying morphism of `i` is a monomorphism). -/
theorem eq_refl_of_isNormalizingPoint_of_fixes {S : Scheme.{u}} {T : CommGroupScheme S}
    {G : GroupScheme S} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (t : Over.mk (𝟙 S) ⟶ T.X)
    (hcent : ∀ g : Over.mk (𝟙 S) ⟶ G.X, g * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * g →
      g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 S)))
    {n : Over.mk (𝟙 S) ⟶ G.X} {θ : T ≅ T} (hn : IsNormalizingPoint i n θ)
    (hfix : t ≫ (CommGroupScheme.groupHom θ.hom).hom.hom = t) : θ = Iso.refl T := by
  have hconj := hn.conj_comp (Over.mk (𝟙 S)) t
  rw [hfix, constantPoint_self] at hconj
  have hcomm : n * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * n := by
    calc n * (t ≫ i.hom.hom) = n * (t ≫ i.hom.hom) * n⁻¹ * n := (inv_mul_cancel_right _ _).symm
      _ = (t ≫ i.hom.hom) * n := by rw [hconj]
  have hmem := range_le_torusCentralizer i _ (hcent n hcomm)
  rw [mem_torusCentralizer_base_iff] at hmem
  exact hn.unique i (isNormalizingPoint_refl_iff.2 hmem)

/-- If the `K`-points of a torus `T` over a field `K` are separated by the values of characters,
an automorphism `θ` of `T` fixes a base point `t` as soon as `χ(θ⁻¹ t) = χ(t)` for all
characters `χ`. -/
theorem comp_groupHom_eq_of_characterValue {K : Type u} [Field K]
    {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (hsep : ∀ s s' : Lie.AffinePoints T.toGrp K,
      (∀ χ : characterLattice T, Lie.characterValue χ s = Lie.characterValue χ s') → s = s')
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X) (θ : T ≅ T)
    (h : ∀ χ : characterLattice T, Lie.characterValue (A := K) (θ.inv ≫ χ)
      (CartesianMonoidalCategory.toUnit _ ≫ t) =
        Lie.characterValue χ (CartesianMonoidalCategory.toUnit _ ≫ t)) :
    t ≫ (CommGroupScheme.groupHom θ.hom).hom.hom = t := by
  have h1 : (CartesianMonoidalCategory.toUnit _ ≫ t) ≫
      (CommGroupScheme.groupHom θ.inv).hom.hom = CartesianMonoidalCategory.toUnit _ ≫ t :=
    hsep _ _ fun χ => by rw [← Lie.characterValue_comp]; exact h χ
  have hu : CartesianMonoidalCategory.toUnit
      ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of K) K))) =
      (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom :=
    CartesianMonoidalCategory.toUnit_unique _ _
  rw [Category.assoc, hu, cancel_epi] at h1
  calc t ≫ (CommGroupScheme.groupHom θ.hom).hom.hom
      = (t ≫ (CommGroupScheme.groupHom θ.inv).hom.hom) ≫
          (CommGroupScheme.groupHom θ.hom).hom.hom := by rw [h1]
    _ = t := by
      rw [Category.assoc]
      change t ≫ (CommGroupScheme.groupHom (θ.inv ≫ θ.hom)).hom.hom = t
      rw [Iso.inv_hom_id]
      exact Category.comp_id t

/-- The automorphism of the character lattice induced by the identity of `T` is the identity. -/
theorem characterAut_refl {S : Scheme.{u}} (T : CommGroupScheme S) :
    characterAut (Iso.refl T) = 1 := by
  ext χ
  rw [characterAut_apply, Iso.refl_inv, Category.id_comp]
  rfl

/-- Let `i : T ⟶ G` be a monomorphism from a torus over a field `K` whose `K`-points are separated
by characters, `P` a root pairing on the character and cocharacter lattices whose reflections are
induced by points normalizing `i`, and `t ∈ T(K)` such that the centralizer of `i(t)` in `G(K)`
lies in `i(T(K))`. Then no root of `P` takes the value `1` at `t`. -/
theorem characterValue_root_ne_one {K : Type u} [Field K]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} {G : GroupScheme (Spec (CommRingCat.of K))}
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (hsep : ∀ s s' : Lie.AffinePoints T.toGrp K,
      (∀ χ : characterLattice T, Lie.characterValue χ s = Lie.characterValue χ s') → s = s')
    {J : Type*} (P : RootPairing J ℤ (characterLattice T) (cocharacterLattice T))
    (hP : ∀ a, ∃ n σ, IsNormalizingPoint i n σ ∧ characterAut σ = P.reflection a)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    (hcent : ∀ g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X,
      g * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * g →
      g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (a : J) :
    Lie.characterValue (A := K) (P.root a) (CartesianMonoidalCategory.toUnit _ ≫ t) ≠ 1 := by
  intro h1
  obtain ⟨n, σ, hn, hσ⟩ := hP a
  have hfix : t ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = t := by
    apply comp_groupHom_eq_of_characterValue hsep
    intro χ
    have hχ : σ.inv ≫ χ = χ + (-(P.coroot' a χ)) • P.root a := by
      rw [← characterAut_apply, hσ, RootPairing.reflection_apply, neg_smul, sub_eq_add_neg]
    rw [hχ, IndependentWeightProduct.characterValue_add, Lie.characterValue_zsmul, h1, one_zpow,
      mul_one]
  have hrefl := eq_refl_of_isNormalizingPoint_of_fixes i t hcent hn hfix
  apply RootPairing.reflection_ne_one' P a
  rw [← hσ, hrefl, characterAut_refl]

/-- The transfer of the Weyl argument along `f : T_H ⟶ T`. Let `i_H : T_H ⟶ H` and `i : T ⟶ G` be
monomorphisms over a field `K`, `P` a root datum of the split torus `T_H` with pairing
`latticePairing T_H` whose reflections pull back, along `f`, the actions of points normalizing
`i`; let `t ∈ T(K)` have its centralizer in `G(K)` inside `i(T(K))` and `t = f(δ)` with
`δ ∈ T_H(K)`. Assume that the pairing of `T` separates cocharacters and that `ν ↦ ν ∘ f` is
injective. If `g ∈ H(K)` normalizes `i_H` through `σ`, commutes with `i_H(δ)`, and `σ` acts on
characters as an element of the Weyl group of `P`, then `σ` is the identity. -/
theorem eq_refl_of_commute_of_weyl {K : Type u} [Field K]
    {TH T : CommGroupScheme (Spec (CommRingCat.of K))}
    {H G : GroupScheme (Spec (CommRingCat.of K))}
    (iH : TH.toGrp ⟶ H) [Mono iH.hom.hom.left] (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (fK : TH ⟶ T) {J : Type*} (P : RootDatum J (characterLattice TH) (cocharacterLattice TH))
    (hpairP : P.toLinearMap = latticePairing TH) (hTH : IsSplitTorus TH.toGrp)
    (hrefl : ∀ j, ∃ n θ, IsNormalizingPoint i n θ ∧
      ∀ χ, fK ≫ characterAut θ χ = P.reflection j (fK ≫ χ))
    (hsep : ∀ s s' : Lie.AffinePoints T.toGrp K,
      (∀ χ : characterLattice T, Lie.characterValue χ s = Lie.characterValue χ s') → s = s')
    (hpair : ∀ ν ν' : cocharacterLattice T,
      (∀ χ, latticePairing T χ ν = latticePairing T χ ν') → ν = ν')
    (hinj : ∀ ν ν' : cocharacterLattice TH, ν ≫ fK = ν' ≫ fK → ν = ν')
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    (hcent : ∀ g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X,
      g * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * g →
      g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (δ : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ TH.X)
    (hδ : δ ≫ (CommGroupScheme.groupHom fK).hom.hom = t)
    {g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X} {σ : TH ≅ TH}
    (hg : IsNormalizingPoint iH g σ)
    (hcomm : g * (δ ≫ iH.hom.hom) = (δ ≫ iH.hom.hom) * g)
    (hW : ∃ w ∈ P.weylGroup, ∀ χ, RootPairing.Equiv.weightHom P w χ = σ.inv ≫ χ) :
    σ = Iso.refl TH := by
  -- `σ` fixes `δ`
  have hfixδ : δ ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = δ := by
    have hconj := hg.conj_comp (Over.mk (𝟙 _)) δ
    rw [constantPoint_self] at hconj
    have h2 : (δ ≫ (CommGroupScheme.groupHom σ.hom).hom.hom) ≫ iH.hom.hom =
        δ ≫ iH.hom.hom := by
      rw [← hconj, hcomm, mul_inv_cancel_right]
    have h3 := congrArg (fun f => f.left) h2
    apply Over.OverMorphism.ext
    apply (cancel_mono iH.hom.hom.left).1
    simpa only [Over.comp_left, Category.assoc] using h3
  have hfixδ' : δ ≫ (CommGroupScheme.groupHom σ.inv).hom.hom = δ := by
    conv_lhs => rw [← hfixδ]
    rw [Category.assoc]
    change δ ≫ (CommGroupScheme.groupHom (σ.hom ≫ σ.inv)).hom.hom = δ
    rw [Iso.hom_inv_id]
    exact Category.comp_id δ
  -- a point normalizing `i` through `θ` with `f^* θ^* = σ^* f^*`
  obtain ⟨w, hw, hwσ⟩ := hW
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_of_mem_weylGroup (fun χ => fK ≫ χ) hrefl hw
  have hθσ : ∀ χ, fK ≫ θ.inv ≫ χ = σ.inv ≫ fK ≫ χ := fun χ => (hθ χ).trans (hwσ _)
  -- `θ` fixes `t = f(δ)`, hence is the identity
  have hfixt : t ≫ (CommGroupScheme.groupHom θ.hom).hom.hom = t := by
    apply comp_groupHom_eq_of_characterValue hsep
    intro χ
    rw [← hδ, ← Category.assoc, ← Lie.characterValue_comp fK (θ.inv ≫ χ),
      ← Lie.characterValue_comp fK χ, hθσ, Lie.characterValue_comp σ.inv (fK ≫ χ),
      Category.assoc, hfixδ']
  have hθrefl := eq_refl_of_isNormalizingPoint_of_fixes i t hcent hn hfixt
  have hσχ : ∀ χ : characterLattice T, σ.inv ≫ fK ≫ χ = fK ≫ χ := by
    intro χ
    rw [← hθσ, hθrefl, Iso.refl_inv, Category.id_comp]
  -- so `σ` acts trivially on cocharacters
  have hν : ∀ ν : cocharacterLattice TH, ν ≫ σ.inv = ν := by
    intro ν
    apply hinj
    apply hpair
    intro χ
    rw [latticePairing_comp_hom fK χ (ν ≫ σ.inv), latticePairing_comp_hom σ.inv (fK ≫ χ) ν,
      hσχ, ← latticePairing_comp_hom fK χ ν]
  apply eq_refl_of_comp_hom_eq hpairP hTH
  intro ν
  have h := hν (ν ≫ σ.hom)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h.symm

end Fixed

section Reduction

/-- Pulling characters back along a map `φ` adjoint to a map `ψ` on cocharacters carries the
reflection in a root `α` to the reflection in a root `β = φ(α)` with `α^∨ = ψ(β^∨)`. -/
theorem map_reflection_of_adjoint {I J X Y XH YH : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup XH] [AddCommGroup YH] (R : RootPairing I ℤ X Y)
    (P : RootPairing J ℤ XH YH) (φ : X →+ XH) (ψ : YH →+ Y)
    (hadj : ∀ x ν, R.toLinearMap x (ψ ν) = P.toLinearMap (φ x) ν) {a : I} {j : J}
    (hroot : P.root j = φ (R.root a)) (hcoroot : R.coroot a = ψ (P.coroot j)) (χ : X) :
    φ (R.reflection a χ) = P.reflection j (φ χ) := by
  simp only [RootPairing.reflection_apply, RootPairing.coroot', LinearMap.flip_apply, map_sub,
    map_zsmul]
  rw [hroot, hcoroot, hadj]

/-- The reduction over the separably closed field `K`. Let `i : T → G` and `i_H : T_H → H` be
tori, `i_H` a split maximal torus of the connected reductive `H`, and `f : T_H → T` a
homomorphism. Let `R` be a root pairing of `T` whose reflections come from normalizing points of
`i`, `Q` a subpairing of `R` whose roots pull back along `f` to roots of `H`, and `P` a root datum
of `i_H` whose coroots match those of `Q` under `f`. If pulling back along `f` is injective on
characters and on cocharacters, the centralizer of `t = f(δ)` in `G(K)` lies in `T(K)`, and
an element `g ∈ H(K)` commutes with `δ`, then `g ∈ T_H(K)`. -/
theorem mem_range_of_commute_of_regular {K : Type u} [Field K] [IsSepClosed K]
    {TH T : CommGroupScheme (Spec (CommRingCat.of K))}
    {H G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (hA : RegularCentralizerNormalizerStatement.{u})
    (hH : IsConnectedReductive H) (iH : TH.toGrp ⟶ H) (hiH : IsMaximalTorus iH)
    (hTH : IsSplitTorus TH.toGrp) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (fK : TH ⟶ T)
    {I : Type*} (R : RootPairing I ℤ (characterLattice T) (cocharacterLattice T))
    (hR1 : R.toLinearMap = latticePairing T)
    (hRrefl : ∀ a, ∃ n σ, IsNormalizingPoint i n σ ∧ characterAut σ = R.reflection a)
    {IQ : Type*} [Finite IQ] (Q : RootPairing IQ ℤ (characterLattice T) (cocharacterLattice T))
    (hQ1 : Q.toLinearMap = R.toLinearMap)
    (hQ : ∀ k, ∃ a, Q.root k = R.root a ∧ Q.coroot k = R.coroot a)
    (hQroots : ∀ k, fK ≫ Q.root k ∈ roots iH)
    {J : Type u} [Finite J] (P : RootDatum J (characterLattice TH) (cocharacterLattice TH))
    (hP : IsRootDatumOf iH P) {I' : Type*} (e : I' ↪ IQ) (eJ : I' ≃ J)
    (hcor : ∀ x, Q.coroot (e x) = P.coroot (eJ x) ≫ fK)
    (hker : ∀ χ : characterLattice T, fK ≫ χ = 0 → χ = 0)
    (hinj : ∀ ν ν' : cocharacterLattice TH, ν ≫ fK = ν' ≫ fK → ν = ν')
    (hsep : ∀ s s' : Lie.AffinePoints T.toGrp K,
      (∀ χ : characterLattice T, Lie.characterValue χ s = Lie.characterValue χ s') → s = s')
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.X)
    (hcent : ∀ g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X,
      g * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * g →
      g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (δ : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ TH.X)
    (hδ : δ ≫ (CommGroupScheme.groupHom fK).hom.hom = t)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X)
    (hg : g * (δ ≫ iH.hom.hom) = (δ ≫ iH.hom.hom) * g) :
    g ∈ (SubgroupFunctor.range iH).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
  have : IsClosedImmersion iH.hom.hom.left := hiH.2.1
  let φ : characterLattice T →+ characterLattice TH := characterLattice.precompose fK
  let ψ : cocharacterLattice TH →+ cocharacterLattice T := Preadditive.rightComp _ fK
  have hadjR : ∀ x ν, R.toLinearMap x (ψ ν) = P.toLinearMap (φ x) ν := by
    intro x ν
    rw [hR1, hP.1]
    exact latticePairing_comp_hom fK x ν
  have hadjQ : ∀ x ν, Q.toLinearMap x (ψ ν) = P.toLinearMap (φ x) ν := by
    intro x ν
    rw [hQ1]
    exact hadjR x ν
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr hker
  have hmaps : ∀ k, φ (Q.root k) ∈ Set.range P.root := fun k => by
    rw [hP.2.1]
    exact hQroots k
  have hsurj := exists_eq_of_mem_range_of_card Q.root P.root φ hφ hmaps e eJ
  have hcorJ : ∀ j, Q.coroot (e (eJ.symm j)) = ψ (P.coroot j) := fun j => by
    rw [hcor, Equiv.apply_symm_apply]
    rfl
  have hmatch : ∀ j, P.root j = φ (Q.root (e (eJ.symm j))) := fun j =>
    root_eq_of_coroot P Q φ ψ hadjQ hmaps hsurj (hcorJ j)
  -- the roots of `T_H` do not take the value `1` at `δ`
  have hreg : ∀ α ∈ roots iH, Lie.characterValue (A := K) α
      (CartesianMonoidalCategory.toUnit _ ≫ δ) ≠ 1 := by
    intro α hα
    rw [← hP.2.1] at hα
    obtain ⟨j, rfl⟩ := hα
    obtain ⟨a, ha, -⟩ := hQ (e (eJ.symm j))
    rw [hmatch j]
    change Lie.characterValue (fK ≫ Q.root _) _ ≠ 1
    rw [ha, Lie.characterValue_comp, Category.assoc, hδ]
    exact characterValue_root_ne_one i hsep R hRrefl t hcent a
  have hnorm : ∃ σ, IsNormalizingPoint iH g σ := hA K H hH TH iH hiH δ hreg g hg
  obtain ⟨σ, hσ⟩ := hnorm
  -- `σ` lies in the Weyl group of `P`
  have hW : ∃ w ∈ P.weylGroup, ∀ χ, RootPairing.Equiv.weightHom P w χ = σ.inv ≫ χ := by
    let n : normalizerPoints iH := ⟨g, ⟨σ, hσ⟩⟩
    have hn : IsNormalizingPoint iH (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X) σ := hσ
    have hmem : weylAction iH n ∈ weylImage iH := ⟨n, rfl⟩
    rw [(Langlands.GroupScheme.weylGroup K H hH TH hTH iH hiH J P hP).1] at hmem
    obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.mp hmem
    refine ⟨w, hw, fun χ => ?_⟩
    rw [hwe]
    exact weylAction_eq iH hn χ
  -- the reflections of `P` come from normalizing points of `i`
  have hrefl : ∀ j, ∃ n θ, IsNormalizingPoint i n θ ∧
      ∀ χ, fK ≫ characterAut θ χ = P.reflection j (fK ≫ χ) := by
    intro j
    obtain ⟨a, ha, hca⟩ := hQ (e (eJ.symm j))
    obtain ⟨n, θ, hn, hθ⟩ := hRrefl a
    refine ⟨n, θ, hn, fun χ => ?_⟩
    rw [hθ]
    exact map_reflection_of_adjoint R P φ ψ hadjR (by rw [hmatch j, ha])
      (by rw [← hca, hcorJ j]) χ
  have hpair : ∀ ν ν' : cocharacterLattice T,
      (∀ χ, latticePairing T χ ν = latticePairing T χ ν') → ν = ν' := by
    intro ν ν' h
    apply (LinearMap.IsPerfPair.bijective_right R.toLinearMap).injective
    ext χ
    simp only [LinearMap.flip_apply, hR1]
    exact h χ
  have hσr : σ = Iso.refl TH :=
    eq_refl_of_commute_of_weyl iH i fK P hP.1 hTH hrefl hsep hpair hinj t hcent δ hδ hσ hg hW
  subst hσr
  have hcen : g ∈ centralizerPoints iH := hσ
  rw [← torusCentralizer_carrier_base, maximalTorusCentralizer K H hH TH iH hiH] at hcen
  exact hcen

end Reduction

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A `K`-point `g` of `G` lies in the image of `T(K)` exactly when the corresponding `K`-point
of `G_K` lies in the image of `T_K`. -/
theorem mem_range_iff_basePoints {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (g : affinePoints G (CommAlgCat.of F K)) :
    g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range ↔
      (basePoints F K G).symm g ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
  rw [SubgroupFunctor.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(basePoints F K T.toGrp).symm p, ?_⟩
    apply (basePoints F K G).injective
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨basePoints F K T.toGrp y, ?_⟩
    rw [← basePoints_comp_baseChange, hy, MulEquiv.apply_symm_apply]

/-- A `K`-point `g` of `G` commutes with the image of `p ∈ T(K)` exactly when the
corresponding `K`-points of `G_K` commute. -/
theorem commute_iff_basePoints {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (p : affinePoints T.toGrp (CommAlgCat.of F K)) (g : affinePoints G (CommAlgCat.of F K)) :
    g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p =
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * g ↔
      (basePoints F K G).symm g * ((basePoints F K T.toGrp).symm p ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
        ((basePoints F K T.toGrp).symm p ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) *
          (basePoints F K G).symm g := by
  have h : (basePoints F K T.toGrp).symm p ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom =
        (basePoints F K G).symm (affinePointsTarget T.toGrp i (CommAlgCat.of F K) p) := by
    apply (basePoints F K G).injective
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rw [h, ← map_mul, ← map_mul, (basePoints F K G).symm.injective.eq_iff]

/-- Extension of coefficients from `F` to `K` commutes with the maps on points. -/
theorem affinePointsTarget_galoisExtend {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (y : affinePoints G (CommAlgCat.of F F)) :
    affinePointsTarget G f (CommAlgCat.of F K) (GaloisPoint.extend F K G y) =
      GaloisPoint.extend F K H (affinePointsTarget G f (CommAlgCat.of F F) y) :=
  (DFunLike.congr_fun
    (affinePointsTarget_naturality G f (CommAlgCat.ofHom (Algebra.ofId F K))) y).symm

end Points

section Transported

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L G H}

open Multiplicative in
/-- The homomorphisms `Y → ℂˣ` separate the points of the coweight lattice `Y` of a root
pairing over `ℤ`. -/
theorem characters_separate_lattice
    {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing I ℤ X Y)
    {a b : Y} (h : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd a) = t (ofAdd b)) :
    a = b := by
  apply P.flip.toPerfPair.injective
  apply LinearMap.ext
  intro x
  change P.toLinearMap x a = P.toLinearMap x b
  let z : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let t : Multiplicative Y →* ℂˣ :=
    { toFun := fun y => z ^ (P.toLinearMap x (toAdd y))
      map_one' := by simp
      map_mul' := by intro y y'; simp [zpow_add] }
  have ht := congrArg (fun v : ℂˣ => ‖(v : ℂ)‖) (h t)
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa [t, z, Units.val_zpow_eq_zpow_val, norm_zpow] using ht

open Multiplicative in
/-- For admissible choices, the transport `A : X_*(T̄_H) → X_*(T_K)` of cocharacters along a
conjugating isomorphism `e` and the embedding `T_H → T` is injective, and it carries every
coroot of the pinning of `H` to a coroot of the roots of `T` coming from `H`. -/
theorem transported_coroots
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    ∃ (h : affinePoints H (CommAlgCat.of F K))
      (e : dH.toSplitPinning.torus ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH),
      IsConjugatingIso dH c.inclusionH h e ∧
      Function.Injective (cocharacterTransport dH e c.embedding) ∧
      ∃ f : dH.rootIndex ↪ ↥(rootFinsetFrom K c.inclusion c.inclusionH c.embedding),
        ∀ i, c.rootDatumH.coroot (f i) =
          cocharacterTransport dH e c.embedding (dH.toSplitPinning.rootDatum.coroot i) := by
  obtain ⟨h, e, he, hj⟩ := hc.dualTorus_eq
  obtain ⟨xH, hsp⟩ := hd.dualH
  have hp := hsp.1
  obtain ⟨-, -, -, -, -, -, ⟨-, hs, -⟩, -⟩ := hc.deltaIIITwo
  let A := cocharacterTransport dH e c.embedding
  have sur : ∀ t : PinnedDualTorus dH, ∃ s : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ,
      s.comp A.toMultiplicative = t := by
    intro t
    have ht := hs.centralizer_le (jH t) (hp.torus_mem t) (by
      intro s
      rw [hj s, ← map_mul, ← map_mul]
      exact congrArg jH (mul_comm t _))
    obtain ⟨s, hst⟩ := ht
    exact ⟨s, hp.injective ((hj s).symm.trans hst)⟩
  have inj : Function.Injective A := by
    intro a b hEq
    apply characters_separate_lattice dH.toSplitPinning.rootDatum
    intro t
    obtain ⟨s, rfl⟩ := sur t
    change s (ofAdd (A a)) = s (ofAdd (A b))
    rw [hEq]
  have lift : ∀ i, ∃ j, c.rootDatumH.coroot j = A (dH.toSplitPinning.rootDatum.coroot i) := by
    intro i
    let y := dH.toSplitPinning.rootDatum.coroot i
    have hy : y ≠ 0 := dH.toSplitPinning.rootDatum.flip.ne_zero i
    have hv : A y ≠ 0 := fun h0 => hy (inj (h0.trans (map_zero A).symm))
    obtain ⟨u, hu, hm, huact⟩ := (hp.roots_eq y hy).mpr ⟨i, rfl⟩
    apply (hs.roots_eq (A y) hv).mp
    refine ⟨u, hu, hm, ?_⟩
    intro t r
    rw [hj t]
    exact huact (t.comp A.toMultiplicative) r
  choose f hf using lift
  refine ⟨h, e, he, inj, ⟨f, ?_⟩, hf⟩
  intro i j hEq
  apply dH.toSplitPinning.rootDatum.coroot.injective
  apply inj
  rw [← hf i, ← hf j, hEq]

/-- For admissible choices, a character `χ` of `T_K` whose pullback to `T_{H,K}` is trivial is
trivial: the embedding of `T̂` in `Ĝ` is injective and factors through the transport of
cocharacters. -/
theorem eq_zero_of_embedding_comp_eq_zero
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))
    (hχ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ χ = 0) :
    χ = 0 := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hs, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨-, e, -, hj⟩ := hc.dualTorus_eq
  refine eq_zero_of_pairing_comp_eq_zero c.rootDatum (cocharacterTransport dH e c.embedding)
    c.dualTorus hs.injective jH hj (fun y => ?_)
  rw [hc.rootDatum.1]
  change latticePairing _ χ (y ≫ e.hom ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) = 0
  rw [← Category.assoc, latticePairing_comp_hom, hχ, map_zero, LinearMap.zero_apply]

end Transported

/-- The base change of an affine group scheme is affine. -/
local instance baseChangeIsAffineHom {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- `RegularCentralizerNormalizerStatement`, `ConjugatingIsoMaximalTorusStatement` and
`ConjugatingIsoRootsStatement` imply `EndoscopicCentralizerLeTorusStatement`. -/
theorem endoscopicCentralizerReduction : EndoscopicCentralizerReductionStatement.{u} := by
  intro hA hM hR F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH hd γH γG c hreg hc g hg
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := hd.reductive
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨hH, eH, he, hinjA, f, hf⟩ := transported_coroots hd hc
  have hiH : IsMaximalTorus c.inclusionH := hM F K H hHr dH c.torusH c.inclusionH hH eH he
  have hiHK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) :=
    (maximalTorusBaseChange F K H c.torusH c.inclusionH hiH.1 hiH.2.1).1 hiH
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom.left := hiGK.2.1
  have hHK := hHr.baseChange_fieldPoint (algebraBaseMap F K)
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiH.1
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hHK _ hTHK _ hiHK
  obtain ⟨fH, hfH⟩ := hR F K H hHr dH c.torusH c.inclusionH hiH hH eH he J P hP
  -- the points `δ_H` and `γ_T` over `K`
  have hδ : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) := by
    apply (basePoints F K c.torus.toGrp).injective
    change basePoints F K c.torus.toGrp
      ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom c.embedding)).hom.hom) = _
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      affinePointsTarget_galoisExtend]
    rfl
  -- the centralizer of `γ_T` in `G(K)` lies in `T(K)`
  have hcentG : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) =
        ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h0 := choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd
      γH γG c hreg hc
    have h1 := (commute_iff_basePoints c.inclusion (GaloisPoint.extend F K _ c.image)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints c.inclusion (basePoints F K G x)).mp (h0 _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  -- `g` commutes with `δ_H` over `K`
  have hgK := (commute_iff_basePoints c.inclusionH (GaloisPoint.extend F K _ c.point) g).mp
    (by rw [affinePointsTarget_galoisExtend, hc.point]; exact hg)
  -- the roots of `T` coming from `H` pull back to roots of `T_H`
  have hQroots : ∀ k, (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫
      c.rootDatumH.root k ∈ roots ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) := by
    intro k
    have hk : c.rootDatumH.root k ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
      rw [← Finset.mem_coe, ← hc.rootsH]
      exact ⟨k, rfl⟩
    classical
    unfold rootFinsetFrom at hk
    exact (Finset.mem_filter.mp hk).2
  -- the coroots of `T` coming from `H` are the transported coroots of `P`
  have hcor : ∀ x, c.rootDatumH.coroot (f x) = P.coroot (fH x) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding := by
    intro x
    rw [hf x, ← (hfH x).2, Category.assoc]
    rfl
  -- composition with the embedding is injective on cocharacters
  have hinj : ∀ ν ν' : cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH),
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding → ν = ν' := by
    intro ν ν' h
    have h1 : cocharacterTransport dH eH c.embedding (ν ≫ eH.inv) =
        cocharacterTransport dH eH c.embedding (ν' ≫ eH.inv) := by
      change (ν ≫ eH.inv) ≫ eH.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        (ν' ≫ eH.inv) ≫ eH.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact h
    exact (cancel_mono eH.inv).mp (hinjA h1)
  refine (mem_range_iff_basePoints c.inclusionH g).mpr ?_
  exact mem_range_of_commute_of_regular hA hHK _ hiHK hTHK _
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) c.rootDatum
    hc.rootDatum.1 hc.rootDatum.2.2 c.rootDatumH hc.rootSubpairing.pairing
    hc.rootSubpairing.root hQroots P hP f fH hcor (eq_zero_of_embedding_comp_eq_zero hc) hinj
    (fun s s' h => EquivariantCharacterValueDescent.eq_of_characterValue_eq hTK h)
    _ hcentG _ hδ _ hgK

end Langlands.Endoscopy.TransferFactor
