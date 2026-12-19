import Langlands.Endoscopy.Weighted.CoverArrangementInputs
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The Euclidean realization of the cover from the torus of `R_sc`

Waldspurger §4.4, p. 146. Given a split torus `S` of `R_sc` with the properties of
`CoverLeviTorusStatement` and its map `τ : S → A_R`, the real cocharacters of `S` embed into the
Euclidean space `E` of the realization of `D` through `τ` and the inclusion `A_R → A₀`. The image
is a subspace of `E` realizing the relative roots of `S` in `L_sc`, padded by an orthonormal
basis of its orthogonal complement, and `S` itself serves as the torus `A_{R_sc}`. The inner
product on the cocharacters of `S` is then by construction the one induced from `E` through `τ`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

namespace CoverRealization

section RootSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite set of unit vectors, closed under negation, any two of which are orthogonal or
equal up to sign, is a root set. -/
theorem isRootSet_of_unit_signed {P : Finset E} (hunit : ∀ α ∈ P, ⟪α, α⟫ = 1)
    (hneg : ∀ α ∈ P, -α ∈ P) (hpair : ∀ α ∈ P, ∀ β ∈ P, ⟪β, α⟫ = 0 ∨ β = α ∨ β = -α) :
    IsRootSet P := by
  refine ⟨fun h0 => by simpa using hunit 0 h0, fun α hα β hβ => ?_, fun α hα β hβ => ?_⟩
  · rcases hpair α hα β hβ with h | rfl | rfl
    · simpa [h] using hβ
    · rw [hunit β hα]
      convert hneg β hα using 1
      module
    · rw [inner_neg_left, hunit α hα]
      convert hα using 1
      module
  · rcases hpair α hα β hβ with h | rfl | rfl
    · exact ⟨0, by simp [h]⟩
    · exact ⟨2, by rw [hunit β hα]; norm_num⟩
    · exact ⟨-2, by rw [inner_neg_left, hunit α hα]; norm_num⟩

/-- The vectors `±b j` of an orthonormal family form a root set. -/
theorem isRootSet_signed [DecidableEq E] {J : Type*} [Fintype J] {b : J → E}
    (hb : Orthonormal ℝ b) :
    IsRootSet (Finset.univ.image b ∪ Finset.univ.image fun j => -b j) := by
  have hmem : ∀ x, x ∈ (Finset.univ.image b ∪ Finset.univ.image fun j => -b j) ↔
      ∃ j, x = b j ∨ x = -b j := by
    intro x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
    · rintro ⟨j, rfl | rfl⟩
      exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
  have hunit : ∀ j, ⟪b j, b j⟫ = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, hb.1 j]
    norm_num
  apply isRootSet_of_unit_signed
  · intro α hα
    obtain ⟨j, rfl | rfl⟩ := (hmem α).1 hα
    · exact hunit j
    · rw [inner_neg_neg, hunit j]
  · intro α hα
    obtain ⟨j, rfl | rfl⟩ := (hmem α).1 hα
    · exact (hmem _).2 ⟨j, Or.inr rfl⟩
    · exact (hmem _).2 ⟨j, Or.inl (neg_neg _)⟩
  · intro α hα β hβ
    obtain ⟨j, hα'⟩ := (hmem α).1 hα
    obtain ⟨l, hβ'⟩ := (hmem β).1 hβ
    by_cases hjl : l = j
    · subst hjl
      rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr (neg_neg _).symm)
      · exact Or.inr (Or.inl rfl)
    · left
      have h0 : ⟪b l, b j⟫ = 0 := hb.2 hjl
      rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
        simp [inner_neg_left, inner_neg_right, h0]

end RootSets

section Realization

variable {k : Type u} [Field k] {A : CommGroupScheme (Spec (CommRingCat.of k))}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two real-linear maps on `ℝ ⊗ X_*(A)` agreeing on the cocharacters `1 ⊗ ν` are equal. -/
theorem realCocharacter_linearMap_ext {N : Type*} [AddCommGroup N] [Module ℝ N]
    {f g : V A →ₗ[ℝ] N} (h : ∀ ν : cocharacterLattice A, f (1 ⊗ₜ ν) = g (1 ⊗ₜ ν)) :
    f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r ν
  have e : (r ⊗ₜ[ℤ] ν : V A) = r • ((1 : ℝ) ⊗ₜ[ℤ] ν) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h]

variable (emb : V A →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] in
/-- Inner products with `emb(V)` are determined by their values at the cocharacters. -/
theorem inner_eq_of_inner_tmul {x y : E}
    (h : ∀ ν : cocharacterLattice A, ⟪x, emb (1 ⊗ₜ ν)⟫ = ⟪y, emb (1 ⊗ₜ ν)⟫) (v : V A) :
    ⟪x, emb v⟫ = ⟪y, emb v⟫ := by
  have := realCocharacter_linearMap_ext (f := (innerₛₗ ℝ x).comp emb)
    (g := (innerₛₗ ℝ y).comp emb) fun ν => by simpa using h ν
  simpa using LinearMap.congr_fun this v

omit [FiniteDimensional ℝ E] in
/-- Two vectors of `emb(V)` with the same inner products with the cocharacters are equal. -/
theorem eq_of_inner_tmul {x y : E} (hx : x ∈ LinearMap.range emb) (hy : y ∈ LinearMap.range emb)
    (h : ∀ ν : cocharacterLattice A, ⟪x, emb (1 ⊗ₜ ν)⟫ = ⟪y, emb (1 ⊗ₜ ν)⟫) : x = y := by
  obtain ⟨w, hw⟩ := (LinearMap.range emb).sub_mem hx hy
  have h1 : ⟪x - y, emb w⟫ = 0 := by
    rw [inner_sub_left, inner_eq_of_inner_tmul emb h w, sub_self]
  rw [hw] at h1
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h1)

variable (hemb : Function.Injective emb)

/-- The vector of `emb(V)` representing evaluation at the character `χ`. -/
def charVector (χ : characterLattice A) : E :=
  ((InnerProductSpace.toDual ℝ (LinearMap.range emb)).symm
    (LinearMap.toContinuousLinearMap
      ((eval A χ).comp (LinearEquiv.ofInjective emb hemb).symm.toLinearMap)) : E)

theorem charVector_mem (χ : characterLattice A) : charVector emb hemb χ ∈ LinearMap.range emb :=
  Submodule.coe_mem _

theorem inner_charVector (χ : characterLattice A) (v : V A) :
    ⟪charVector emb hemb χ, emb v⟫ = eval A χ v := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := LinearMap.range emb)
    (x := LinearEquiv.ofInjective emb hemb v)
    (y := LinearMap.toContinuousLinearMap
      ((eval A χ).comp (LinearEquiv.ofInjective emb hemb).symm.toLinearMap))
  rw [Submodule.coe_inner] at h
  unfold charVector
  simpa using h

theorem eq_charVector {x : E} (hx : x ∈ LinearMap.range emb) {χ : characterLattice A}
    (h : ∀ ν, ⟪x, emb (1 ⊗ₜ ν)⟫ = (latticePairing A χ ν : ℝ)) : x = charVector emb hemb χ :=
  eq_of_inner_tmul emb hx (charVector_mem emb hemb χ) fun ν => by
    rw [h, inner_charVector, eval_tmul, one_mul]

/-- The vectors of the standard orthonormal basis of the orthogonal complement of `emb(V)`. -/
def padBasis (j : Fin (Module.finrank ℝ (LinearMap.range emb)ᗮ)) : E :=
  (stdOrthonormalBasis ℝ (LinearMap.range emb)ᗮ j : E)

/-- The auxiliary roots `±e_j` for an orthonormal basis `(e_j)` of the orthogonal complement
of `emb(V)`. -/
def padRoots [DecidableEq E] : Finset E :=
  Finset.univ.image (padBasis emb) ∪ Finset.univ.image fun j => -padBasis emb j

theorem orthonormal_padBasis : Orthonormal ℝ (padBasis emb) := by
  have hb := (stdOrthonormalBasis ℝ (LinearMap.range emb)ᗮ).orthonormal
  refine ⟨fun j => ?_, fun j l h => ?_⟩
  · exact hb.1 j
  · have := hb.2 h
    simp only at this ⊢
    unfold padBasis
    rwa [Submodule.coe_inner] at this

theorem padRoots_mem_orthogonal [DecidableEq E] {x : E} (hx : x ∈ padRoots emb) :
    x ∈ (LinearMap.range emb)ᗮ := by
  simp only [padRoots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Submodule.coe_mem _
  · exact neg_mem (Submodule.coe_mem _)

theorem span_padRoots [DecidableEq E] :
    Submodule.span ℝ (padRoots emb : Set E) = (LinearMap.range emb)ᗮ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact padRoots_mem_orthogonal emb hx
  · have h : (Set.range (padBasis emb)) =
        (LinearMap.range emb)ᗮ.subtype '' Set.range (stdOrthonormalBasis ℝ (LinearMap.range emb)ᗮ) := by
      rw [← Set.range_comp]
      rfl
    have hspan : Submodule.span ℝ (Set.range (padBasis emb)) = (LinearMap.range emb)ᗮ := by
      rw [h, Submodule.span_image, ← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq,
        Submodule.map_subtype_top]
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    simp [padRoots]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

include hemb in
/-- **A root realization through an injective map into a Euclidean space.** For a split torus
`i : A → G` with finitely many relative roots and an injective `emb : ℝ ⊗ X_*(A) → E`, there is
a realization of the relative roots of `i` on the subspace `emb(V)` whose cocharacter vectors are
the images under `emb`. -/
theorem exists_rootRealization {i : A.toGrp ⟶ G} (hA : IsSplitTorus A.toGrp)
    (hfin : (relativeRoots i).Finite) :
    ∃ (R : Finset E) (Rr : RootRealization i R), ∀ ν, Rr.vector ν = emb (1 ⊗ₜ ν) := by
  classical
  set P := padRoots emb with hP
  set Q := hfin.toFinset.image (charVector emb hemb) with hQ
  have hQmem : ∀ x, x ∈ Q ↔ ∃ χ ∈ relativeRoots i, charVector emb hemb χ = x := by
    intro x
    simp [hQ, Set.Finite.mem_toFinset]
  let Rr : RootRealization i (P ∪ Q) :=
    { split := hA
      space := LinearMap.range emb
      equiv := LinearEquiv.ofInjective emb hemb
      pad := P
      padRoots := isRootSet_signed (orthonormal_padBasis emb)
      padSpan := span_padRoots emb
      roots := fun α => by
        rw [Finset.mem_union]
        refine or_congr_right ⟨fun hα => ?_, fun ⟨hα, χ, hχ, h⟩ => ?_⟩
        · obtain ⟨χ, hχ, rfl⟩ := (hQmem α).1 hα
          exact ⟨charVector_mem emb hemb χ, χ, hχ, fun ν => by
            rw [LinearEquiv.ofInjective_apply, inner_charVector, eval_tmul, one_mul]⟩
        · exact (hQmem α).2 ⟨χ, hχ, (eq_charVector emb hemb hα h).symm⟩ }
  exact ⟨P ∪ Q, Rr, fun ν => rfl⟩

end Realization

section Injectivity

variable {F : Type u} [Field F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}

/-- The map `A_M̃ → A₀` of a Levi torus is injective on integral cocharacters: two cocharacters
with the same image in `A₀` have the same image in `M` (the Levi is a subgroup), hence the same
pairings with the restricted characters of `M`, which have finite index in `X^*(A_M̃)`. -/
theorem leviTorus_cocharacterMapInt_injective (W : LeviTorus Rr m δ θ) :
    Function.Injective (cocharacterMapInt W.f) := by
  intro ν ν' h
  change ν ≫ W.f = ν' ≫ W.f at h
  have hm := W.centralizer.1
  have hM : CommGroupScheme.groupHom ν ≫ W.fM = CommGroupScheme.groupHom ν' ≫ W.fM := by
    have e : (CommGroupScheme.groupHom ν ≫ W.fM) ≫ m =
        (CommGroupScheme.groupHom ν' ≫ W.fM) ≫ m := by
      rw [Category.assoc, Category.assoc, W.inLevi]
      change CommGroupScheme.groupHom (ν ≫ W.f) ≫ i = CommGroupScheme.groupHom (ν' ≫ W.f) ≫ i
      rw [h]
    apply Grp.hom_ext
    exact (cancel_mono m.hom.hom).mp (congrArg (fun z => z.hom.hom) e)
  have hpair : ∀ ψ : characterLattice W.torus, latticePairing W.torus ψ ν =
      latticePairing W.torus ψ ν' := by
    intro ψ
    obtain ⟨n, hn, χ, hχ⟩ := W.finiteIndex ψ
    have e : latticePairing W.torus (restrictCharacter W.fM χ.val) ν =
        latticePairing W.torus (restrictCharacter W.fM χ.val) ν' := by
      rw [latticePairing_apply, latticePairing_apply]
      congr 1
      change Additive.ofMul (CommGroupScheme.groupHom ν ≫ W.fM ≫ Additive.toMul χ.val) =
        Additive.ofMul (CommGroupScheme.groupHom ν' ≫ W.fM ≫ Additive.toMul χ.val)
      rw [← Category.assoc, hM, Category.assoc]
    rw [hχ, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply] at e
    exact (nsmul_right_injective hn.ne').eq_iff.mp e
  obtain ⟨I, hI, ⟨e⟩⟩ := W.split
  let eC : W.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let := latticePairing_isPerfPair_of_split eC
  apply (LinearMap.IsPerfPair.bijective_right (latticePairing W.torus)).injective
  ext ψ
  exact hpair ψ

/-- The map `A_M̃ → A₀` of a Levi torus is injective on real cocharacters. -/
theorem leviTorus_cocharacterMapReal_injective (W : LeviTorus Rr m δ θ) :
    Function.Injective (cocharacterMapReal W.f) := by
  simpa only [cocharacterMapReal, LinearMap.baseChange_eq_lTensor] using
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (cocharacterMapInt W.f) (leviTorus_cocharacterMapInt_injective W)

theorem cocharacterMapReal_comp {S T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : S ⟶ T) (g : T ⟶ T') :
    cocharacterMapReal (f ≫ g) = cocharacterMapReal g ∘ₗ cocharacterMapReal f :=
  realCocharacter_linearMap_ext fun ν => by
    simp only [LinearMap.comp_apply, cocharacterMapReal_tmul, Category.assoc]

end Injectivity

end CoverRealization

open CoverRealization

attribute [local instance] twistedHeightTopology

/-- **Reduction of the Euclidean realization of the cover to the torus of `R_sc`** (Waldspurger
§4.4, p. 146). The torus `S` of `CoverLeviTorusStatement` serves both as the split torus of
`L_sc` realized in `E` and as the torus `A_{R_sc}`; its real cocharacters embed in `E` through
`τ` and `A_R → A₀`. -/
theorem coverArrangement_of_coverLeviTorus (h : CoverLeviTorusStatement.{u, v, w, w'}) :
    CoverArrangementStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L E _ _ _ A₀ i₀ R Rr V Q FLv CL
  obtain ⟨S, fM, τ, hS, hfin, hcent, hinj, hfi, hcompat, hτ⟩ := h T P C L Rr V FLv CL
  set emb : RealTorusSpace.V S →ₗ[ℝ] E :=
    (Rr.space.subtype ∘ₗ Rr.equiv.toLinearMap) ∘ₗ cocharacterMapReal (τ ≫ V.f) with hemb_def
  have hemb : Function.Injective emb := by
    rw [hemb_def, cocharacterMapReal_comp]
    exact (Subtype.val_injective.comp Rr.equiv.injective).comp
      ((leviTorus_cocharacterMapReal_injective V).comp hτ)
  obtain ⟨Rs, Rrs, hvec⟩ := exists_rootRealization emb hemb hS hfin
  have hid : CommGroupScheme.groupHom (𝟙 S) = 𝟙 S.toGrp := rfl
  let Vs : LeviTorus Rrs CL.rIncl (𝟙 CL.levi) (MulEquiv.refl _) :=
    { torus := S
      split := hS
      f := 𝟙 S
      fM := fM
      inLevi := by rw [hid, Category.id_comp]
      fixed := by rw [Category.comp_id]
      centralizer := by rw [hid, Category.id_comp]; exact hcent
      injective := hinj
      finiteIndex := hfi }
  refine ⟨{
    Es := E
    A₀s := S
    i₀s := fM ≫ CL.rIncl
    Rs := Rs
    Rrs := Rrs
    Vs := Vs
    τ := τ
    compat := hcompat
    inner_eq := fun ν ν' => ?_ }⟩
  have hv : ∀ c : cocharacterLattice S, Rrs.vector (c ≫ 𝟙 S) = Rr.vector (c ≫ τ ≫ V.f) := by
    intro c
    rw [hvec, Category.comp_id]
    rfl
  exact congrArg₂ (fun x y => ⟪x, y⟫) (hv ν) (hv ν')

end Langlands.Endoscopy.Weighted
