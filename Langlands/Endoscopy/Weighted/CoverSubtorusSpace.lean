import Langlands.Endoscopy.Weighted.CoverRoots
import Langlands.Endoscopy.Weighted.CoverDerivedCocharacter
import Langlands.GroupScheme.Derived.WeylCocharacterMembership
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.StandardLeviRootTransport
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The image of the split centre of the cover, from the derived cocharacters

Waldspurger §4.4, p. 147. For an actual arrangement `A`, a face `Q` with its Levi subgroup
`L_Q`, the preimages `L_sc ⊇ R_sc` in the simply connected cover of the derived group of `D`
and a Euclidean realization of the cover, every vector of `𝔞_R` orthogonal to the central space
`𝔞_D` of the roots of `D` lies in the span `τ_*(𝔞_{R_sc})` of the vectors of the cocharacters of
`A_{R_sc}` (`CoverSubtorusSpaceStatement`). This module deduces that statement from
`CoverDerivedCocharacterStatement`: a cocharacter of `A_R` whose image lies in the derived group
`D_der` of `D` has a positive multiple of the form `τ ∘ νs`.

The deduction is linear algebra together with one commutator computation.

* The cocharacters of `A₀` with values in `D_der` form a subgroup `K` of `X_*(A₀)`
  (`derivedCocharacters`). For a rational point `n` of the normalizer of `A₀`, the cocharacter
  `ν - n ν n⁻¹` takes the value `p (c p c⁻¹)⁻¹ = p c p⁻¹ c⁻¹` at a point, with `p` the value of
  `ν` and `c` the constant point `n`: a commutator, so `ν - n ν n⁻¹ ∈ K`
  (`sub_cocharacterAut_mem`).
* By `CentralizerArrangement.reflections`, for every root `α` of `D` in the realized space, some
  such `n` acts as the orthogonal reflection in `α`, so the vector of `ν - n ν n⁻¹` is a multiple
  `(2 ⟪ν, α⟫ / ⟪α, α⟫) α` of `α`; a nonzero root is not orthogonal to every cocharacter, so `α`
  lies in the real span `W` of the vectors of `K` (`root_mem_span`).
* A vector `y` of the realized space orthogonal to the central space is in `W`: write
  `y = w + w'` with `w ∈ W` and `w' ∈ Wᗮ`; then `w'` is in the realized space and orthogonal to
  every root of `D` (the auxiliary roots `pad` span the complement of the realized space, the
  others lie in `W`), so `w'` is in the central space and `⟪w', w'⟫ = ⟪y, w'⟫ = 0`
  (`mem_span_of_mem_orthogonal_centralSpace`).
* The real spans of two subgroups `U, K` of a lattice `Λ` in `ℝ ⊗ Λ` meet in the real span of
  `U ∩ K`, because `ℝ` is flat over `ℤ` (`span_tmul_inf_le`, `span_vector_inf_le`).
* A cocharacter `ν ∘ f_R` of `A₀` coming from `A_R` and lying in `K` factors through
  `D_der → D`, so by `CoverDerivedCocharacterStatement` a positive multiple `n (ν ∘ f_R)` is
  `νs ∘ τ ∘ f_R`, and the vector of `ν ∘ f_R` is `n⁻¹` times a vector of `τ_*(𝔞_{R_sc})`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

namespace CoverSubtorusSpace

section Rational

variable {Λ : Type*} [AddCommGroup Λ]

/-- **Rational intersections.** In `ℝ ⊗ Λ`, the real spans of two subgroups `U` and `K` of an
abelian group `Λ` meet in the real span of `U ∩ K`. This is the exactness of `ℝ ⊗ -` (flatness
of `ℝ` over `ℤ`) applied to the kernel of `K → Λ / U`. -/
theorem span_tmul_inf_le (U K : Submodule ℤ Λ) :
    Submodule.span ℝ ((fun l : Λ => (1 : ℝ) ⊗ₜ[ℤ] l) '' U) ⊓
        Submodule.span ℝ ((fun l : Λ => (1 : ℝ) ⊗ₜ[ℤ] l) '' K) ≤
      Submodule.span ℝ ((fun l : Λ => (1 : ℝ) ⊗ₜ[ℤ] l) '' (U ⊓ K : Submodule ℤ Λ)) := by
  intro x hx
  obtain ⟨hxU, hxK⟩ := Submodule.mem_inf.mp hx
  have hKle : Submodule.span ℝ ((fun l : Λ => (1 : ℝ) ⊗ₜ[ℤ] l) '' K) ≤
      LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor ℝ ℝ K.subtype) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] (⟨l, hl⟩ : K), rfl⟩
  have hUle : Submodule.span ℝ ((fun l : Λ => (1 : ℝ) ⊗ₜ[ℤ] l) '' U) ≤
      LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor ℝ ℝ U.mkQ) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.AlgebraTensorModule.lTensor_tmul,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hl, TensorProduct.tmul_zero]
  obtain ⟨y, rfl⟩ := hKle hxK
  let g : K →ₗ[ℤ] Λ ⧸ U := U.mkQ ∘ₗ K.subtype
  have hcomp : ∀ y' : ℝ ⊗[ℤ] K, TensorProduct.AlgebraTensorModule.lTensor ℝ ℝ g y' =
      TensorProduct.AlgebraTensorModule.lTensor ℝ ℝ U.mkQ
        (TensorProduct.AlgebraTensorModule.lTensor ℝ ℝ K.subtype y') := by
    intro y'
    induction y' using TensorProduct.inductionOn with
    | tmul r k => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have hy : y ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor ℝ ℝ g) := by
    rw [LinearMap.mem_ker, hcomp]
    exact LinearMap.mem_ker.mp (hUle hxU)
  rw [Module.Flat.ker_lTensor_eq] at hy
  obtain ⟨z, rfl⟩ := hy
  clear hx hxU hxK
  induction z using TensorProduct.inductionOn with
  | tmul r k =>
    rw [TensorProduct.AlgebraTensorModule.lTensor_tmul,
      TensorProduct.AlgebraTensorModule.lTensor_tmul]
    have hk : ((k : K) : Λ) ∈ (U ⊓ K : Submodule ℤ Λ) := by
      refine Submodule.mem_inf.mpr ⟨?_, (k : K).2⟩
      have := LinearMap.mem_ker.mp k.2
      exact (Submodule.Quotient.mk_eq_zero U).mp this
    have he : r ⊗ₜ[ℤ] (((k : K) : Λ)) = r • ((1 : ℝ) ⊗ₜ[ℤ] ((k : K) : Λ)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change r ⊗ₜ[ℤ] (((k : K) : Λ)) ∈ _
    rw [he]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, hk, rfl⟩)
  | add a b ha hb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb

end Rational

section Realization

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : Finset E} (Rr : RootRealization i R)

/-- The real cocharacter space `ℝ ⊗ X_*(A₀)` mapped into `E` by a root realization. -/
def realMap : (ℝ ⊗[ℤ] cocharacterLattice A₀) →ₗ[ℝ] E :=
  Rr.space.subtype ∘ₗ Rr.equiv.toLinearMap

theorem realMap_injective : Function.Injective (realMap Rr) :=
  Rr.space.injective_subtype.comp Rr.equiv.injective

/-- The vectors of the cocharacters of `A₀`, as an additive map. -/
def vectorAddHom : cocharacterLattice A₀ →+ E :=
  (realMap Rr).toAddMonoidHom.comp
    (TensorProduct.mk ℤ ℝ (cocharacterLattice A₀) 1).toAddMonoidHom

theorem vectorAddHom_apply (c : cocharacterLattice A₀) : vectorAddHom Rr c = Rr.vector c :=
  rfl

theorem vector_mem_space (c : cocharacterLattice A₀) : Rr.vector c ∈ Rr.space :=
  (Rr.equiv (1 ⊗ₜ c)).2

theorem vector_sub (c c' : cocharacterLattice A₀) :
    Rr.vector (c - c') = Rr.vector c - Rr.vector c' :=
  (vectorAddHom Rr).map_sub c c'

theorem vector_nsmul (n : ℕ) (c : cocharacterLattice A₀) :
    Rr.vector (n • c) = (n : ℝ) • Rr.vector c := by
  rw [← vectorAddHom_apply, map_nsmul, vectorAddHom_apply, Nat.cast_smul_eq_nsmul]

/-- The real span of the vectors of a set of cocharacters is the image of its real span in
`ℝ ⊗ X_*(A₀)`. -/
theorem span_vector_image (S : Set (cocharacterLattice A₀)) :
    Submodule.span ℝ (Rr.vector '' S) =
      (Submodule.span ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] l) '' S)).map (realMap Rr) := by
  rw [Submodule.map_span, Set.image_image]
  rfl

/-- The real spans of the vectors of two subgroups of `X_*(A₀)` meet in the real span of the
vectors of their intersection. -/
theorem span_vector_inf_le (U K : Submodule ℤ (cocharacterLattice A₀)) :
    Submodule.span ℝ (Rr.vector '' U) ⊓ Submodule.span ℝ (Rr.vector '' K) ≤
      Submodule.span ℝ (Rr.vector '' (U ⊓ K : Submodule ℤ (cocharacterLattice A₀))) := by
  rw [span_vector_image, span_vector_image, span_vector_image,
    ← Submodule.map_inf _ (realMap_injective Rr)]
  exact Submodule.map_mono (span_tmul_inf_le U K)

/-- The vectors of the cocharacters span the realized space. -/
theorem mem_span_range_vector {x : E} (hx : x ∈ Rr.space) :
    x ∈ Submodule.span ℝ (Set.range Rr.vector) := by
  have h : ∀ y, realMap Rr y ∈ Submodule.span ℝ (Set.range Rr.vector) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r c =>
      have he : r ⊗ₜ[ℤ] c = r • ((1 : ℝ) ⊗ₜ[ℤ] c) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨c, rfl⟩)
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  obtain ⟨y, hy⟩ := Rr.equiv.surjective ⟨x, hx⟩
  have hxy : x = realMap Rr y := by
    change x = ((Rr.equiv y : Rr.space) : E)
    rw [hy]
  rw [hxy]
  exact h y

/-- **Roots lie in the span of a Weyl-stable family of differences.** If the inner product is
invariant under the relative Weyl group (`RealizesReflections`), and a subgroup `K` of `X_*(A₀)`
contains `ν - n · ν` for every rational point `n` of the normalizer and every cocharacter `ν`,
then every root of `R` in the realized space lies in the real span of the vectors of `K`. -/
theorem root_mem_span (hrefl : Rr.RealizesReflections) (K : Submodule ℤ (cocharacterLattice A₀))
    (hK : ∀ (n : normalizerPoints i) (ν : cocharacterLattice A₀),
      ν - ν ≫ (normalizingAut i n).hom ∈ K)
    {α : E} (hα : α ∈ R) (hs : α ∈ Rr.space) :
    α ∈ Submodule.span ℝ (Rr.vector '' K) := by
  by_cases h0 : α = 0
  · rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨n, hn⟩ := hrefl α hα hs
  by_cases hall : ∀ ν : cocharacterLattice A₀, ⟪Rr.vector ν, α⟫ = 0
  · exfalso
    have hle : Submodule.span ℝ (Set.range Rr.vector) ≤ (ℝ ∙ α)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨ν, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact hall ν
    have hαα := hle (mem_span_range_vector Rr hs)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hαα
    exact h0 (inner_self_eq_zero.mp hαα)
  · push Not at hall
    obtain ⟨ν, hν⟩ := hall
    have hvec : Rr.vector (ν - ν ≫ (normalizingAut i n).hom) =
        (2 * ⟪Rr.vector ν, α⟫ / ⟪α, α⟫) • α := by
      rw [vector_sub, hn ν, sub_sub_cancel]
    have hc : (2 * ⟪Rr.vector ν, α⟫ / ⟪α, α⟫) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hν) (inner_self_ne_zero.mpr h0)
    have hmem : Rr.vector (ν - ν ≫ (normalizingAut i n).hom) ∈
        Submodule.span ℝ (Rr.vector '' K) :=
      Submodule.subset_span ⟨_, hK n ν, rfl⟩
    rw [hvec] at hmem
    exact (Submodule.smul_mem_iff _ hc).mp hmem

/-- **The orthogonal complement of the central space.** Under the hypotheses of
`root_mem_span`, every vector of the realized space orthogonal to the central space of `R` lies
in the real span of the vectors of `K`. -/
theorem mem_span_of_mem_orthogonal_centralSpace [FiniteDimensional ℝ E]
    (hrefl : Rr.RealizesReflections) (K : Submodule ℤ (cocharacterLattice A₀))
    (hK : ∀ (n : normalizerPoints i) (ν : cocharacterLattice A₀),
      ν - ν ≫ (normalizingAut i n).hom ∈ K)
    {y : E} (hy : y ∈ (centralSpace R)ᗮ) (hys : y ∈ Rr.space) :
    y ∈ Submodule.span ℝ (Rr.vector '' K) := by
  set W := Submodule.span ℝ (Rr.vector '' K) with hW
  obtain ⟨w, hw, w', hw', rfl⟩ := W.exists_add_mem_mem_orthogonal y
  have hWle : W ≤ Rr.space := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨ν, -, rfl⟩
    exact vector_mem_space Rr ν
  have hw's : w' ∈ Rr.space := by
    have h := Rr.space.sub_mem hys (hWle hw)
    rwa [add_sub_cancel_left] at h
  have hcentral : w' ∈ centralSpace R := by
    rw [mem_centralSpace_iff]
    intro α hα
    rcases (Rr.roots α).1 hα with hpad | ⟨hαs, -⟩
    · have hαo : α ∈ Rr.spaceᗮ := by
        rw [← Rr.padSpan]
        exact Submodule.subset_span hpad
      exact Submodule.inner_left_of_mem_orthogonal hw's hαo
    · exact Submodule.inner_right_of_mem_orthogonal (root_mem_span Rr hrefl K hK hα hαs) hw'
  have h0 : ⟪w + w', w'⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hcentral hy
  rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hw hw', zero_add,
    inner_self_eq_zero] at h0
  rw [h0, add_zero]
  exact hw

end Realization

section Derived

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)

/-- The cocharacters of `T` whose composite with `i : T → G` takes values in the derived
subgroup of `G`, as a subgroup of `X_*(T)`. -/
def derivedCocharacters : Submodule ℤ (cocharacterLattice T) :=
  ⨅ (U : Over (Spec (CommRingCat.of k))) (z : U ⟶ (Gm (Spec (CommRingCat.of k))).X),
    cocharactersEvaluatingIn i (derivedSubgroup G) z

theorem mem_derivedCocharacters {ν : cocharacterLattice T} :
    ν ∈ derivedCocharacters i ↔
      ∀ (U : Over (Spec (CommRingCat.of k))) (z : U ⟶ (Gm (Spec (CommRingCat.of k))).X),
        z ≫ (CommGroupScheme.groupHom ν ≫ i).hom.hom ∈ (derivedSubgroup G).carrier U := by
  simp only [derivedCocharacters, Submodule.mem_iInf, mem_cocharactersEvaluatingIn]

/-- A cocharacter in `derivedCocharacters` has its image in the derived subgroup. -/
theorem range_le_derivedSubgroup {ν : cocharacterLattice T} (hν : ν ∈ derivedCocharacters i) :
    SubgroupFunctor.range (CommGroupScheme.groupHom ν ≫ i) ≤ derivedSubgroup G := by
  intro U x hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact (mem_derivedCocharacters i).1 hν U z

/-- **Weyl differences are derived.** For a rational point `n` of the normalizer of `T` and a
cocharacter `ν`, the cocharacter `ν - n ν n⁻¹` has values in the derived subgroup: its value at
a point is the commutator `p c p⁻¹ c⁻¹` of the value `p` of `ν` with the constant point `c = n`. -/
theorem sub_cocharacterAut_mem (n : normalizerPoints i) (ν : cocharacterLattice T) :
    ν - ν ≫ (normalizingAut i n).hom ∈ derivedCocharacters i := by
  rw [mem_derivedCocharacters]
  intro U z
  have hconj : z ≫ (CommGroupScheme.groupHom (ν ≫ (normalizingAut i n).hom) ≫ i).hom.hom =
      G.constantPoint (n : Over.mk (𝟙 _) ⟶ G.X) U *
        (z ≫ (CommGroupScheme.groupHom ν ≫ i).hom.hom) *
        (G.constantPoint (n : Over.mk (𝟙 _) ⟶ G.X) U)⁻¹ := by
    have h := groupHom_cocharacterAut_comp i n ν
    rw [cocharacterAut_apply] at h
    rw [h, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  have hsub : ∀ a b : cocharacterLattice T,
      z ≫ (CommGroupScheme.groupHom (a - b) ≫ i).hom.hom =
        (z ≫ (CommGroupScheme.groupHom a ≫ i).hom.hom) *
          (z ≫ (CommGroupScheme.groupHom b ≫ i).hom.hom)⁻¹ := by
    intro a b
    have hs : z ≫ (CommGroupScheme.groupHom (a - b)).hom.hom =
        (z ≫ (CommGroupScheme.groupHom a).hom.hom) *
          (z ≫ (CommGroupScheme.groupHom b).hom.hom)⁻¹ :=
      (congrArg Additive.toMul ((evalPoint z).map_sub a b)).trans (div_eq_mul_inv _ _)
    rw [Grp.comp_hom_hom, ← Category.assoc, hs, MonObj.mul_comp, GrpObj.inv_comp,
      Grp.comp_hom_hom, Grp.comp_hom_hom, Category.assoc, Category.assoc]
  rw [hsub, hconj]
  have hc := derivedSubgroup_containsCommutators G U
    (z ≫ (CommGroupScheme.groupHom ν ≫ i).hom.hom) (G.constantPoint (n : Over.mk (𝟙 _) ⟶ G.X) U)
  convert hc using 1
  group

end Derived

end CoverSubtorusSpace

open CoverSubtorusSpace in
/-- **`CoverSubtorusSpaceStatement` from `CoverDerivedCocharacterStatement`.** Every vector of
`𝔞_R` orthogonal to `𝔞_D` lies in the real span of the vectors of the cocharacters of `A_R` with
values in the derived group of `D`; each of those is, up to a positive multiple, `τ` of a
cocharacter of `A_{R_sc}`. -/
theorem coverSubtorusSpace_of_coverDerivedCocharacter
    (h : CoverDerivedCocharacterStatement.{u, v, w, w'}) :
    CoverSubtorusSpaceStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A Q FLv CL CA x hx
  obtain ⟨hxV, hxc⟩ := Submodule.mem_inf.mp hx
  let φ : cocharacterLattice A.V.torus →+ cocharacterLattice A.A₀ :=
    AddMonoidHom.mk' (fun ν => ν ≫ A.V.f) (fun a b => Preadditive.add_comp _ _ _ _ _ _)
  let Ul : Submodule ℤ (cocharacterLattice A.A₀) := LinearMap.range φ.toIntLinearMap
  have hV : A.Rr.subtorusSpace A.V.f = Submodule.span ℝ (A.Rr.vector '' Ul) := by
    rw [RootRealization.subtorusSpace, LinearMap.coe_range, ← Set.range_comp]
    rfl
  have hxs : x ∈ A.Rr.space := by
    have hle : A.Rr.subtorusSpace A.V.f ≤ A.Rr.space := by
      rw [RootRealization.subtorusSpace, Submodule.span_le]
      rintro _ ⟨ν, rfl⟩
      exact vector_mem_space A.Rr _
    exact hle hxV
  have hxK := mem_span_of_mem_orthogonal_centralSpace A.Rr A.reflections
    (derivedCocharacters A.i₀) (sub_cocharacterAut_mem A.i₀) hxc hxs
  rw [hV] at hxV
  have hx' := span_vector_inf_le A.Rr Ul (derivedCocharacters A.i₀)
    (Submodule.mem_inf.mpr ⟨hxV, hxK⟩)
  refine (Submodule.span_le.mpr ?_) hx'
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨hlU, hlK⟩ := Submodule.mem_inf.mp hl
  obtain ⟨ν, rfl⟩ := LinearMap.mem_range.mp hlU
  let κ := CL.isCover.isDerivedSubgroup.isRepresentedBy.factorHom
    (CommGroupScheme.groupHom (ν ≫ A.V.f) ≫ A.i₀) (range_le_derivedSubgroup A.i₀ hlK)
  have hκ : κ ≫ CL.d = CommGroupScheme.groupHom (ν ≫ A.V.f) ≫ A.i₀ :=
    SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _
  obtain ⟨n, hn, νs, hνs⟩ := h T P C L A.Rr A.V FLv CL CA ν κ hκ
  have h1 : (n : ℝ) • A.Rr.vector (ν ≫ A.V.f) = A.Rr.vector (νs ≫ CA.τ ≫ A.V.f) := by
    rw [← Category.assoc, hνs, Preadditive.nsmul_comp, vector_nsmul]
  have hmem := A.Rr.vector_mem_subtorusSpace (CA.τ ≫ A.V.f) νs
  rw [← h1] at hmem
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (Submodule.smul_mem_iff _ hn0).mp hmem

end Langlands.Endoscopy.Weighted
