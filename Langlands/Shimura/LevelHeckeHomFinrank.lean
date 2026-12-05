import Langlands.Shimura.LevelHeckeScalarExtension
import Langlands.Representation.Smooth.QuotientDirectSumFixedVectors

/-! # Dimensions of Hecke Hom spaces

Three facts about the dimension of a space `Hom_𝓗(X, Y)` of maps between modules over a level
Hecke algebra `𝓗`:

* `homCongrRight`: an `𝓗`-linear equivalence of targets is a coefficient-linear equivalence of
  the Hom spaces;
* `finrank_heckeHom_of_baseChange`: for a finite-dimensional source, the dimension of the Hom
  space does not change under a field extension of the coefficients;
* `finrank_heckeHom_fixedVectors_directSum_copies`: maps into the fixed vectors of the direct sum
  of `|I|` copies of a direct sum of representations form a space of `|I|` times the dimension
  of the maps into one copy.
-/

noncomputable section

open scoped TensorProduct DirectSum

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

section Congr

variable {k 𝓗 X Y Y' : Type*} [CommRing k] [Ring 𝓗] [Algebra k 𝓗]
  [AddCommGroup X] [Module 𝓗 X]
  [AddCommGroup Y] [Module k Y] [Module 𝓗 Y] [IsScalarTower k 𝓗 Y]
  [AddCommGroup Y'] [Module k Y'] [Module 𝓗 Y'] [IsScalarTower k 𝓗 Y']

/-- An equivalence of modules over a `k`-algebra `𝓗` gives a `k`-linear equivalence of the
`𝓗`-linear maps into them. -/
def homCongrRight (e : Y ≃ₗ[𝓗] Y') : (X →ₗ[𝓗] Y) ≃ₗ[k] (X →ₗ[𝓗] Y') where
  toFun f := e.toLinearMap ∘ₗ f
  invFun f := e.symm.toLinearMap ∘ₗ f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by
    ext x
    change e (c • f x) = c • e (f x)
    rw [← algebraMap_smul 𝓗 c (f x), map_smul, algebraMap_smul]

end Congr

section BaseChange

variable {k L G : Type*} [Field k] [Field L] [Algebra k L]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : CompactOpenLevel G)

set_option hygiene false in
local notation "H[" R "]" => LevelHeckeAlgebra R K.subgroup

variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [Module (LevelHeckeAlgebra k K.subgroup) X] [IsScalarTower k (LevelHeckeAlgebra k K.subgroup) X]
  [Module (LevelHeckeAlgebra k K.subgroup) Y] [IsScalarTower k (LevelHeckeAlgebra k K.subgroup) Y]
  {XL YL : Type*} [AddCommGroup XL] [Module L XL] [AddCommGroup YL] [Module L YL]
  [Module (LevelHeckeAlgebra L K.subgroup) XL] [IsScalarTower L (LevelHeckeAlgebra L K.subgroup) XL]
  [Module (LevelHeckeAlgebra L K.subgroup) YL] [IsScalarTower L (LevelHeckeAlgebra L K.subgroup) YL]

/-- For a finite-dimensional source, scalar extension preserves the dimension of the Hecke Hom
space, given double-coset-compatible identifications of the scalar-extended modules. -/
theorem finrank_heckeHom_of_baseChange [Module.Finite k X]
    (eX : L ⊗[k] X ≃ₗ[L] XL) (eY : L ⊗[k] Y ≃ₗ[L] YL)
    (hX : ∀ g x, eX ((doubleCosetOperator k K X g).baseChange L x) =
      (doubleCoset K g : H[L]) • eX x)
    (hY : ∀ g y, eY ((doubleCosetOperator k K Y g).baseChange L y) =
      (doubleCoset K g : H[L]) • eY y) :
    Module.finrank L (XL →ₗ[H[L]] YL) = Module.finrank k (X →ₗ[H[k]] Y) :=
  (heckeHomBaseChangeEquiv K eX eY hX hY).finrank_eq.symm.trans Module.finrank_baseChange

end BaseChange

section DirectSumCopies

/-- The dimension of the space of `I`-tuples of vectors is `|I|` times the dimension. -/
private theorem finrank_fun_eq_card_mul {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    (I : Type*) [Fintype I] :
    Module.finrank R (I → M) = Fintype.card I * Module.finrank R M := by
  rw [Module.finrank, Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul,
    Cardinal.toNat_natCast, Cardinal.toNat_lift]

variable {R G : Type*} [Field R] [Group G] (H : Subgroup G)

set_option hygiene false in
local notation "𝓗" => LevelHeckeAlgebra R H

/-- An intertwiner restricts to a Hecke-linear map of the fixed vectors. -/
def fixedVectorsHeckeMap {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] {ρ : Representation R G V} {τ : Representation R G W}
    (f : ρ.IntertwiningMap τ) : fixedVectors ρ H →ₗ[𝓗] fixedVectors τ H where
  toFun := fixedVectorsMap f H
  map_add' := map_add (fixedVectorsMap f H)
  map_smul' := fixedVectorsMap_heckeAct f H H

@[simp] theorem coe_fixedVectorsHeckeMap {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ρ : Representation R G V} {τ : Representation R G W}
    (f : ρ.IntertwiningMap τ) (v : fixedVectors ρ H) :
    ((fixedVectorsHeckeMap H f v : fixedVectors τ H) : W) = f.toLinearMap (v : V) := rfl

variable {I Z : Type*} [Fintype I]
  {Y : Z → Type*} [∀ z, AddCommGroup (Y z)] [∀ z, Module R (Y z)]
  (σ : ∀ z, Representation R G (Y z))
  {X : Type*} [AddCommGroup X] [Module 𝓗 X]

section Decidable

variable [DecidableEq I] [DecidableEq Z]

/-- The projection of `⨁_{(i, z) ∈ I × Z} Y_z` to the `i`-th copy of `⨁_{z ∈ Z} Y_z`. -/
def copyProjection (i : I) :
    (Representation.directSum fun p : I × Z => σ p.2).IntertwiningMap
      (Representation.directSum σ) where
  toLinearMap := DirectSum.toModule R (I × Z) (⨁ z, Y z) fun p =>
    if p.1 = i then DirectSum.lof R Z Y p.2 else 0
  isIntertwining' g := by
    ext p y
    by_cases hp : p.1 = i <;> simp [hp]

/-- The inclusion of `⨁_{z ∈ Z} Y_z` as the `i`-th copy in `⨁_{(i, z) ∈ I × Z} Y_z`. -/
def copyInclusion (i : I) :
    (Representation.directSum σ).IntertwiningMap
      (Representation.directSum fun p : I × Z => σ p.2) where
  toLinearMap := DirectSum.toModule R Z (⨁ p : I × Z, Y p.2) fun z =>
    DirectSum.lof R (I × Z) (fun p => Y p.2) (i, z)
  isIntertwining' g := by
    ext z y
    simp

omit [Fintype I] in
theorem copyProjection_comp_copyInclusion (i j : I) :
    (copyProjection σ i).toLinearMap ∘ₗ (copyInclusion σ j).toLinearMap =
      if j = i then LinearMap.id else 0 := by
  ext z y
  by_cases h : j = i <;> simp [copyProjection, copyInclusion, h]

theorem sum_copyInclusion_comp_copyProjection :
    ∑ i : I, (copyInclusion σ i).toLinearMap ∘ₗ (copyProjection σ i).toLinearMap =
      LinearMap.id := by
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_eq_single p.1]
  · simp [copyProjection, copyInclusion]
  · intro b _ hb
    simp [copyProjection, copyInclusion, Ne.symm hb]
  · simp

/-- Hecke-linear maps into the fixed vectors of `|I|` copies of a direct sum are the
`I`-tuples of Hecke-linear maps into the fixed vectors of one copy. -/
def heckeHomDirectSumCopiesEquiv :
    (X →ₗ[𝓗] fixedVectors (Representation.directSum fun p : I × Z => σ p.2) H) ≃ₗ[R]
      (I → X →ₗ[𝓗] fixedVectors (Representation.directSum σ) H) where
  toFun f i := fixedVectorsHeckeMap H (copyProjection σ i) ∘ₗ f
  invFun g := ∑ i, fixedVectorsHeckeMap H (copyInclusion σ i) ∘ₗ g i
  map_add' f g := by
    funext i
    ext x
    simp
  map_smul' c f := by
    funext i
    ext x
    simp [LinearMap.map_smul_of_tower]
  left_inv f := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h := LinearMap.congr_fun (sum_copyInclusion_comp_copyProjection (I := I) σ)
      (↑(f x) : ⨁ p : I × Z, Y p.2)
    simpa [LinearMap.sum_apply] using h
  right_inv g := by
    funext i
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h (j : I) := LinearMap.congr_fun (copyProjection_comp_copyInclusion σ i j) (g j x : _)
    simp only [LinearMap.comp_apply] at h
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_sum,
      coe_fixedVectorsHeckeMap, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hj => (h j).trans (by simp [hj])) (by simp)]
    exact (h i).trans (by simp)

end Decidable

/-- The dimension of the Hecke Hom space into the fixed vectors of `|I|` copies of a direct
sum is `|I|` times the dimension of the Hecke Hom space into one copy. -/
theorem finrank_heckeHom_fixedVectors_directSum_copies :
    Module.finrank R
        (X →ₗ[𝓗] fixedVectors (Representation.directSum fun p : I × Z => σ p.2) H) =
      Fintype.card I *
        Module.finrank R (X →ₗ[𝓗] fixedVectors (Representation.directSum σ) H) := by
  classical
  rw [(heckeHomDirectSumCopiesEquiv H σ).finrank_eq]
  exact finrank_fun_eq_card_mul (R := R)
    (M := X →ₗ[𝓗] fixedVectors (Representation.directSum σ) H) I

end DirectSumCopies

section QuotientCopies

variable {R G : Type*} [Field R] [Group G] (H : Subgroup G)
  {I Z : Type*} [Fintype I] {M : Z → Type*} [∀ z, AddCommGroup (M z)] [∀ z, Module R (M z)]
  {p : ∀ z, Submodule R (M z)} (σ : ∀ z, Representation R G (M z ⧸ p z))
  {X : Type*} [AddCommGroup X] [Module (LevelHeckeAlgebra R H) X]

/-- The form of `finrank_heckeHom_fixedVectors_directSum_copies` for representations on
quotient modules, whose direct sums carry the additive group structure
`quotientDirectSumAddCommGroup`. -/
theorem finrank_heckeHom_quotientDirectSumFixedVectors_copies :
    Module.finrank R (X →ₗ[LevelHeckeAlgebra R H]
        quotientDirectSumFixedVectors (fun q : I × Z => σ q.2) H) =
      Fintype.card I *
        Module.finrank R (X →ₗ[LevelHeckeAlgebra R H] quotientDirectSumFixedVectors σ H) :=
  finrank_heckeHom_fixedVectors_directSum_copies H σ

end QuotientCopies

end Langlands.Shimura.LevelHecke
