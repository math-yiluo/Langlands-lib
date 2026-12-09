import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor
import Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw

/-!
# The cover at one finite place inside the adelic cover

Let `j_v` be the inclusion of the local cover at a place `v` in the adelic cover of a restricted
product of central extensions (`RestrictedProductCocycleData.localEmbedding`). This module
collects the facts about `j_v` used to compare intertwining maps of the local principal series at
`v` with functions on the adelic cover.

* `RestrictedProductCocycleData.exists_eq_localCommutant_mul_localEmbedding`: every element `e` of the adelic
  cover is `y * j_v(x)` with `y` in `localCommutant v`, the elements commuting with the image of
  `j_v`; `exists_inv_mul_localEmbedding_mul`: conjugation by `e` acts on the image of `j_v` as
  conjugation by a local element.
* `infinite_kpNumberFieldAdelicProjection_localEmbedding`: for the tame levels of a number field,
  the image in `GL_r(𝔸_K)` of `j_v(x)` at a finite place `v` has trivial archimedean component;
  `kpNumberFieldAdelicProjection_localEmbedding_of_diagonal`: `j_w` carries an element over
  `diag(t)` to an element over the adelic diagonal matrix of one-place ideles.
* `kpParabolicTriple_inverseHalfModulus_of_diagonal`: the local inverse half modulus of the
  covered Borel subgroup at an element over `diag(t)` is `∏ i, |t i| ^ (-ρ i)`.
* `apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent`: left invariance under the lifted
  adelic unipotent radicals gives left invariance under `j_v` of the local lifted unipotent group.
* Weyl twists (`kpWeylTwist`) of a character of the centre of the covered torus:
  `conjugateCharacter_eq_kpWeylTwist` compares them with conjugate characters, and
  `kpWeylTwist_ne_of_norm_eq` separates two of them by absolute values.
* At a finite place `v` of a number field, with the Kazhdan–Patterson adelic cocycle data
  (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`) and `j_v =
  WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`:
  `kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent` (unipotent lifts),
  `kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding` (Weyl-conjugate characters),
  `borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal` (global half modulus `∏ |t i| ^ ρ i`)
  and `exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter` (the Weyl twists of a local
  character agreeing with an exceptional character through `j_v` are pairwise distinct on central
  elements mapped into the power-centre preimage).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function NumberField IsDedekindDomain Langlands.Global
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct NNReal

attribute [local instance] trivialCoefficientAction

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A)

/-- The set of elements of the adelic cover commuting with the whole image of the local cover at
`i`. -/
def localCommutant [DecidableEq ι] (i : ι) : Subgroup D.cocycle.Extension :=
  Subgroup.centralizer (Set.range (D.localEmbedding i))

theorem mem_localCommutant [DecidableEq ι] {i : ι} {y : D.cocycle.Extension} :
    y ∈ D.localCommutant i ↔ ∀ x, D.localEmbedding i x * y = y * D.localEmbedding i x := by
  simp [localCommutant, Subgroup.mem_centralizer_iff]

/-- **Splitting off one place.** Every element of the adelic cover is `y * j_i(x)` with `y`
commuting with the image of the local cover at `i`: write it as the image of a restricted family,
and let `y` be the image of the same family with its `i`-th coordinate replaced by `1`. -/
theorem exists_eq_localCommutant_mul_localEmbedding [DecidableEq ι] (i : ι) (e : D.cocycle.Extension) :
    ∃ y ∈ D.localCommutant i, ∃ x : (D.localCocycle i).Extension,
      e = y * D.localEmbedding i x ∧ x.right = e.right i := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨y', rfl⟩ := D.coverMap_surjective e
  let s := RestrictedProduct.mulSingleMonoidHom D.liftedLevel i (y' i)
  refine ⟨D.coverMap (y' * s⁻¹), ?_, y' i, ?_⟩
  · rw [mem_localCommutant]
    intro x
    change D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i x) * D.coverMap (y' * s⁻¹) =
      D.coverMap (y' * s⁻¹) * D.coverMap (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i x)
    rw [← map_mul, ← map_mul]
    congr 1
    apply RestrictedProduct.ext
    intro j
    change RestrictedProduct.mulSingle D.liftedLevel i x j * (y' j * (RestrictedProduct.mulSingle
        D.liftedLevel i (y' i) j)⁻¹) =
      (y' j * (RestrictedProduct.mulSingle D.liftedLevel i (y' i) j)⁻¹) *
        RestrictedProduct.mulSingle D.liftedLevel i x j
    by_cases h : j = i
    · subst h
      simp
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
  · refine ⟨?_, rfl⟩
    change D.coverMap y' = D.coverMap (y' * s⁻¹) * D.coverMap s
    rw [← map_mul, inv_mul_cancel_right]

/-- **Conjugating the local cover at one place.** Conjugation by an element `e` of the adelic
cover acts on the image of the local cover at `i` as conjugation by a local element lying over the
`i`-th coordinate of `e`. -/
theorem exists_inv_mul_localEmbedding_mul [DecidableEq ι] (i : ι) (e : D.cocycle.Extension) :
    ∃ x : (D.localCocycle i).Extension, x.right = e.right i ∧
      ∀ z, e⁻¹ * D.localEmbedding i z * e = D.localEmbedding i (x⁻¹ * z * x) := by
  obtain ⟨y, hy, x, rfl, hx⟩ := D.exists_eq_localCommutant_mul_localEmbedding i e
  refine ⟨x, hx, fun z => ?_⟩
  have hc := (D.mem_localCommutant.mp hy) z
  rw [map_mul, map_mul, map_inv, mul_inv_rev]
  calc (D.localEmbedding i x)⁻¹ * y⁻¹ * D.localEmbedding i z * (y * D.localEmbedding i x)
      = (D.localEmbedding i x)⁻¹ * (y⁻¹ * (D.localEmbedding i z * y)) *
          D.localEmbedding i x := by group
    _ = (D.localEmbedding i x)⁻¹ * D.localEmbedding i z * D.localEmbedding i x := by
        rw [hc, ← mul_assoc y⁻¹, inv_mul_cancel, one_mul]

end RestrictedProductCocycleData

section NumberField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The image in `GL_r(𝔸_K)` of an element of the local cover at a finite place, included in the
adelic cover, has trivial archimedean component. -/
theorem infinite_kpNumberFieldAdelicProjection_localEmbedding
    [DecidableEq (KTheory.NumberFieldPlace K)] (v : HeightOneSpectrum (𝓞 K))
    (x : (D.localCocycle (.inl v)).Extension) :
    AdelicGL.infinite K r (kpNumberFieldAdelicProjection D (D.localEmbedding (.inl v) x)) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  funext w
  change (kpNumberFieldAdelicProjection D (D.localEmbedding (.inl v) x) a b).1 w =
    (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing K)) a b w
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply]
  change (D.localEmbedding (.inl v) x).right (.inr w) a b = _
  rw [D.localEmbedding_right, RestrictedProduct.mulSingle_eq_of_ne _ _ (by simp), Units.val_one,
    Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

end NumberField

section Diagonal

open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

theorem kpAdeleEval_kpPlaceIdeleInclusion_self (w : KTheory.NumberFieldPlace K)
    (a : (KTheory.placeCompletion K w)ˣ) :
    kpAdeleEval w ((kpPlaceIdeleInclusion w a : Ideles K) : Adeles K) = a := by
  change (kpNumberFieldAdeleEquiv (K := K)).symm (kpNumberFieldAdeleEquiv
    (RestrictedProduct.mulSingle (fun q => (kpNumberFieldIntegralRings (K := K) q).toSubmonoid) w
      a.val)) w = _
  rw [RingEquiv.symm_apply_apply, RestrictedProduct.mulSingle_eq_same]

theorem kpAdeleEval_kpPlaceIdeleInclusion_of_ne {u w : KTheory.NumberFieldPlace K} (h : u ≠ w)
    (a : (KTheory.placeCompletion K w)ˣ) :
    kpAdeleEval u ((kpPlaceIdeleInclusion w a : Ideles K) : Adeles K) = 1 := by
  change (kpNumberFieldAdeleEquiv (K := K)).symm (kpNumberFieldAdeleEquiv
    (RestrictedProduct.mulSingle (fun q => (kpNumberFieldIntegralRings (K := K) q).toSubmonoid) w
      a.val)) u = _
  rw [RingEquiv.symm_apply_apply, RestrictedProduct.mulSingle_eq_of_ne _ _ h]

/-- An element of the local cover at a place `w` lying over the diagonal matrix of `t` is carried
by `j_w` to an element lying over the adelic diagonal matrix of the one-place ideles of the
entries of `t`. -/
theorem kpNumberFieldAdelicProjection_localEmbedding_of_diagonal (w : KTheory.NumberFieldPlace K)
    (x : (D.localCocycle w).Extension) (t : Fin r → (KTheory.placeCompletion K w)ˣ)
    (hx : (x.right : Matrix (Fin r) (Fin r) (KTheory.placeCompletion K w)) =
      Matrix.diagonal fun i => (t i : KTheory.placeCompletion K w)) :
    kpNumberFieldAdelicProjection D (D.localEmbedding w x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        fun i => kpPlaceIdeleInclusion w (t i) := by
  apply kpAdelicGL_ext
  intro u
  by_cases hu : u = w
  · subst hu
    rw [kpAdelicGLEval_projection_localEmbedding_self]
    apply Units.ext
    ext a b
    rw [hx, kpAdelicGLEval_apply_val, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        kpAdeleEval_kpPlaceIdeleInclusion_self]
    · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab, map_zero]
  · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D hu]
    apply Units.ext
    ext a b
    rw [kpAdelicGLEval_apply_val, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, kpAdeleEval_kpPlaceIdeleInclusion_of_ne hu, Units.val_one,
        Matrix.one_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hab, map_zero, Units.val_one, Matrix.one_apply_ne hab]

end Diagonal

section HalfModulus

open GeneralLinear (BlockShape)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The square root of the product of `a i / a j` over the pairs `i < j` of positive reals is
`∏ i, a i ^ ρ i`, with `ρ` the half sum of the positive roots of `GL_r`. -/
theorem sqrt_prod_Ioi_div_eq_prod_rpow_borelRho {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) :
    Real.sqrt (∏ i, ∏ j ∈ Finset.Ioi i, a i / a j) =
      ∏ i, a i ^ PrimitiveAdelicHeight.borelRho r i := by
  rw [Real.sqrt_eq_rpow]
  have hpos : 0 < ∏ i, ∏ j ∈ Finset.Ioi i, a i / a j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => div_pos (ha i) (ha j)
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hpos _)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _)
  rw [Real.log_rpow hpos, Real.log_prod (fun i _ =>
    (Finset.prod_pos fun j _ => div_pos (ha i) (ha j)).ne'),
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha i) _).ne')]
  simp_rw [Real.log_prod (fun j _ => (div_pos (ha _) (ha j)).ne'),
    Real.log_div (ha _).ne' (ha _).ne', Real.log_rpow (ha _)]
  rw [PrimitiveAdelicHeight.sum_positiveRoots, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The root product of the identity permutation is the product of `|t i| / |t j|` over the pairs
`i < j`. -/
theorem coe_upperRootProduct_one {r : ℕ} (t : Fin r → Fˣ) :
    ((GeneralLinear.upperRootProduct F 1 t : ℝ≥0) : ℝ) =
      ∏ i, ∏ j ∈ Finset.Ioi i,
        (((LocalFieldData.ofInstances F).normalizedAbsUnits (t i) : ℝ≥0) : ℝ) /
          (((LocalFieldData.ofInstances F).normalizedAbsUnits (t j) : ℝ≥0) : ℝ) := by
  classical
  set G : Fin r → Fin r → ℝ := fun i j =>
    (((LocalFieldData.ofInstances F).normalizedAbsUnits (t i) : ℝ≥0) : ℝ) /
      (((LocalFieldData.ofInstances F).normalizedAbsUnits (t j) : ℝ≥0) : ℝ) with hG
  have hA : ∏ i, ∏ j ∈ Finset.Ioi i, G i j =
      ∏ p : Fin r × Fin r, if p.1 < p.2 then G p.1 p.2 else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [hA, ← Finset.prod_filter, GeneralLinear.upperRootProduct, Units.coe_prod, NNReal.coe_prod]
  rw [Finset.prod_subtype (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2)
    (p := fun ab : Fin r × Fin r => ab.1 < ab.2 ∧ (1 : Equiv.Perm (Fin r))⁻¹ ab.1 <
      (1 : Equiv.Perm (Fin r))⁻¹ ab.2) (fun p => by simp) (fun p => G p.1 p.2)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Units.val_div_eq_div_val, NNReal.coe_div]

/-- **The local half modulus on the covered torus.** At an element of the covered diagonal torus
lying over `diag(t)`, the inverse square root of the Haar modulus of the lifted unipotent radical
is `∏ i, |t i| ^ (-ρ i)`, for `r ≠ 0`. -/
theorem kpParabolicTriple_inverseHalfModulus_of_diagonal {r n : ℕ} (hr : r ≠ 0)
    {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (l : leviPreimage (BlockShape.singletons r) σ) (t : Fin r → Fˣ)
    (ht : ((projection σ l.val : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (t i : F)) :
    letI := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    ((kpParabolicTriple σ D hn (BlockShape.singletons r)).inverseHalfModulus l : ℂ) =
      (((∏ i, (((LocalFieldData.ofInstances F).normalizedAbsUnits (t i) : ℝ≥0) : ℝ) ^
        PrimitiveAdelicHeight.borelRho r i : ℝ) : ℂ))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  let := D.topology
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  refine (ClosedSemidirect.Triple.inverseHalfModulus_apply
    (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1))) l).trans ?_
  have hmod : ((kpParabolicTriple σ D hn (BlockShape.singletons (m + 1))).modulus l : ℝ≥0) =
      (kpTorusModulus σ D hn l : ℝ≥0) := rfl
  rw [hmod, kpTorusModulus_eq hn l t ht, Real.coe_sqrt, coe_upperRootProduct_one,
    sqrt_prod_Ioi_div_eq_prod_rpow_borelRho _ fun i => NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (Units.ne_zero _))]

end HalfModulus

section Unipotent

open Langlands.Covering.GenuineAutomorphic
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (hA : ∀ a : A, a ^ n = 1)

/-- A function on the adelic cover that is left invariant under the lifts of the adelic block
unipotent radicals is left invariant under the canonical lift of the local upper unipotent group at
every place. -/
theorem apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent
    (L : ∀ {a b : ℕ}, a + b = r → (AdelicBlockUnipotent K a b →* D.cocycle.Extension))
    (hL : ∀ {a b : ℕ} (h : a + b = r), IsUnipotentLift (kpNumberFieldAdelicProjection D) h (L h))
    {f : D.cocycle.Extension → ℂ}
    (hf : ∀ {a b : ℕ} (h : a + b = r) (x : AdelicBlockUnipotent K a b) (e : D.cocycle.Extension),
      f (L h x * e) = f e)
    (v : KTheory.NumberFieldPlace K) {y : (D.localCocycle v).Extension}
    (hy : y ∈ kpLocalLiftedUnipotent D hA v) (e : D.cocycle.Extension) :
    f (D.localEmbedding v y * e) = f e := by
  let P : Submonoid (D.localCocycle v).Extension :=
    { carrier := {y | ∀ e, f (D.localEmbedding v y * e) = f e}
      one_mem' := fun e => by simp
      mul_mem' := fun {y₁ y₂} h₁ h₂ e => by
        change f (D.localEmbedding v (y₁ * y₂) * e) = f e
        rw [map_mul, mul_assoc, h₁, h₂] }
  refine kpLocalLiftedUnipotent_le_of_blockUnipotent D hA v P (fun hab C e => ?_) hy e
  rw [localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D hA v hab (hL hab) C]
  exact hf hab _ e

end Unipotent

section WeylTwist

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A]

/-- The value of a Weyl twist at `z` is the value of the character at an element of the centre
of the covered torus with underlying element `g⁻¹ z g`. -/
theorem exists_kpWeylTwist_apply_eq (σ : CentralTwoCocycle (GeneralLinear r F) A)
    {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (Q : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ) →* ℂˣ)
    (z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ)) :
    ∃ z' : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ),
      z'.1.1 = g⁻¹ * z.1.1 * g ∧ kpWeylTwist σ hg Q z = Q z' :=
  ⟨_, rfl, rfl⟩

/-- **Weyl twists and conjugate characters.** Let `j` be a map from the cover to a group `E`,
`M ≤ E` a subgroup, `ω₁` the conjugate of a character `ω` of `M` by `x ∈ E`, and `Q` a character
of the centre of the covered torus agreeing with `ω` through `j`. If conjugation by `x` acts on the
image of `j` as conjugation by a lift `g'` of the permutation matrix of `w`, then `ω₁` agrees
through `j` with the `w`-twist of `Q`. -/
theorem conjugateCharacter_eq_kpWeylTwist (σ : CentralTwoCocycle (GeneralLinear r F) A)
    {E : Type*} [Group E] (j : σ.Extension → E) {M : Subgroup E} (ω ω₁ : M →* ℂˣ) {x : E}
    (hω₁ : Langlands.Covering.GenuineAutomorphic.IsConjugateCharacter x ω ω₁)
    (Q : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ) →* ℂˣ)
    (hQ : ∀ (z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ))
      (hz : j z.1.1 ∈ M), Q z = ω ⟨_, hz⟩)
    {g g' : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (hg' : projection σ g' = GeneralLinear.permutation r F w)
    (hconj : ∀ y, x⁻¹ * j y * x = j (g'⁻¹ * y * g'))
    (z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ))
    (hz : j z.1.1 ∈ M) :
    ω₁ ⟨_, hz⟩ = kpWeylTwist σ hg Q z := by
  obtain ⟨z', hcoe, h3⟩ := exists_kpWeylTwist_apply_eq σ hg' Q z
  have hA : x⁻¹ * j z.1.1 * x ∈ M :=
    SetLike.mem_coe.mp
      ((Subgroup.mem_set_normalizer_iff''.mp hω₁.1 _).mp (SetLike.mem_coe.mpr hz))
  have hz' : j z'.1.1 ∈ M := by
    rw [hcoe, ← hconj]
    exact hA
  have hm : ((⟨_, hz'⟩ : M) : E) = x⁻¹ * j z.1.1 * x := by
    change j z'.1.1 = _
    rw [hcoe, hconj]
  rw [kpWeylTwist_eq σ hg hg' Q, h3, hQ z' hz']
  exact hω₁.apply_eq hm

/-- The Weyl twist at a central element of the covered torus over `diag(t)` is the value of the
character at a central element over `diag(t ∘ w)`. -/
theorem exists_kpWeylTwist_apply_eq_of_diagonal (σ : CentralTwoCocycle (GeneralLinear r F) A)
    {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (Q : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ) →* ℂˣ)
    (z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ))
    {t : Fin r → Fˣ}
    (hz : ((projection σ z.1.1 : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (t i : F)) :
    ∃ z' : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ),
      ((projection σ z'.1.1 : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
        Matrix.diagonal (fun i => (t (w i) : F)) ∧ kpWeylTwist σ hg Q z = Q z' := by
  obtain ⟨z', hcoe, h⟩ := exists_kpWeylTwist_apply_eq σ hg Q z
  refine ⟨z', ?_, h⟩
  rw [hcoe, map_mul, map_mul, map_inv, hg]
  exact GeneralLinear.permutation_inv_conj_diagonal F w hz

/-- Every `n`-th power of a diagonal matrix lifts to the centre of the covered torus. -/
theorem exists_center_leviPreimage_of_diagonal_pow {n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (b : Fin r → Fˣ) :
    ∃ z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ),
      ((projection σ z.1.1 : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
        Matrix.diagonal fun i => ((b i ^ n : Fˣ) : F) := by
  obtain ⟨x, hx⟩ := NormalizedTwoCocycle.Extension.projection_surjective σ (torusDiagonal F r b)
  let xN : leviPreimage (GeneralLinear.BlockShape.singletons r) σ :=
    ⟨x, mem_leviPreimage_singletons_of_projection_eq σ hx⟩
  refine ⟨⟨xN ^ n, pow_mem_center_leviPreimage_singletons σ xN⟩, ?_⟩
  change ((projection σ (x ^ n) : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) = _
  rw [map_pow, hx, ← map_pow]
  exact GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val F (b ^ n)

/-- **Separating two Weyl twists by absolute values.** Let `z` be a central element of the covered
torus over `diag(t)`. If, for every permutation `u`, the character `Q` has absolute value `f u` at
every central element over `diag(t ∘ u)`, then the `w`- and `w'`-twists of `Q` differ at `z` as soon
as `f w ≠ f w'`. -/
theorem kpWeylTwist_ne_of_norm_eq (σ : CentralTwoCocycle (GeneralLinear r F) A)
    {g g' : σ.Extension} {w w' : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w)
    (hg' : projection σ g' = GeneralLinear.permutation r F w')
    (Q : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ) →* ℂˣ)
    (z : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ))
    {t : Fin r → Fˣ}
    (hz : ((projection σ z.1.1 : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal fun i => (t i : F))
    (f : Equiv.Perm (Fin r) → ℝ)
    (hQ : ∀ (u : Equiv.Perm (Fin r))
      (z' : Subgroup.center (leviPreimage (GeneralLinear.BlockShape.singletons r) σ)),
      ((projection σ z'.1.1 : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
        Matrix.diagonal (fun i => (t (u i) : F)) → ‖((Q z' : ℂˣ) : ℂ)‖ = f u)
    (hf : f w ≠ f w') :
    kpWeylTwist σ hg Q z ≠ kpWeylTwist σ hg' Q z := by
  obtain ⟨z₁, hz₁, h₁⟩ := exists_kpWeylTwist_apply_eq_of_diagonal σ hg Q z hz
  obtain ⟨z₂, hz₂, h₂⟩ := exists_kpWeylTwist_apply_eq_of_diagonal σ hg' Q z hz
  rw [h₁, h₂]
  intro h
  exact hf ((hQ w z₁ hz₁).symm.trans
    ((congrArg (fun q : ℂˣ => ‖(q : ℂ)‖) h).trans (hQ w' z₂ hz₂)))

end WeylTwist

section FinitePlace

open Langlands.Covering.GenuineAutomorphic
open GeneralLinear (BlockShape)
open ClosedSemidirect (Triple)
open KTheory GlobalClassFieldTheory.Reciprocity
open scoped Classical

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val) (v : HeightOneSpectrum (𝓞 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

theorem kpFinitePlaceAdelicEmbedding_apply (x : (σv).Extension) :
    WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x =
      (D₀).localEmbedding (.inl v) ((Φv).symm x) :=
  rfl

theorem kpFinitePlaceCoverEquiv_symm_right (x : (σv).Extension) :
    ((Φv).symm x).right = x.right := by
  rw [← WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs ((Φv).symm x),
    MulEquiv.apply_symm_apply]

/-- The local cover equivalence at `v` carries the lifted unipotent radical of the covered Borel
subgroup to the canonical lift of the upper unipotent group in the coordinates of the adelic
cocycle data. Both are homomorphic sections over the upper unipotent group, which are unique. -/
theorem kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent
    (Dv : LocalSplitData (projection σv)) {u : (σv).Extension}
    (hu : u ∈ @Triple.U _ _ Dv.topology
      (kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v) (BlockShape.singletons r))) :
    (Φv).symm u ∈ kpLocalLiftedUnipotent D₀
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) (.inl v) := by
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  change u ∈ (kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) (BlockShape.singletons r)).range
    at hu
  obtain ⟨a, rfl⟩ := hu
  let q := projection ((D₀).localCocycle (.inl v))
  have hF : (n : KTheory.placeCompletion K (.inl v)) ≠ 0 := kpFinitePlace_natCast_ne_zero v
  let inst := blockUnipotentSplitting (BlockShape.singletons r) n hF q
    (NormalizedTwoCocycle.Extension.projection_surjective _)
    ((D₀).localCocycle (.inl v)).ker_projection_le_center
    (((D₀).localCocycle (.inl v)).ker_projection_pow n hA)
  let s₁ : {s : (BlockShape.singletons r).unipotentSubgroup (KTheory.placeCompletion K (.inl v)) →*
      ((D₀).localCocycle (.inl v)).Extension // ∀ a, q (s a) = a.val} :=
    ⟨(Φv).symm.toMonoidHom.comp
        (kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) (BlockShape.singletons r)),
      fun a => by
        change ((Φv).symm _).right = _
        rw [kpFinitePlaceCoverEquiv_symm_right]
        exact projection_kpRadicalSection σv (kpFinitePlace_natCast_ne_zero v) _ a⟩
  let s₂ : {s : (BlockShape.singletons r).unipotentSubgroup (KTheory.placeCompletion K (.inl v)) →*
      ((D₀).localCocycle (.inl v)).Extension // ∀ a, q (s a) = a.val} :=
    ⟨(kpLocalUpperUnipotentLift D₀ hA (.inl v)).comp (Subgroup.inclusion
        ((BlockShape.singletons r).unipotentSubgroup_le_upperUnipotent
          (F := KTheory.placeCompletion K (.inl v)))),
      fun a => projection_kpLocalUpperUnipotentLift D₀ hA (.inl v) _⟩
  have key : s₁ = s₂ := (inst.uniq s₁).trans (inst.uniq s₂).symm
  exact ⟨_, (congrArg (fun s => s.val a) key).symm⟩

/-- The rational permutation matrix of `w`, evaluated at the place `v`, is the permutation matrix
of `w` over the completion. -/
theorem kpAdelicGLEval_rational_permGL (w : Equiv.Perm (Fin r)) :
    kpAdelicGLEval r (.inl v) (AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w)) =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion w := by
  apply Units.ext
  ext a b
  rw [kpAdelicGLEval_apply_val, AdelicGL.rational_apply, GeneralLinear.permutation_entry]
  change kpAdeleEval _ (algebraMap K (Adeles K) (GroupScheme.GeneralLinear.permMatrix K w a b)) = _
  simp only [GroupScheme.GeneralLinear.permMatrix, Matrix.of_apply, eq_comm (a := a)]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- **Conjugating `j_v` by a rational Weyl element.** Conjugation by the lift `σ(w)` of a
rational permutation matrix acts on the image of `j_v` as conjugation by a lift of the permutation
matrix of `w` in the local cover. -/
theorem exists_kpFinitePlaceAdelicEmbedding_conj
    (σ : RationalGL K r →* (D₀).cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    (w : Equiv.Perm (Fin r)) :
    ∃ g : (σv).Extension,
      projection σv g = GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion w ∧
      ∀ z, (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
          WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z *
          σ (GroupScheme.GeneralLinear.permGL K w) =
        WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs (g⁻¹ * z * g) := by
  obtain ⟨x, hx, hconj⟩ :=
    (D₀).exists_inv_mul_localEmbedding_mul (.inl v) (σ (GroupScheme.GeneralLinear.permGL K w))
  refine ⟨Φv x, ?_, fun z => ?_⟩
  · rw [NormalizedTwoCocycle.Extension.projection_apply,
      WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right, hx,
      ← kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph, ← kpNumberFieldAdelicProjection_apply,
      hσ]
    exact kpAdelicGLEval_rational_permGL v w
  · rw [kpFinitePlaceAdelicEmbedding_apply, kpFinitePlaceAdelicEmbedding_apply, hconj]
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]

/-- **The Weyl-conjugate character on the image of `j_v`.** Let `Q` be a character of the centre of
the local covered torus that agrees through `j_v` with a character `ω` of the power-centre
preimage `M`, and let `ω₁` be the conjugate of `ω` by the lift `σ(w)` of a rational permutation
matrix. Then `ω₁` agrees through `j_v` with the `w`-twist of `Q`. -/
theorem kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding
    (σ : RationalGL K r →* (D₀).cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    (ω ω₁ : kpPowerCenterPreimage D₀ c →* ℂˣ) {w : Equiv.Perm (Fin r)}
    (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁)
    (Q : Subgroup.center (leviPreimage (BlockShape.singletons r) σv) →* ℂˣ)
    (hQ : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
        kpPowerCenterPreimage D₀ c), Q z = ω ⟨_, hz⟩)
    {g : (σv).Extension}
    (hg : projection σv g = GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion w)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
    (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
      kpPowerCenterPreimage D₀ c) :
    ω₁ ⟨_, hz⟩ = kpWeylTwist σv hg Q z := by
  obtain ⟨g', hg', hconj⟩ := exists_kpFinitePlaceAdelicEmbedding_conj hζ c hc ρ hJ s hs v σ hσ w
  have key := conjugateCharacter_eq_kpWeylTwist σv (E := (D₀).cocycle.Extension)
    (M := kpPowerCenterPreimage D₀ c) (x := σ (GroupScheme.GeneralLinear.permGL K w))
    ⇑(WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs) ω ω₁ hω₁ Q hQ hg hg'
  -- The two products below live in the same group but carry the ring structure of the completion
  -- through different instance paths; `congr 1` compares them argument by argument.
  refine key (fun y => (hconj y).trans ?_) z hz
  congr 1

/-- The idele norm of the one-place idele at `v` of a unit `a` of the completion is the normalized
absolute value of `a`. -/
theorem coe_full_kpPlaceIdeleInclusion_inl (a : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ) :
    ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) a) : ℝ≥0) : ℝ) =
      (((LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K v).Completion).normalizedAbsUnits
        a : ℝ≥0) : ℝ) := by
  have h := congrArg
    (fun χ : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ →* ℂˣ => ((χ a : ℂˣ) : ℂ))
    (kpAbsoluteValueCharacter_finiteCompletion v)
  simp only [kpAbsoluteValueCharacter_apply] at h
  change _ = ((HeckeCharacter.normPower K 1).finiteComponent v
    (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) : ℂ) at h
  rw [HeckeCharacter.normPower_finiteComponent, one_mul, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr (Units.ne_zero _))] at h
  have hinc : kpPlaceIdeleInclusion (.inl v) a =
      finiteIdeleInclusion K v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) :=
    kpPlaceIdeleInclusion_inl v a
  rw [hinc, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion,
    LocalFieldData.normalizedAbsUnits_coe,
    Langlands.BaseChange.GeneralLinearActual.normalizedAbs_ofInstances]
  exact (Complex.ofReal_injective h).symm

/-- **The global half modulus on the image of `j_v`.** At the image under `j_v` of an element of
the local cover lying over `diag(t)`, the half modulus of the adelic Borel subgroup is
`∏ i, |t i| ^ ρ i`, with the normalized absolute value of the completion at `v`. -/
theorem borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal (x : (σv).Extension)
    (t : Fin r → ((HeightOneSpectrum.adicAbv K v).Completion)ˣ)
    (hx : ((projection σv x : GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :
      Matrix (Fin r) (Fin r) (HeightOneSpectrum.adicAbv K v).Completion) =
        Matrix.diagonal fun i => (t i : (HeightOneSpectrum.adicAbv K v).Completion))
    (hB : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x ∈
      borelPreimage (kpNumberFieldAdelicProjection D₀)) :
    (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨_, hB⟩ : ℂ) =
      ((∏ i, (((LocalFieldData.ofInstances (HeightOneSpectrum.adicAbv K v).Completion).normalizedAbsUnits
        (t i) : ℝ≥0) : ℝ) ^ PrimitiveAdelicHeight.borelRho r i : ℝ) : ℂ) := by
  have hp := kpNumberFieldAdelicProjection_localEmbedding_of_diagonal D₀ (.inl v) ((Φv).symm x) t
    (by rw [kpFinitePlaceCoverEquiv_symm_right]; exact hx)
  rw [borelHalfModulus_of_map_eq_diagonal hB hp]
  simp_rw [coe_full_kpPlaceIdeleInclusion_inl]

/-- Some unit of the completion at `v` has a one-place idele of idele norm different from one,
for instance a uniformizer. -/
theorem exists_coe_full_kpPlaceIdeleInclusion_inl_ne_one :
    ∃ a : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ,
      ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) a) : ℝ≥0) : ℝ) ≠ 1 := by
  refine ⟨kpFiniteUniformizer v, ?_⟩
  have hinc : kpPlaceIdeleInclusion (.inl v) (kpFiniteUniformizer v) =
      finiteIdeleInclusion K v
        (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (kpFiniteUniformizer v)) :=
    kpPlaceIdeleInclusion_inl v _
  rw [hinc, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, kpFiniteUniformizer_map,
    HeckeEulerProduct.norm_uniformizerUnit v]
  have h : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact (inv_lt_one_of_one_lt₀ h).ne

/-- **An exceptional character on the image under `j_v` of an `n`-th power.** The image under
`j_v` of an element of the local cover over `diag(t i ^ n)` lies in the power-centre preimage, and
a character `ω` with real exponent `l` has absolute value `∏ i, (|t i| ^ n) ^ l i` there, where
`|t i|` is the idele norm of the one-place idele of `t i` at `v`. -/
theorem exists_mem_kpPowerCenterPreimage_norm_of_diagonal_pow
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D₀ c ω l)
    (x : (σv).Extension) (t : Fin r → ((HeightOneSpectrum.adicAbv K v).Completion)ˣ)
    (hx : ((projection σv x : GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :
      Matrix (Fin r) (Fin r) (HeightOneSpectrum.adicAbv K v).Completion) =
        Matrix.diagonal fun i => ((t i ^ n : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ) :
          (HeightOneSpectrum.adicAbv K v).Completion)) :
    ∃ hmem : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x ∈
        kpPowerCenterPreimage D₀ c,
      ‖((ω ⟨_, hmem⟩ : ℂˣ) : ℂ)‖ =
        ∏ i, (((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) (t i)) : ℝ≥0) : ℝ) ^ n) ^
          l i := by
  have hp := kpNumberFieldAdelicProjection_localEmbedding_of_diagonal D₀ (.inl v)
    ((Φv).symm x) (fun i => t i ^ n)
    (by rw [kpFinitePlaceCoverEquiv_symm_right]; exact hx)
  have hpow : (fun i => kpPlaceIdeleInclusion (.inl v) (t i ^ n)) =
      (fun i => kpPlaceIdeleInclusion (.inl v) (t i)) ^ n := by
    funext i
    exact map_pow (kpPlaceIdeleInclusion (.inl v)) (t i) n
  rw [hpow] at hp
  have hmem : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x ∈
      kpPowerCenterPreimage D₀ c := by
    change kpNumberFieldAdelicProjection D₀ ((D₀).localEmbedding (.inl v) ((Φv).symm x)) ∈
      kpPowerCenterImage K r n c
    rw [hp]
    exact diagonalMatrixUnits_pow_mem_kpPowerCenterImage c _
  refine ⟨hmem, ?_⟩
  rw [hl ⟨_, hmem⟩ _ hp]
  simp only [Pi.pow_apply, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]

/-- **Separation of Weyl twists at `v`.** Let `ω` be an exceptional character of the power-centre
preimage with real exponent `l`, and `Q` a character of the centre of the local covered torus
agreeing with `ω` through `j_v`. For distinct permutations `w ≠ w'` with lifts `g, g'` in the local
cover, there is a central element `z` of the covered torus, lying over a diagonal matrix and with
`j_v(z)` in the power-centre preimage, at which the `w`- and `w'`-twists of `Q` differ. -/
theorem exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) {l : Fin r → ℝ}
    (hω : IsKPAdelicExceptionalCharacter D₀ c ω) (hl : IsKPEisensteinExponent D₀ c ω l)
    (Q : Subgroup.center (leviPreimage (BlockShape.singletons r) σv) →* ℂˣ)
    (hQ : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
        kpPowerCenterPreimage D₀ c), Q z = ω ⟨_, hz⟩)
    {w w' : Equiv.Perm (Fin r)} (hww : w ≠ w') {g g' : (σv).Extension}
    (hg : projection σv g =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion w)
    (hg' : projection σv g' =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion w') :
    ∃ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (t : Fin r → ((HeightOneSpectrum.adicAbv K v).Completion)ˣ),
      ((projection σv z.1.1 : GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :
        Matrix (Fin r) (Fin r) (HeightOneSpectrum.adicAbv K v).Completion) =
          Matrix.diagonal (fun i => (t i : (HeightOneSpectrum.adicAbv K v).Completion)) ∧
      WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
        kpPowerCenterPreimage D₀ c ∧
      kpWeylTwist σv hg Q z ≠ kpWeylTwist σv hg' Q z := by
  -- The proof is assembled in term mode: tactics re-checking the type of the goal (`obtain`,
  -- `rw`) compare the two ring structures of the completion carried by `σv` and are slow here.
  have hlinj : Function.Injective l := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hω.natCast_mul_sub_eq hl h.le
      have h2 : (i.val : ℝ) < j.val := by exact_mod_cast h
      rw [hij, sub_self, mul_zero] at h1
      linarith
    · have h1 := hω.natCast_mul_sub_eq hl h.le
      have h2 : (j.val : ℝ) < i.val := by exact_mod_cast h
      rw [hij, sub_self, mul_zero] at h1
      linarith
  have hk : ∃ k, w⁻¹ k ≠ w'⁻¹ k := by
    by_contra h
    push Not at h
    exact hww (inv_injective (Equiv.ext h))
  refine Exists.elim hk fun k hk => ?_
  refine Exists.elim (exists_coe_full_kpPlaceIdeleInclusion_inl_ne_one v) fun a ha => ?_
  refine Exists.elim (exists_center_leviPreimage_of_diagonal_pow σv (Pi.mulSingle k a))
    fun z hz => ?_
  have hX0 : 0 < ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) a) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K _).ne_zero)
  refine ⟨z, _, hz,
    (exists_mem_kpPowerCenterPreimage_norm_of_diagonal_pow hζ c hc ρ hJ s hs v ω hl z.1.1
      (Pi.mulSingle k a) hz).1,
    kpWeylTwist_ne_of_norm_eq σv hg hg' Q z hz
      (fun u => ((((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) a) : ℝ≥0) : ℝ) ^
        n) ^ l (u⁻¹ k))) ?_ ?_⟩
  · intro u z' hz'
    refine Exists.elim (exists_mem_kpPowerCenterPreimage_norm_of_diagonal_pow hζ c hc ρ hJ s hs v
      ω hl z'.1.1 _ hz') fun hmem hnorm => ?_
    refine (congrArg (fun q : ℂˣ => ‖(q : ℂ)‖) (hQ z' hmem)).trans (hnorm.trans ?_)
    rw [Finset.prod_eq_single (u⁻¹ k)]
    · have hu : u (u⁻¹ k) = k := Equiv.Perm.eq_inv_iff_eq.mp rfl
      rw [hu, Pi.mulSingle_eq_same]
    · intro i _ hi
      have hui : u i ≠ k := fun h => hi (Equiv.Perm.eq_inv_iff_eq.mpr h)
      rw [Pi.mulSingle_eq_of_ne hui]
      change (((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) 1) : ℝ≥0) : ℝ) ^ n) ^
        l i = 1
      simp only [map_one, Units.val_one, NNReal.coe_one, one_pow, Real.one_rpow]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro h
    have hXn : ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v) a) : ℝ≥0) : ℝ) ^ n ≠
        1 := fun h' => ha ((pow_eq_one_iff_of_nonneg hX0.le (NeZero.ne n)).mp h')
    exact hk (hlinj ((Real.rpow_right_inj (pow_pos hX0 n) hXn).mp h))

end FinitePlace

end Langlands.KazhdanPatterson
