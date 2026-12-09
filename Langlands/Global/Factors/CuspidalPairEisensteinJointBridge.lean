import Langlands.Global.Factors.CuspidalPairEisensteinJointRealization
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanSection
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointCompactExpansion

/-! # Bridges between adelic slices and joint archimedean coefficients -/

noncomputable section

universe u v

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

/-! ### Compact-stable finite-dimensional supports of joint coefficients -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear

section Support

variable {𝕜 : Type} [RCLike 𝕜]

/-- The orbit of a compact-finite vector of a block under the compact group spans a
finite-dimensional space. -/
theorem finiteDimensional_gkRep_orbit {n : ℕ} (ρ : Block 𝕜 n) (v : ρ.KFinite) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin n) 𝕜 =>
      ρ.gkRep k v)) := by
  let E := Submodule.span ℂ (Set.range fun k : unitaryCompact 𝕜 n =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n 𝕜) (k : Langlands.GeneralLinear n 𝕜)
      (v : Langlands.GeneralLinear n 𝕜 → ℂ))
  have hE : FiniteDimensional ℂ E := v.2.2
  have hle : (Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin n) 𝕜 =>
      ρ.gkRep k v)).map ρ.KFinite.subtype ≤ E := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨Unitary.toUnits k, k.prop⟩, rfl⟩
  have := Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective ρ.KFinite.subtype ρ.KFinite.injective_subtype _).symm

variable {N : ℕ} {B : BlockShape N}

attribute [local instance] leviCoefficientsAddCommGroup

/-- The orbit of a Levi coefficient under the compact Levi spans a finite-dimensional space. -/
theorem finiteDimensional_compactAction_orbit (π : Blocks 𝕜 B) (v : LeviCoefficients π) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun q => compactAction π q v)) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    let O : ∀ j, Submodule ℂ (π j).KFinite := fun j =>
      Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin (B.size j)) 𝕜 =>
        (π j).gkRep k (f j))
    have : ∀ j, FiniteDimensional ℂ (O j) := fun j => finiteDimensional_gkRep_orbit (π j) (f j)
    have hle : Submodule.span ℂ (Set.range fun q =>
        compactAction π q (c • PiTensorProduct.tprod ℂ f)) ≤
        LinearMap.range (PiTensorProduct.map fun j => (O j).subtype) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      refine ⟨c • PiTensorProduct.tprod ℂ fun j =>
        (⟨(π j).gkRep (unitaryCompactMatrix 𝕜 (B.size j) (q j)) (f j),
          Submodule.subset_span ⟨_, rfl⟩⟩ : O j), ?_⟩
      simp only [map_smul, PiTensorProduct.map_tprod, Submodule.subtype_apply, compactAction,
        MonoidHom.coe_mk, OneHom.coe_mk]
    exact Submodule.finiteDimensional_of_le hle
  | add x y hx hy =>
    have hle : Submodule.span ℂ (Set.range fun q => compactAction π q (x + y)) ≤
        Submodule.span ℂ (Set.range fun q => compactAction π q x) ⊔
          Submodule.span ℂ (Set.range fun q => compactAction π q y) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      change compactAction π q (x + y) ∈ _
      rw [map_add]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨q, rfl⟩)
        (Submodule.subset_span ⟨q, rfl⟩)
    exact Submodule.finiteDimensional_of_le hle

variable {ι : Type*} {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)] {π : ∀ i, Blocks (𝕜 i) B}
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Enlarging the subspaces enlarges the range of the tensor inclusion. -/
theorem range_lTensor_map_mono {V V' : ∀ i, Submodule ℂ (LeviCoefficients (π i))}
    (h : ∀ i, V i ≤ V' i) :
    LinearMap.range (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype)) ≤
      LinearMap.range (LinearMap.lTensor W (PiTensorProduct.map fun i => (V' i).subtype)) := by
  have he : (PiTensorProduct.map fun i => (V i).subtype) =
      (PiTensorProduct.map fun i => (V' i).subtype) ∘ₗ
        PiTensorProduct.map fun i => Submodule.inclusion (h i) := by
    rw [← PiTensorProduct.map_comp]
    rfl
  rw [he, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- An operator on the first factor preserves the range of a tensor inclusion in the second. -/
theorem rTensor_mem_range_lTensor {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (f : W →ₗ[ℂ] W) (g : Y →ₗ[ℂ] X) {x : W ⊗[ℂ] X}
    (hx : x ∈ LinearMap.range (LinearMap.lTensor W g)) :
    LinearMap.rTensor X f x ∈ LinearMap.range (LinearMap.lTensor W g) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨LinearMap.rTensor Y f y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- **Compact-stable supports.** Finitely many joint coefficients lie in `W ⊗ ⨂_i V_i` for
finite-dimensional subspaces `V_i` of the Levi coefficients stable under the compact Levi. -/
theorem exists_compactStable_support (s : Finset (W ⊗[ℂ] (⨂[ℂ] i, LeviCoefficients (π i)))) :
    ∃ V : ∀ i, Submodule ℂ (LeviCoefficients (π i)), (∀ i, FiniteDimensional ℂ (V i)) ∧
      (∀ i q, ∀ v ∈ V i, compactAction (π i) q v ∈ V i) ∧
      ∀ x ∈ s, x ∈ LinearMap.range
        (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype)) := by
  classical
  let Good : (W ⊗[ℂ] (⨂[ℂ] i, LeviCoefficients (π i))) → Prop := fun x =>
    ∃ V : ∀ i, Submodule ℂ (LeviCoefficients (π i)), (∀ i, FiniteDimensional ℂ (V i)) ∧
      (∀ i q, V i ≤ (V i).comap (compactAction (π i) q)) ∧
      x ∈ LinearMap.range (LinearMap.lTensor W (PiTensorProduct.map fun i => (V i).subtype))
  have hadd : ∀ x y, Good x → Good y → Good (x + y) := by
    rintro x y ⟨V, hV, hVs, hx⟩ ⟨V', hV', hV's, hy⟩
    refine ⟨fun i => V i ⊔ V' i, fun i => haveI := hV i; haveI := hV' i; inferInstance,
      fun i q => ?_, Submodule.add_mem _
      (range_lTensor_map_mono (fun i => le_sup_left) hx)
      (range_lTensor_map_mono (fun i => le_sup_right) hy)⟩
    exact sup_le ((hVs i q).trans (Submodule.comap_mono le_sup_left))
      ((hV's i q).trans (Submodule.comap_mono le_sup_right))
  have hgood : ∀ x, Good x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact hadd x y hx hy
    | tmul c t =>
      induction t using PiTensorProduct.induction_on with
      | smul_tprod a f =>
        refine ⟨fun i => Submodule.span ℂ (Set.range fun q => compactAction (π i) q (f i)),
          fun i => finiteDimensional_compactAction_orbit (π i) (f i), fun i q => ?_, ?_⟩
        · rw [Submodule.span_le]
          rintro _ ⟨q', rfl⟩
          simp only [SetLike.mem_coe, Submodule.mem_comap]
          rw [← Module.End.mul_apply, ← map_mul]
          exact Submodule.subset_span ⟨_, rfl⟩
        · have hmem : ∀ i,
              f i ∈ Submodule.span ℂ (Set.range fun q => compactAction (π i) q (f i)) :=
            fun i => Submodule.subset_span ⟨1, show compactAction (π i) 1 (f i) = f i by
              rw [map_one]; rfl⟩
          refine ⟨a • c ⊗ₜ PiTensorProduct.tprod ℂ fun i => ⟨f i, hmem i⟩, ?_⟩
          rw [map_smul, LinearMap.lTensor_tmul, PiTensorProduct.map_tprod, TensorProduct.tmul_smul]
          rfl
      | add t t' ht ht' =>
        rw [TensorProduct.tmul_add]
        exact hadd _ _ ht ht'
  choose V hV hVs hx using fun x : s => hgood x.1
  refine ⟨fun i => ⨆ x : s, V x i, fun i => haveI := fun x => hV x i; inferInstance,
    fun i q v hv => ?_, fun x hx' => ?_⟩
  · refine (iSup_le fun x => (hVs x i q).trans (Submodule.comap_mono (le_iSup (fun x => V x i) x)))
      hv
  · exact range_lTensor_map_mono (fun i => le_iSup (fun x : s => V x i) ⟨x, hx'⟩) (hx ⟨x, hx'⟩)

end Support

end Langlands.NormalizedIntertwining.Archimedean

/-! ### Joint inclusions of archimedean Levi elements -/

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily NumberField Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanGL
open AdelicBlockParabolic AdelicBlockDeterminantCharacter Oneplace ArchimedeanSection

open private placeLevi inclusion_leviEmbedding inclusion_mem_unipotent inducingCharacter_place
  twisted_parabolic_offset from Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanSection

set_option backward.isDefEq.respectTransparency false

open scoped Classical

variable {F : Type u} [Field F] [NumberField F]

/-- Induction over families indexed by the infinite places: a property of the identity family
that survives changing one identity entry holds for every family. -/
theorem indexFamily_induction {G : Index F → Type*} [∀ i, Monoid (G i)]
    (P : (∀ i, G i) → Prop) (h1 : P 1)
    (hstep : ∀ x j (a : G j), x j = 1 → P x → P (Function.update x j a)) (x : ∀ i, G i) :
    P x := by
  have key : ∀ s : Finset (Index F), P fun i => if i ∈ s then x i else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert h1 using 1
      funext i
      simp
    | insert j s hj ih =>
      have he : (fun i => if i ∈ insert j s then x i else 1) =
          Function.update (fun i => if i ∈ s then x i else 1) j (x j) := by
        funext i
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [he]
      exact hstep _ j (x j) (by simp [hj]) ih
  convert key Finset.univ using 1
  funext i
  simp

/-- The adelic Levi element with prescribed archimedean Levi entries at all infinite places and
identity finite component. -/
def jointLeviInclusion {r t : ℕ} :
    JointLevi (placeField (K := F)) (blockShape r t) →* FullLevi F (blockShape r t) where
  toFun m b := jointInclusion ((blockShape r t).size b) fun i => m i b
  map_one' := by
    funext b
    exact map_one (jointInclusion ((blockShape r t).size b))
  map_mul' m m' := by
    funext b
    exact map_mul (jointInclusion _) (fun i => m i b) (fun i => m' i b)

theorem jointLeviInclusion_update {r t : ℕ} (m : JointLevi (placeField (K := F)) (blockShape r t))
    (j : Index F) (a : (blockShape r t).Levi (placeField j)) (hm : m j = 1) :
    jointLeviInclusion (Function.update m j a) =
      placeLevi (placeModel j) a * jointLeviInclusion m := by
  funext b
  change jointInclusion _ (fun i => Function.update m j a i b) =
    (placeModel j).inclusion _ (a b) * jointInclusion _ (fun i => m i b)
  have h1 : (fun i => Function.update m j a i b) = Function.update (fun i => m i b) j (a b) := by
    funext i
    by_cases h : i = j
    · subst h
      simp
    · simp [Function.update_of_ne h]
  have h2 : Function.update (fun i => m i b) j 1 = fun i => m i b := by
    funext i
    by_cases h : i = j
    · subst h
      simp [hm]
    · simp [Function.update_of_ne h]
  rw [h1, jointInclusion_update, h2]

/-- A family whose entries lie in subgroups that the place inclusions send into `K` is sent into
`K` by the joint inclusion. -/
theorem jointInclusion_mem {n : ℕ} (K : Subgroup (AdelicGL F n))
    (H : ∀ i : Index F, Subgroup (Langlands.GeneralLinear n (placeField i)))
    (hH : ∀ i, ∀ a ∈ H i, (placeModel i).inclusion n a ∈ K)
    (x : ∀ i : Index F, Langlands.GeneralLinear n (placeField i)) (hx : ∀ i, x i ∈ H i) :
    jointInclusion n x ∈ K := by
  revert hx
  refine indexFamily_induction (fun x => (∀ i, x i ∈ H i) → jointInclusion n x ∈ K) ?_ ?_ x
  · intro _
    rw [map_one]
    exact K.one_mem
  · intro x j a hxj ih hx
    have hx' : ∀ i, x i ∈ H i := by
      intro i
      by_cases h : i = j
      · subst h
        rw [hxj]
        exact (H i).one_mem
      · simpa [Function.update_of_ne h] using hx i
    have h2 : Function.update x j 1 = x := by
      rw [← hxj, Function.update_eq_self]
    rw [jointInclusion_update, h2]
    exact K.mul_mem (hH j a (by simpa using hx j)) (ih hx')

theorem jointInclusion_mem_unipotent {r t : ℕ}
    (u : ∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i))
    (hu : ∀ i, u i ∈ (blockShape r t).unipotentSubgroup (placeField i)) :
    jointInclusion (r + t + 2) u ∈ (blockShape r t).unipotentSubgroup (Adeles F) :=
  jointInclusion_mem _ (fun i => (blockShape r t).unipotentSubgroup (placeField i))
    (fun i _ ha => inclusion_mem_unipotent (placeModel i) ha) u hu

theorem jointInclusion_mem_standardCompact {n : ℕ}
    (κ : ∀ i : Index F, Langlands.GeneralLinear n (placeField i))
    (hκ : ∀ i, κ i ∈ unitaryCompact (placeField i) n) :
    jointInclusion n κ ∈ PrimitiveAdelicHeight.standardCompact F n :=
  jointInclusion_mem _ (fun i => unitaryCompact (placeField i) n)
    (fun i _ ha => (placeModel i).inclusion_mem_standardCompact ha) κ hκ

theorem jointInclusion_leviEmbedding {r t : ℕ}
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    jointInclusion (r + t + 2) (fun i => (blockShape r t).leviEmbedding (placeField i) (m i)) =
      (blockShape r t).leviEmbedding (Adeles F) (jointLeviInclusion m) := by
  refine indexFamily_induction (fun m : JointLevi (placeField (K := F)) (blockShape r t) =>
    jointInclusion (r + t + 2) (fun i => (blockShape r t).leviEmbedding (placeField i) (m i)) =
      (blockShape r t).leviEmbedding (Adeles F) (jointLeviInclusion m)) ?_ ?_ m
  · rw [map_one, map_one]
    convert map_one (jointInclusion (F := F) (r + t + 2)) using 2
    funext i
    exact map_one _
  · intro m j a hmj ih
    have h1 : (fun i => (blockShape r t).leviEmbedding (placeField i) (Function.update m j a i)) =
        Function.update (fun i => (blockShape r t).leviEmbedding (placeField i) (m i)) j
          ((blockShape r t).leviEmbedding (placeField j) a) := by
      funext i
      by_cases h : i = j
      · subst h
        simp
      · simp [Function.update_of_ne h]
    have h2 : Function.update (fun i => (blockShape r t).leviEmbedding (placeField i) (m i)) j 1 =
        fun i => (blockShape r t).leviEmbedding (placeField i) (m i) := by
      funext i
      by_cases h : i = j
      · subst h
        simp [hmj]
      · simp [Function.update_of_ne h]
    rw [h1, jointInclusion_update, h2, ih, inclusion_leviEmbedding, ← map_mul,
      jointLeviInclusion_update m j a hmj]

theorem levFactor_jointLeviInclusion [CompactSpace (AdeleQuotient F)] {r t : ℕ} (s : ℂ)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    levFactor s (jointLeviInclusion m) =
      ∏ i, inducingCharacter (blockShape r t) (placeParameter r t s) (m i) := by
  refine indexFamily_induction (fun m : JointLevi (placeField (K := F)) (blockShape r t) =>
    levFactor s (jointLeviInclusion m) =
      ∏ i, inducingCharacter (blockShape r t) (placeParameter r t s) (m i)) ?_ ?_ m
  · rw [map_one]
    simp [levFactor, inducingCharacter]
  · intro m j a hmj ih
    have hone : inducingCharacter (blockShape r t) (placeParameter r t s)
        (1 : (blockShape r t).Levi (placeField j)) = 1 := by
      simp [inducingCharacter]
    rw [jointLeviInclusion_update m j a hmj, levFactor_mul, ih,
      ← inducingCharacter_place (placeModel j) s a, Fintype.prod_eq_mul_prod_compl j,
      Fintype.prod_eq_mul_prod_compl j, Function.update_self, hmj, hone, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (by simpa using hi)]

/-- An adelic element with identity finite component commutes with one with identity infinite
component. -/
theorem commute_of_finite_infinite {n : ℕ} {x g : AdelicGL F n}
    (hx : AdelicGL.finite F n x = 1) (hg : AdelicGL.infinite F n g = 1) : Commute x g := by
  apply AdelicGL.ext_infinite_finite
  · rw [map_mul, map_mul, hg, mul_one, one_mul]
  · rw [map_mul, map_mul, hx, mul_one, one_mul]

/-- A factorization `p k` (`k` in the standard compact subgroup) of an adelic element with
identity infinite component can be changed so that the parabolic factor has identity infinite
component; the new compact factor then has identity infinite component and the same finite
component, and the Levi part of the new parabolic factor is the finite Levi part of `p`. -/
theorem exists_parabolic_factor_finite {n : ℕ} {B : Langlands.GeneralLinear.BlockShape n}
    (p : AdelicBlockParabolic.Full F B) {k : AdelicGL F n}
    (hk : k ∈ PrimitiveAdelicHeight.standardCompact F n)
    (hh : AdelicGL.infinite F n (p.val * k) = 1) :
    ∃ (q : AdelicBlockParabolic.Full F B) (k' : AdelicGL F n),
      k' ∈ PrimitiveAdelicHeight.standardCompact F n ∧
      q.val * k' = p.val * k ∧ AdelicGL.infinite F n q.val = 1 ∧
      AdelicGL.infinite F n k' = 1 ∧ AdelicGL.finite F n k' = AdelicGL.finite F n k ∧
      B.leviProjection (Adeles F) q = AdelicBlockParabolic.leviPair F B 1
        (B.leviProjection (FiniteAdeles F) (AdelicBlockParabolic.finite F B p)) := by
  have hx : AdelicGL.infinite F n p.val * AdelicGL.infinite F n k = 1 := by
    rw [← map_mul]
    exact hh
  refine ⟨AdelicBlockParabolic.pair F B 1 (AdelicBlockParabolic.finite F B p),
    AdelicGL.ofInfinite F n (AdelicGL.infinite F n p.val) * k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Subgroup.mul_mem _
      ((PrimitiveAdelicHeight.mem_standardCompact_iff F n _).mpr ⟨?_, ?_⟩) hk
    · rw [AdelicGL.infinite_ofInfinite, eq_inv_of_mul_eq_one_left hx]
      exact Subgroup.inv_mem _ ((PrimitiveAdelicHeight.mem_standardCompact_iff F n k).mp hk).1
    · rw [AdelicGL.finite_ofInfinite]
      exact (FiniteAdelicGL.standardIntegral F n).one_mem
  · rw [← mul_assoc]
    congr 1
    apply AdelicGL.ext_infinite_finite
    · rw [map_mul, AdelicBlockParabolic.pair_val, AdelicGL.infinite_pair,
        AdelicGL.infinite_ofInfinite]
      exact one_mul _
    · rw [map_mul, AdelicBlockParabolic.pair_val, AdelicGL.finite_pair,
        AdelicGL.finite_ofInfinite, mul_one]
      rfl
  · rw [AdelicBlockParabolic.pair_val, AdelicGL.infinite_pair]
    rfl
  · rw [map_mul, AdelicGL.infinite_ofInfinite]
    exact hx
  · rw [map_mul, AdelicGL.finite_ofInfinite, one_mul]
  · rw [AdelicBlockParabolic.leviProjection_pair, map_one]

/-! ### Tensors of a pair of cusp forms as joint coefficients -/

section PairDecomposition

attribute [local instance] jointRationalGroup jointContinuousGroup jointSmoothGroup
  jointFormsGroup jointStableGroup jointSpaceGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}

/-- The block tensor decomposition of the cusp forms intertwines the finite adelic actions. -/
theorem blockTensorEquiv_finite (T : CuspidalOperatorRealization F r)
    {ρ : ∀ i : Index F, Block (placeField i) (r + 1)}
    (e : ∀ i, (ρ i).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i) (d : FiniteAdelicGL F (r + 1))
    (y : T.finiteInfiniteDecomposition.finite.toSubmodule ⊗[ℂ] (⨂[ℂ] i, (ρ i).KFinite)) :
    blockTensorEquiv T e
        (LinearMap.rTensor _ (T.finiteInfiniteDecomposition.finite.toRepresentation d) y) =
      T.realization.finiteRepresentation d (blockTensorEquiv T e y) := by
  suffices h : (blockTensorEquiv T e).toLinearMap ∘ₗ
      LinearMap.rTensor _ (T.finiteInfiniteDecomposition.finite.toRepresentation d) =
      T.realization.finiteRepresentation d ∘ₗ (blockTensorEquiv T e).toLinearMap from
    LinearMap.congr_fun h y
  apply TensorProduct.ext'
  intro a x
  exact T.placeDensityModels.fullTensorEquiv_finite T.finiteInfiniteDecomposition.finite
    T.irreducible T.finiteInfiniteDecomposition.nonzero T.finiteInfiniteDecomposition.irreducible
    T.finiteInfiniteDecomposition.admissible d a (PiTensorProduct.congr e x)

variable (T₀ : CuspidalOperatorRealization F r) (T₁ : CuspidalOperatorRealization F t)
  {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}

/-- Regrouping a joint coefficient commutes with operators on the two finite parts. -/
theorem pairRegroup_rTensor
    (f₀ : T₀.finiteInfiniteDecomposition.finite.toSubmodule →ₗ[ℂ]
      T₀.finiteInfiniteDecomposition.finite.toSubmodule)
    (f₁ : T₁.finiteInfiniteDecomposition.finite.toSubmodule →ₗ[ℂ]
      T₁.finiteInfiniteDecomposition.finite.toSubmodule)
    (Y : JointCoefficients (PairFinite T₀ T₁) π) :
    pairRegroup T₀ T₁ (LinearMap.rTensor _ (TensorProduct.map f₀ f₁) Y) =
      TensorProduct.map (LinearMap.rTensor _ f₀) (LinearMap.rTensor _ f₁)
        (pairRegroup T₀ T₁ Y) := by
  suffices h : (pairRegroup T₀ T₁).toLinearMap ∘ₗ LinearMap.rTensor _ (TensorProduct.map f₀ f₁) =
      TensorProduct.map (LinearMap.rTensor _ f₀) (LinearMap.rTensor _ f₁) ∘ₗ
        (pairRegroup T₀ T₁).toLinearMap from
    LinearMap.congr_fun h Y
  apply TensorProduct.ext_threefold
  intro a₀ a₁ z
  have key : (TensorProduct.tensorTensorTensorComm ℂ
        T₀.finiteInfiniteDecomposition.finite.toSubmodule
        T₁.finiteInfiniteDecomposition.finite.toSubmodule
        (⨂[ℂ] i, (π i (0 : Fin 2)).KFinite) (⨂[ℂ] i, (π i (1 : Fin 2)).KFinite)).toLinearMap ∘ₗ
        TensorProduct.mk ℂ _ _ (f₀ a₀ ⊗ₜ[ℂ] f₁ a₁) =
      TensorProduct.map (LinearMap.rTensor _ f₀) (LinearMap.rTensor _ f₁) ∘ₗ
        (TensorProduct.tensorTensorTensorComm ℂ
          T₀.finiteInfiniteDecomposition.finite.toSubmodule
          T₁.finiteInfiniteDecomposition.finite.toSubmodule
          (⨂[ℂ] i, (π i (0 : Fin 2)).KFinite) (⨂[ℂ] i, (π i (1 : Fin 2)).KFinite)).toLinearMap ∘ₗ
        TensorProduct.mk ℂ _ _ (a₀ ⊗ₜ[ℂ] a₁) := by
    apply TensorProduct.ext'
    intro p₀ p₁
    exact (TensorProduct.tensorTensorTensorComm_tmul ℂ _ _ _ _).trans
      (congrArg (TensorProduct.map (LinearMap.rTensor _ f₀) (LinearMap.rTensor _ f₁))
        (TensorProduct.tensorTensorTensorComm_tmul ℂ a₀ a₁ p₀ p₁)).symm
  exact LinearMap.congr_fun key _

variable {T₀ T₁}
variable (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T₀.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] T₁.placeDensityModels.subspace i)

/-- A tensor of a pair of cusp forms, written as a joint coefficient through the block models. -/
def pairDecomposition : T₀.Space ⊗[ℂ] T₁.Space ≃ₗ[ℂ] JointCoefficients (PairFinite T₀ T₁) π :=
  (TensorProduct.congr (blockTensorEquiv T₀ e₀).symm (blockTensorEquiv T₁ e₁).symm).trans
    (pairRegroup T₀ T₁).symm

/-- The joint realization of the joint coefficient of `v₀ ⊗ v₁` is the product of the two cusp
forms at the joint inclusions of the two Levi entries. -/
theorem cuspidalJointRealization_pairDecomposition (v₀ : T₀.Space) (v₁ : T₁.Space)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁ (v₀ ⊗ₜ v₁)) m =
      realizationEval T₀.realization (jointInclusion (r + 1) fun i => m i (0 : Fin 2)) v₀ *
        realizationEval T₁.realization (jointInclusion (t + 1) fun i => m i (1 : Fin 2)) v₁ := by
  change TensorProduct.lift _ (pairRegroup T₀ T₁ ((pairRegroup T₀ T₁).symm
    ((blockTensorEquiv T₀ e₀).symm v₀ ⊗ₜ (blockTensorEquiv T₁ e₁).symm v₁))) = _
  refine (congrArg (TensorProduct.lift _) ((pairRegroup T₀ T₁).apply_symm_apply _)).trans ?_
  change realizationEval T₀.realization _
      (blockTensorEquiv T₀ e₀ ((blockTensorEquiv T₀ e₀).symm v₀)) *
    realizationEval T₁.realization _
      (blockTensorEquiv T₁ e₁ ((blockTensorEquiv T₁ e₁).symm v₁)) = _
  exact congrArg₂ (· * ·)
    (congrArg (realizationEval T₀.realization _) ((blockTensorEquiv T₀ e₀).apply_symm_apply v₀))
    (congrArg (realizationEval T₁.realization _) ((blockTensorEquiv T₁ e₁).apply_symm_apply v₁))

/-- The joint coefficient of a finite adelic translate: the finite action moves to the finite
parts. -/
theorem pairDecomposition_finite (d₀ : FiniteAdelicGL F (r + 1)) (d₁ : FiniteAdelicGL F (t + 1))
    (X : T₀.Space ⊗[ℂ] T₁.Space) :
    pairDecomposition e₀ e₁ (TensorProduct.map (T₀.realization.finiteRepresentation d₀)
        (T₁.realization.finiteRepresentation d₁) X) =
      LinearMap.rTensor _ (TensorProduct.map
        (T₀.finiteInfiniteDecomposition.finite.toRepresentation d₀)
        (T₁.finiteInfiniteDecomposition.finite.toRepresentation d₁))
        (pairDecomposition e₀ e₁ X) := by
  suffices h : (pairDecomposition e₀ e₁).toLinearMap ∘ₗ
      TensorProduct.map (T₀.realization.finiteRepresentation d₀)
        (T₁.realization.finiteRepresentation d₁) =
      LinearMap.rTensor _ (TensorProduct.map
        (T₀.finiteInfiniteDecomposition.finite.toRepresentation d₀)
        (T₁.finiteInfiniteDecomposition.finite.toRepresentation d₁)) ∘ₗ
        (pairDecomposition e₀ e₁).toLinearMap from
    LinearMap.congr_fun h X
  apply TensorProduct.ext'
  intro v₀ v₁
  have h₀ : (blockTensorEquiv T₀ e₀).symm (T₀.realization.finiteRepresentation d₀ v₀) =
      LinearMap.rTensor _ (T₀.finiteInfiniteDecomposition.finite.toRepresentation d₀)
        ((blockTensorEquiv T₀ e₀).symm v₀) :=
    (LinearEquiv.symm_apply_eq _).mpr ((blockTensorEquiv_finite T₀ e₀ d₀ _).trans
      (congrArg (T₀.realization.finiteRepresentation d₀)
        ((blockTensorEquiv T₀ e₀).apply_symm_apply v₀))).symm
  have h₁ : (blockTensorEquiv T₁ e₁).symm (T₁.realization.finiteRepresentation d₁ v₁) =
      LinearMap.rTensor _ (T₁.finiteInfiniteDecomposition.finite.toRepresentation d₁)
        ((blockTensorEquiv T₁ e₁).symm v₁) :=
    (LinearEquiv.symm_apply_eq _).mpr ((blockTensorEquiv_finite T₁ e₁ d₁ _).trans
      (congrArg (T₁.realization.finiteRepresentation d₁)
        ((blockTensorEquiv T₁ e₁).apply_symm_apply v₁))).symm
  have hY := pairRegroup_rTensor T₀ T₁ (π := π)
    (T₀.finiteInfiniteDecomposition.finite.toRepresentation d₀)
    (T₁.finiteInfiniteDecomposition.finite.toRepresentation d₁)
    ((pairRegroup T₀ T₁).symm
      ((blockTensorEquiv T₀ e₀).symm v₀ ⊗ₜ (blockTensorEquiv T₁ e₁).symm v₁))
  change (pairRegroup T₀ T₁).symm
      ((blockTensorEquiv T₀ e₀).symm (T₀.realization.finiteRepresentation d₀ v₀) ⊗ₜ
        (blockTensorEquiv T₁ e₁).symm (T₁.realization.finiteRepresentation d₁ v₁)) =
    LinearMap.rTensor _ (TensorProduct.map
        (T₀.finiteInfiniteDecomposition.finite.toRepresentation d₀)
        (T₁.finiteInfiniteDecomposition.finite.toRepresentation d₁))
      ((pairRegroup T₀ T₁).symm
        ((blockTensorEquiv T₀ e₀).symm v₀ ⊗ₜ (blockTensorEquiv T₁ e₁).symm v₁))
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  refine (congrArg₂ (· ⊗ₜ[ℂ] ·) h₀ h₁).trans ?_
  refine Eq.trans ?_ hY.symm
  exact (TensorProduct.map_tmul _ _ _ _).symm.trans
    (congrArg (TensorProduct.map (LinearMap.rTensor _
      (T₀.finiteInfiniteDecomposition.finite.toRepresentation d₀)) (LinearMap.rTensor _
      (T₁.finiteInfiniteDecomposition.finite.toRepresentation d₁)))
    ((pairRegroup T₀ T₁ (π := π)).apply_symm_apply
      ((blockTensorEquiv T₀ e₀).symm v₀ ⊗ₜ (blockTensorEquiv T₁ e₁).symm v₁)).symm)

end PairDecomposition

/-! ### Finite slices as vectors of the cusp forms -/

section SliceBridge

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

open Shahidi Semilocal

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A section is smooth in the archimedean entry at one place after a left offset. -/
theorem smooth_left_offset {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F (r + t + 2) → ℂ}
    (hφ : IsSection T T' φ) {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel F 𝕜)
    (x : AdelicGL F (r + t + 2)) :
    ContMDiff (matrixModel 𝕜 (r + t + 2)) 𝓘(ℝ, ℂ) ∞
      (fun y => φ (x * P.inclusion (r + t + 2) y)) := by
  have hf := hφ.1 (AdelicGL.finite F (r + t + 2) x)
  have hg : ContMDiff (matrixModel 𝕜 (r + t + 2)) 𝓘(ℝ, ArchimedeanMatrix F (r + t + 2)) ∞
      (fun y => archimedeanGLCoordinates F (r + t + 2) (AdelicGL.infinite F (r + t + 2) x) *
        P.mixedInclusion (r + t + 2) y) :=
    contMDiff_const.mul P.contMDiff_mixedInclusion
  have he : (fun y => φ (x * P.inclusion (r + t + 2) y)) = fun y =>
      φ (AdelicGL.pair F (r + t + 2) ((archimedeanGLCoordinates F (r + t + 2)).symm
        (archimedeanGLCoordinates F (r + t + 2) (AdelicGL.infinite F (r + t + 2) x) *
          P.mixedInclusion (r + t + 2) y)) (AdelicGL.finite F (r + t + 2) x)) := by
    funext y
    congr 1
    apply AdelicGL.ext_infinite_finite F (r + t + 2)
    · rw [AdelicGL.infinite_pair, map_mul, map_mul, ContinuousMulEquiv.symm_apply_apply,
        ← P.coordinates_infinite_inclusion y, ContinuousMulEquiv.symm_apply_apply]
    · rw [map_mul, P.finite_inclusion, mul_one, AdelicGL.finite_pair]
  rw [he]
  exact hf.comp hg

variable {n : ℕ} {S : CuspidalOperatorRealization F n}

/-- The vectors of a finite slice, as vectors of the realization. -/
def sliceLift (A : S.FiniteSlice) : A.subspace.Space →ₗ[ℂ] S.Space :=
  (S.realization.finiteEquiv.symm.toIntertwiningMap.comp A.inclusion).toLinearMap

theorem toContinuous_sliceLift (A : S.FiniteSlice) (f : A.subspace.Space) :
    S.realization.toContinuous (sliceLift A f) = A.subspace.toContinuous f := by
  change S.realization.toContinuous
    (S.realization.finiteEquiv.toLinearEquiv.symm (A.inclusion f)) = _
  have h := S.realization.finiteEquiv_inclusion
    (S.realization.finiteEquiv.toLinearEquiv.symm (A.inclusion f))
  have h' : S.realization.toFiniteRealization.inclusion
      (S.realization.finiteEquiv (S.realization.finiteEquiv.toLinearEquiv.symm (A.inclusion f))) =
      A.subspace.inclusion f :=
    congrArg S.realization.toFiniteRealization.inclusion
      (S.realization.finiteEquiv.toLinearEquiv.apply_symm_apply _)
  exact congrArg (fun w => automorphicToContinuous F (n + 1) w) (h.symm.trans h')

theorem sliceLift_representation (A : S.FiniteSlice) (d : FiniteAdelicGL F (n + 1))
    (f : A.subspace.Space) :
    sliceLift A (A.subspace.representation d f) =
      S.realization.finiteRepresentation d (sliceLift A f) := by
  exact LinearMap.congr_fun
    ((S.realization.finiteEquiv.symm.toIntertwiningMap.comp A.inclusion).isIntertwining' d) f

theorem tprod_eq_pairTensor {V₀ V₁ : Type v} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁]
    [Module ℂ V₁] (f : ∀ i, pairCarrier V₀ V₁ i) :
    PiTensorProduct.tprod ℂ f = pairTensor (V₁ := V₀) (V₂ := V₁) (f 0) (f 1) := by
  change PiTensorProduct.tprod ℂ f = PiTensorProduct.tprod ℂ (pairVector (f 0) (f 1))
  congr 1
  funext i
  fin_cases i <;> rfl

variable {S₀ : CuspidalOperatorRealization F r} {S₁ : CuspidalOperatorRealization F t}

/-- A tensor of a pair of finite slices, as a tensor of vectors of the two realizations. -/
def sliceTensorLift (A₀ : S₀.FiniteSlice) (A₁ : S₁.FiniteSlice) :
    (⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i) →ₗ[ℂ] S₀.Space ⊗[ℂ] S₁.Space :=
  TensorProduct.map (sliceLift A₀) (sliceLift A₁) ∘ₗ
    (pairTensorEquiv A₀.subspace.Space A₁.subspace.Space).toLinearMap

theorem sliceTensorLift_pairTensor (A₀ : S₀.FiniteSlice) (A₁ : S₁.FiniteSlice)
    (f₀ : A₀.subspace.Space) (f₁ : A₁.subspace.Space) :
    sliceTensorLift A₀ A₁ (pairTensor f₀ f₁) = sliceLift A₀ f₀ ⊗ₜ sliceLift A₁ f₁ := by
  simp [sliceTensorLift]

/-- The right translation of a pair tensor by a finite adelic Levi element. -/
def sliceTranslate (C₀ : FiniteRealization F (r + 1)) (C₁ : FiniteRealization F (t + 1))
    (e : FiniteLevi F (blockShape r t)) :
    (⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i) →ₗ[ℂ] (⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i) :=
  (pairTensorEquiv C₀.Space C₁.Space).symm.toLinearMap ∘ₗ
    TensorProduct.map (C₀.representation (e (0 : Fin 2))) (C₁.representation (e (1 : Fin 2))) ∘ₗ
    (pairTensorEquiv C₀.Space C₁.Space).toLinearMap

omit [CompactSpace (AdeleQuotient F)] in
theorem sliceTranslate_pairTensor (C₀ : FiniteRealization F (r + 1))
    (C₁ : FiniteRealization F (t + 1)) (e : FiniteLevi F (blockShape r t)) (f₀ : C₀.Space)
    (f₁ : C₁.Space) :
    sliceTranslate C₀ C₁ e (pairTensor f₀ f₁) =
      pairTensor (C₀.representation (e (0 : Fin 2)) f₀) (C₁.representation (e (1 : Fin 2)) f₁) := by
  simp only [sliceTranslate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    pairTensorEquiv_pairTensor, TensorProduct.map_tmul, pairTensorEquiv_symm_tmul]

/-- Two linear maps out of a tensor of a pair agree once they agree on pure pair tensors. -/
theorem pairTensor_linearMap_ext {V₀ V₁ : Type v} {W : Type*} [AddCommGroup V₀] [Module ℂ V₀]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommMonoid W] [Module ℂ W]
    {L R : (⨂[ℂ] i, pairCarrier V₀ V₁ i) →ₗ[ℂ] W}
    (h : ∀ a b, L (pairTensor a b) = R (pairTensor a b)) : L = R := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  change L (PiTensorProduct.tprod ℂ f) = R (PiTensorProduct.tprod ℂ f)
  rw [tprod_eq_pairTensor]
  exact h _ _

omit [CompactSpace (AdeleQuotient F)] in
theorem finiteSliceEvaluation_sliceTranslate (C₀ : FiniteRealization F (r + 1))
    (C₁ : FiniteRealization F (t + 1)) (e : FiniteLevi F (blockShape r t))
    (z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i) (M : FullLevi F (blockShape r t)) :
    finiteSliceEvaluation C₀ C₁ (sliceTranslate C₀ C₁ e z) M =
      finiteSliceEvaluation C₀ C₁ z (M * AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) := by
  let E := finiteSliceEvaluation C₀ C₁
  let q := AdelicBlockParabolic.leviPair F (blockShape r t) 1 e
  let L := (LinearMap.proj M : (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] ℂ).comp E
  let R := (LinearMap.proj (M * q) : (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] ℂ).comp E
  change (L.comp (sliceTranslate C₀ C₁ e)) z = R z
  suffices h : L.comp (sliceTranslate C₀ C₁ e) = R from LinearMap.congr_fun h z
  apply pairTensor_linearMap_ext
  intro a b
  change E (sliceTranslate C₀ C₁ e (pairTensor a b)) M = E (pairTensor a b) (M * q)
  calc
    _ = E (pairTensor (C₀.representation (e (0 : Fin 2)) a)
        (C₁.representation (e (1 : Fin 2)) b)) M :=
      congrArg (fun w => E w M) (sliceTranslate_pairTensor C₀ C₁ e a b)
    _ = _ := by
      simp only [E, finiteSliceEvaluation_pairTensor]
      rfl

theorem sliceTensorLift_sliceTranslate (A₀ : S₀.FiniteSlice) (A₁ : S₁.FiniteSlice)
    (e : FiniteLevi F (blockShape r t))
    (z : ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i) :
    sliceTensorLift A₀ A₁ (sliceTranslate A₀.subspace A₁.subspace e z) =
      TensorProduct.map (S₀.realization.finiteRepresentation (e (0 : Fin 2)))
        (S₁.realization.finiteRepresentation (e (1 : Fin 2))) (sliceTensorLift A₀ A₁ z) := by
  let P := TensorProduct.map (S₀.realization.finiteRepresentation (e (0 : Fin 2)))
    (S₁.realization.finiteRepresentation (e (1 : Fin 2)))
  change (sliceTensorLift A₀ A₁ ∘ₗ sliceTranslate A₀.subspace A₁.subspace e) z =
    (P ∘ₗ sliceTensorLift A₀ A₁) z
  suffices h : sliceTensorLift A₀ A₁ ∘ₗ sliceTranslate A₀.subspace A₁.subspace e =
      P ∘ₗ sliceTensorLift A₀ A₁ from LinearMap.congr_fun h z
  apply pairTensor_linearMap_ext
  intro a b
  change sliceTensorLift A₀ A₁ (sliceTranslate A₀.subspace A₁.subspace e (pairTensor a b)) =
    P (sliceTensorLift A₀ A₁ (pairTensor a b))
  calc
    _ = sliceTensorLift A₀ A₁ (pairTensor (A₀.subspace.representation (e (0 : Fin 2)) a)
        (A₁.subspace.representation (e (1 : Fin 2)) b)) :=
      congrArg (sliceTensorLift A₀ A₁) (sliceTranslate_pairTensor _ _ e a b)
    _ = sliceLift A₀ (A₀.subspace.representation (e (0 : Fin 2)) a) ⊗ₜ[ℂ]
        sliceLift A₁ (A₁.subspace.representation (e (1 : Fin 2)) b) :=
      sliceTensorLift_pairTensor A₀ A₁ _ _
    _ = S₀.realization.finiteRepresentation (e (0 : Fin 2)) (sliceLift A₀ a) ⊗ₜ[ℂ]
        S₁.realization.finiteRepresentation (e (1 : Fin 2)) (sliceLift A₁ b) :=
      congrArg₂ (· ⊗ₜ[ℂ] ·) (sliceLift_representation A₀ _ a) (sliceLift_representation A₁ _ b)
    _ = P (sliceLift A₀ a ⊗ₜ[ℂ] sliceLift A₁ b) := (TensorProduct.map_tmul _ _ _ _).symm
    _ = _ := congrArg P (sliceTensorLift_pairTensor A₀ A₁ a b).symm

variable {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] S₀.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] S₁.placeDensityModels.subspace i)

set_option maxHeartbeats 600000 in
/-- At a joint archimedean Levi element, the slice functions of a tensor of finite slices are the
joint realization of its joint coefficient. -/
theorem finiteSliceEvaluation_jointLeviInclusion (A₀ : S₀.FiniteSlice) (A₁ : S₁.FiniteSlice)
    (z : ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    finiteSliceEvaluation A₀.subspace A₁.subspace z (jointLeviInclusion m) =
      cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ z)) m := by
  let E := finiteSliceEvaluation A₀.subspace A₁.subspace
  let L := (LinearMap.proj (jointLeviInclusion m) :
    (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] ℂ).comp E
  let R := (LinearMap.proj m : (JointLevi (placeField (K := F)) (blockShape r t) → ℂ) →ₗ[ℂ] ℂ).comp
    ((cuspidalJointRealization e₀ e₁).comp
      ((pairDecomposition e₀ e₁).toLinearMap.comp (sliceTensorLift A₀ A₁)))
  change L z = R z
  suffices h : L = R from LinearMap.congr_fun h z
  apply pairTensor_linearMap_ext
  intro a b
  change E (pairTensor a b) (jointLeviInclusion m) =
    cuspidalJointRealization e₀ e₁
      (pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁ (pairTensor a b))) m
  calc
    _ = ContinuousRationalFunctions.evaluate F (r + 1) (A₀.subspace.toContinuous a)
          (jointInclusion (r + 1) fun i => m i (0 : Fin 2)) *
        ContinuousRationalFunctions.evaluate F (t + 1) (A₁.subspace.toContinuous b)
          (jointInclusion (t + 1) fun i => m i (1 : Fin 2)) :=
      finiteSliceEvaluation_pairTensor _ _ a b (jointLeviInclusion m)
    _ = realizationEval S₀.realization (jointInclusion (r + 1) fun i => m i (0 : Fin 2))
          (sliceLift A₀ a) *
        realizationEval S₁.realization (jointInclusion (t + 1) fun i => m i (1 : Fin 2))
          (sliceLift A₁ b) :=
      congrArg₂ (· * ·)
        (congrArg (fun f => ContinuousRationalFunctions.evaluate F (r + 1) f
          (jointInclusion (r + 1) fun i => m i (0 : Fin 2))) (toContinuous_sliceLift A₀ a).symm)
        (congrArg (fun f => ContinuousRationalFunctions.evaluate F (t + 1) f
          (jointInclusion (t + 1) fun i => m i (1 : Fin 2))) (toContinuous_sliceLift A₁ b).symm)
    _ = cuspidalJointRealization e₀ e₁
          (pairDecomposition e₀ e₁ (sliceLift A₀ a ⊗ₜ[ℂ] sliceLift A₁ b)) m :=
      (cuspidalJointRealization_pairDecomposition e₀ e₁ _ _ m).symm
    _ = _ := congrArg (fun X => cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁ X) m)
      (sliceTensorLift_pairTensor A₀ A₁ a b).symm

set_option maxHeartbeats 600000 in
/-- The slice functions of a tensor of finite slices at a joint archimedean Levi element times a
finite Levi element: the finite Levi element acts on the two cusp forms. -/
theorem finiteSliceEvaluation_jointLevi (A₀ : S₀.FiniteSlice) (A₁ : S₁.FiniteSlice)
    (e : FiniteLevi F (blockShape r t))
    (z : ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i)
    (m : JointLevi (placeField (K := F)) (blockShape r t)) :
    finiteSliceEvaluation A₀.subspace A₁.subspace z
        (jointLeviInclusion m * AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) =
      cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁
        (TensorProduct.map (S₀.realization.finiteRepresentation (e (0 : Fin 2)))
          (S₁.realization.finiteRepresentation (e (1 : Fin 2))) (sliceTensorLift A₀ A₁ z))) m :=
  (finiteSliceEvaluation_sliceTranslate A₀.subspace A₁.subspace e z
    (jointLeviInclusion m)).symm.trans
    ((finiteSliceEvaluation_jointLeviInclusion e₀ e₁ A₀ A₁ _ m).trans
      (congrArg (fun X => cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁ X) m)
        (sliceTensorLift_sliceTranslate A₀ A₁ e z)))

set_option maxHeartbeats 600000 in
/-- A representing tensor of the slice at `g` gives one of the slice at `p g`, for a parabolic
element `p` whose Levi part is finite. -/
theorem representsSlice_parabolic {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F (r + t + 2) → ℂ}
    (hφ : IsSection T T' φ) {C₀ : FiniteRealization F (r + 1)} {C₁ : FiniteRealization F (t + 1)}
    {s : ℂ} {g : AdelicGL F (r + t + 2)} {z : ⨂[ℂ] i, pairCarrier C₀.Space C₁.Space i}
    (hz : RepresentsSlice C₀ C₁ φ s g z) (p : Full F (blockShape r t))
    (e : FiniteLevi F (blockShape r t))
    (hp : (blockShape r t).leviProjection (Adeles F) p =
      AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) :
    RepresentsSlice C₀ C₁ φ s (p.val * g)
      (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
        sliceTranslate C₀ C₁ e z) := by
  intro M
  let q := AdelicBlockParabolic.leviPair F (blockShape r t) 1 e
  let c := levFactor s q
  let w := sliceTranslate C₀ C₁ e z
  let E := finiteSliceEvaluation C₀ C₁
  have he : E (c • w) M = c * E w M := congrFun (E.map_smul c w) M
  calc
    _ = twisted (r := r) (t := t) φ s
        ((blockShape r t).leviEmbedding (Adeles F) (M * q) * g) :=
      (twisted_parabolic_offset hφ s M p g).trans (congrArg (fun x =>
        twisted (r := r) (t := t) φ s ((blockShape r t).leviEmbedding (Adeles F) (M * x) * g)) hp)
    _ = levFactor s (M * q) * E z (M * q) := hz (M * q)
    _ = (levFactor s M * c) * E w M :=
      congrArg₂ (· * ·) (levFactor_mul s M q)
        (finiteSliceEvaluation_sliceTranslate C₀ C₁ e z M).symm
    _ = levFactor s M * (c * E w M) := mul_assoc _ _ _
    _ = levFactor s M * E (c • w) M := congrArg (levFactor s M * ·) he.symm

end SliceBridge

end Langlands.Global.CuspidalPairEisenstein
