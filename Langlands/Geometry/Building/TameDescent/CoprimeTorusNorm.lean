import Langlands.Geometry.Building.SemilinearTorusNormTransport
import Langlands.Geometry.Building.KPRelativeSplitNorm
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.LinearDisjoint

/-! # Bounded norm images of a torus under a coprime extension -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Geometry.Building

/-- In a compositum of normal extensions of coprime finite degrees, restriction
to one factor identifies the automorphisms fixing the other factor. -/
theorem restrictNormal_bijective_of_coprime {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    (K L : IntermediateField k Ω) [FiniteDimensional k K] [FiniteDimensional k L]
    [IsGalois k K] [IsGalois k L] (hc : (Module.finrank k K).Coprime (Module.finrank k L)) :
    letI : Algebra K ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_left).toAlgebra
    letI : Algebra L ↥(K ⊔ L) := (IntermediateField.inclusion le_sup_right).toAlgebra
    letI : IsScalarTower k K ↥(K ⊔ L) := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower k L ↥(K ⊔ L) := IsScalarTower.of_algebraMap_eq' rfl
    Function.Bijective (fun σ : ↥(K ⊔ L) ≃ₐ[K] ↥(K ⊔ L) =>
      (σ.restrictScalars k).restrictNormal L) := by
  let M := K ⊔ L
  let : Algebra K M := (IntermediateField.inclusion (show K ≤ M from le_sup_left)).toAlgebra
  let : Algebra L M := (IntermediateField.inclusion (show L ≤ M from le_sup_right)).toAlgebra
  let : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq' rfl
  change Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L)
  let : FiniteDimensional k M := inferInstanceAs (FiniteDimensional k ↥(K ⊔ L))
  let : FiniteDimensional K M := FiniteDimensional.right k K M
  let : IsGalois k M := inferInstanceAs (IsGalois k ↥(K ⊔ L))
  let : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have hfin : Module.finrank K M = Module.finrank k L := by
    have h := (IntermediateField.LinearDisjoint.of_finrank_coprime hc).finrank_sup
    rw [← Module.finrank_mul_finrank k K M] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro σ τ h
    apply AlgEquiv.restrictScalars_injective k
    apply IntermediateField.restrictNormalHomSupProd_injective K L
    apply Prod.ext
    · change (σ.restrictScalars k).restrictNormal K = (τ.restrictScalars k).restrictNormal K
      rw [GaloisPoint.restrictNormal_relativeAut, GaloisPoint.restrictNormal_relativeAut]
    · exact h
  · rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, hfin]

section Square

variable (k K L M : Type u) [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower k L M]
  (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]

local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap k K)) T
local notation "T_L" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap k L)) T
local notation "T_M" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap k M)) T
private instance extendedAffine : IsAffine (T_K).X.left := by
  change IsAffine (CategoryTheory.Limits.pullback T.X.hom (baseMap k K))
  infer_instance

omit [IsAffine T.X.left] in
private theorem coefficients_commTowerRationalEquiv
    (y : rationalPoints ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp) :
    baseChangeCoeffEquiv k M T.toGrp (commTowerRationalEquiv k K M T y) =
      coefficientBaseChangeEquiv k K M T.toGrp (baseChangeCoeffEquiv K M (T_K).toGrp y) :=
  (baseChangeCoeffEquiv k M T.toGrp).apply_symm_apply _

omit [IsAffine T.X.left] in
private theorem coefficients_squareRationalExtend (x : rationalPoints (T_L).toGrp) :
    coefficientBaseChangeEquiv k K M T.toGrp
        (baseChangeCoeffEquiv K M (T_K).toGrp (squareRationalExtend k K L M T x)) =
      GaloisPoint.relativeExtend k L M T.toGrp (baseChangeCoeffEquiv k L T.toGrp x) := by
  rw [← coefficients_commTowerRationalEquiv k K M T]
  change baseChangeCoeffEquiv k M T.toGrp (commTowerRationalEquiv k K M T
    ((commTowerRationalEquiv k K M T).symm (commTowerRationalEquiv k L M T
      (rationalExtend L M (T_L).toGrp x)))) = _
  rw [MulEquiv.apply_symm_apply, coefficients_commTowerRationalEquiv,
    baseChangeCoeffEquiv_rationalExtend]
  erw [coefficientBaseChangeEquiv_extend]

private theorem rationalPoints_iso_inv_hom_apply {G H : GroupScheme (Spec (CommRingCat.of M))}
    (e : G ≅ H) (x : rationalPoints H) :
    rationalPoints.map e.hom (rationalPoints.map e.inv x) = x := by
  change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
  rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id]
  rfl

variable [FiniteDimensional k L] [FiniteDimensional K M]
  [IsGalois k L] [IsGalois K M]

/-- A bijection of Galois groups by restriction gives the norm comparison
in the corresponding field square. -/
theorem rationalNorm_restrictNormal_square
    (hAut : Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L))
    (x : rationalPoints (T_L).toGrp) :
    rationalNorm K M T_K (squareRationalExtend k K L M T x) =
      rationalExtend k K T.toGrp (rationalNorm k L T x) := by
  apply (baseChangeCoeffEquiv k K T.toGrp).injective
  apply GaloisPoint.relativeExtend_injective k K M T.toGrp
  have hN (y : rationalPoints ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp) :
      rationalCoeffEquiv K (baseChanged k K T.toGrp) (rationalNorm K M T_K y) =
        GaloisPoint.norm K M T_K (baseChangeCoeffEquiv K M (T_K).toGrp y) :=
    rationalCoeffEquiv_rationalNorm K M T_K y
  rw [← coefficientBaseChangeEquiv_rationalCoeffEquiv k K T.toGrp, hN]
  rw [coefficientBaseChangeEquiv_norm, coefficients_squareRationalExtend,
    GaloisPoint.relativeExtend_norm, baseChangeCoeffEquiv_rationalExtend,
    GaloisPoint.relativeExtend_extend, rationalCoeffEquiv_rationalNorm]
  rw [← GaloisPoint.relativeExtend_extend k L M, GaloisPoint.extend_norm, map_prod]
  exact Fintype.prod_equiv (Equiv.ofBijective _ hAut) _ _ (fun σ =>
    (GaloisPoint.relativeExtend_conjugate k L M T.toGrp (σ.restrictScalars k) _).symm)

omit [FiniteDimensional k L] [IsGalois k L] in
private theorem relativeRationalNorm_commTowerK
    (w : rationalPoints ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp) :
    relativeRationalNorm k K M T (commTowerRationalEquiv k K M T w) = rationalNorm K M T_K w := by
  rw [commTowerRationalEquiv_apply]
  exact relativeRationalNorm_towerBaseChangeIso k K M T w

omit [FiniteDimensional k L] [IsGalois k L] in
private theorem rationalNorm_towerInv (z : rationalPoints (T_M).toGrp) :
    rationalNorm K M T_K (rationalPoints.map (towerBaseChangeIso k K M T.toGrp).inv z) =
      relativeRationalNorm k K M T z := by
  rw [← relativeRationalNorm_towerBaseChangeIso k K M T,
    rationalPoints_iso_inv_hom_apply M (towerBaseChangeIso k K M T.toGrp) z]

private theorem relativeRationalNorm_square
    (hAut : Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L))
    (y : rationalPoints (T_L).toGrp) :
    relativeRationalNorm k K M T
        (commTowerRationalEquiv k L M T (rationalExtend L M (T_L).toGrp y)) =
      rationalExtend k K T.toGrp (rationalNorm k L T y) := by
  rw [← rationalNorm_restrictNormal_square k K L M T hAut y]
  change _ = rationalNorm K M T_K ((commTowerRationalEquiv k K M T).symm
    (commTowerRationalEquiv k L M T (rationalExtend L M (T_L).toGrp y)))
  rw [← relativeRationalNorm_commTowerK, MulEquiv.apply_symm_apply]

variable [FiniteDimensional k K] [FiniteDimensional k M] [FiniteDimensional L M]
  [IsGalois k K] [IsGalois k M] [IsGalois L M]

private theorem rationalNorm_squareTower
    (y : rationalPoints ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp) :
    rationalNorm k K T (rationalNorm K M T_K y) =
      rationalNorm k M T (commTowerRationalEquiv k K M T y) := by
  rw [commTowerRationalEquiv_apply, ← rationalNorm_relativeRationalNorm k K M T,
    relativeRationalNorm_towerBaseChangeIso]

variable {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]
  (vL : Valuation L Γ) (vM : Valuation M Γ) [vL.HasExtension vM]

omit [FiniteDimensional k L] [FiniteDimensional K M] [IsGalois k L] [IsGalois K M]
  [FiniteDimensional k K] [FiniteDimensional k M] [IsGalois k K] [IsGalois k M] in
private theorem commTower_extend_mem_bounded
    (hL : ∀ (σ : M ≃ₐ[L] M) (z : M), vM (σ z) = vM z)
    {x : rationalPoints (T_L).toGrp} (hx : x ∈ characterValuationKernel vL (T_L).toGrp) :
    commTowerRationalEquiv k L M T (rationalExtend L M (T_L).toGrp x) ∈
      characterValuationKernel vM (T_M).toGrp := by
  have h1 : rationalExtend L M (T_L).toGrp x ∈
      characterValuationKernel vM (baseChanged L M (T_L).toGrp) :=
    characterValuationKernel_le_comap vL vM hL (T_L).toGrp hx
  rw [commTowerRationalEquiv_apply]
  exact map_characterValuationKernel_le vM (towerBaseChangeIso k L M T.toGrp).hom ⟨_, h1, rfl⟩

omit [FiniteDimensional k L] [IsGalois k L] [FiniteDimensional K M] [IsGalois K M]
  [FiniteDimensional k K] [FiniteDimensional k M] [FiniteDimensional L M]
  [IsGalois k K] [IsGalois k M] [IsGalois L M] [vL.HasExtension vM] [IsAffine T.X.left] in
private theorem commTowerK_mem_bounded
    {y : rationalPoints ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp}
    (hy : y ∈ characterValuationKernel vM
      ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp) :
    commTowerRationalEquiv k K M T y ∈ characterValuationKernel vM (T_M).toGrp := by
  rw [commTowerRationalEquiv_apply]
  exact map_characterValuationKernel_le vM (towerBaseChangeIso k K M T.toGrp).hom ⟨y, hy, rfl⟩

private theorem pow_finrank_left_mem
    (hInv₃ : ∀ (σ : M ≃ₐ[L] M) (z : M), vM (σ z) = vM z)
    {x : rationalPoints T.toGrp}
    (hx : rationalExtend k K T.toGrp x ∈ torusNormIwahori K M vM T_K) :
    x ^ Module.finrank k K ∈ torusNormIwahori k L vL T := by
  obtain ⟨y, hy, hyx⟩ := (mem_torusNormIwahori K M).mp hx
  have hz := commTowerK_mem_bounded (k := k) (K := K) (M := M) (T := T) (vM := vM) hy
  refine ⟨relativeBoundedRationalNorm k L M vL vM hInv₃ T ⟨_, hz⟩,
    (relativeBoundedRationalNorm k L M vL vM hInv₃ T ⟨_, hz⟩).property, ?_⟩
  change rationalNorm k L T (relativeRationalNorm k L M T (commTowerRationalEquiv k K M T y)) = _
  rw [rationalNorm_relativeRationalNorm, ← rationalNorm_squareTower k K M T y, hyx,
    rationalNorm_extend]

omit [FiniteDimensional k L] [IsGalois k L] [FiniteDimensional L M] [IsGalois L M]
  [vL.HasExtension vM] [FiniteDimensional k K] [FiniteDimensional k M] [IsGalois k K]
  [IsGalois k M] in
private theorem mem_characterValuationKernel_of_extend
    (hInv₂ : ∀ (σ : M ≃ₐ[K] M) (z : M), vM (σ z) = vM z)
    {x : rationalPoints T.toGrp}
    (hx : rationalExtend k K T.toGrp x ∈ torusNormIwahori K M vM T_K) :
    x ∈ characterValuationKernel (vM.comap (algebraMap k M)) T.toGrp := by
  let vk : Valuation k Γ := vM.comap (algebraMap k M)
  let vK : Valuation K Γ := vM.comap (algebraMap K M)
  have : vk.HasExtension vK := ⟨fun x y => by
    change vM (algebraMap k M x) ≤ vM (algebraMap k M y) ↔
      vM (algebraMap K M (algebraMap k K x)) ≤ vM (algebraMap K M (algebraMap k K y))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩
  have : vK.HasExtension vM := ⟨fun _ _ => Iff.rfl⟩
  exact comap_characterValuationKernel_le vk vK T.toGrp
    (torusNormIwahori_le_characterValuationKernel vK vM hInv₂ T_K hx)

omit [FiniteDimensional K M] [IsGalois K M] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional k M] [IsGalois k M] [FiniteDimensional L M] [IsGalois L M] in
private theorem pow_finrank_right_mem
    (hInv₁ : ∀ (σ : L ≃ₐ[k] L) (z : L), vL (σ z) = vL z)
    {x : rationalPoints T.toGrp}
    (hx₀ : x ∈ characterValuationKernel (vM.comap (algebraMap k M)) T.toGrp) :
    x ^ Module.finrank k L ∈ torusNormIwahori k L vL T := by
  let vk : Valuation k Γ := vM.comap (algebraMap k M)
  have : vk.HasExtension vL := ⟨fun x y => by
    change vM (algebraMap k M x) ≤ vM (algebraMap k M y) ↔
      vL (algebraMap k L x) ≤ vL (algebraMap k L y)
    rw [IsScalarTower.algebraMap_apply k L M x, IsScalarTower.algebraMap_apply k L M y]
    exact Valuation.HasExtension.val_map_le_iff (vR := vL) (vA := vM) _ _⟩
  exact ⟨rationalExtend k L T.toGrp x,
    characterValuationKernel_le_comap vk vL hInv₁ T.toGrp hx₀, rationalNorm_extend k L T x⟩

private theorem comap_le_torusNorm
    (hc : (Module.finrank k K).Coprime (Module.finrank k L))
    (hInv₁ : ∀ (σ : L ≃ₐ[k] L) (z : L), vL (σ z) = vL z)
    (hInv₂ : ∀ (σ : M ≃ₐ[K] M) (z : M), vM (σ z) = vM z)
    (hInv₃ : ∀ (σ : M ≃ₐ[L] M) (z : M), vM (σ z) = vM z) :
    (torusNormIwahori K M vM T_K).comap (rationalExtend k K T.toGrp) ≤
      torusNormIwahori k L vL T := by
  intro x hx
  let P := torusNormIwahori k L vL T
  have hxK : x ^ Module.finrank k K ∈ P :=
    pow_finrank_left_mem (k := k) (K := K) (L := L) (M := M) (T := T) (vL := vL) (vM := vM)
      hInv₃ hx
  have hxL : x ^ Module.finrank k L ∈ P :=
    pow_finrank_right_mem (k := k) (L := L) (M := M) (T := T) (vL := vL) (vM := vM) hInv₁
      (mem_characterValuationKernel_of_extend (k := k) (K := K) (M := M) (T := T) (vM := vM)
        hInv₂ hx)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have hab' : x ^ (a * (Module.finrank k K : ℤ) + b * (Module.finrank k L : ℤ)) ∈ P := by
    rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact P.mul_mem (P.zpow_mem hxK a) (P.zpow_mem hxL b)
  simpa only [hab, zpow_one] using hab'

omit [FiniteDimensional k L] [IsGalois k L] [FiniteDimensional K M] [IsGalois K M]
  [FiniteDimensional k K] [FiniteDimensional k M] [FiniteDimensional L M]
  [IsGalois k K] [IsGalois k M] [IsGalois L M] [vL.HasExtension vM] [IsAffine T.X.left] in
private theorem towerInv_mem_bounded {z : rationalPoints (T_M).toGrp}
    (hz : z ∈ characterValuationKernel vM (T_M).toGrp) :
    rationalPoints.map (towerBaseChangeIso k K M T.toGrp).inv z ∈ characterValuationKernel vM
      ((CommGroupScheme.baseChange (baseMap K M)).obj T_K).toGrp :=
  map_characterValuationKernel_le vM (towerBaseChangeIso k K M T.toGrp).inv ⟨_, hz, rfl⟩

omit [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k M] [IsGalois k M]
  [FiniteDimensional L M] [IsGalois L M] in
private theorem rationalNorm_towerInv_square
    (hAut : Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L))
    (y : rationalPoints (T_L).toGrp) :
    rationalNorm K M T_K (rationalPoints.map (towerBaseChangeIso k K M T.toGrp).inv
        (commTowerRationalEquiv k L M T (rationalExtend L M (T_L).toGrp y))) =
      rationalExtend k K T.toGrp (rationalNorm k L T y) :=
  (rationalNorm_towerInv k K M T _).trans (relativeRationalNorm_square k K L M T hAut y)

omit [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k M] [IsGalois k M] in
private theorem torusNorm_le_comap
    (hAut : Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L))
    (hInv₃ : ∀ (σ : M ≃ₐ[L] M) (z : M), vM (σ z) = vM z) :
    torusNormIwahori k L vL T ≤
      (torusNormIwahori K M vM T_K).comap (rationalExtend k K T.toGrp) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_torusNormIwahori k L).mp hx
  have hz := commTower_extend_mem_bounded (k := k) (L := L) (M := M) (T := T) (vL := vL)
    (vM := vM) hInv₃ hy
  exact (mem_torusNormIwahori K M).mpr
    ⟨_, towerInv_mem_bounded (k := k) (K := K) (M := M) (T := T) (vM := vM) hz,
      rationalNorm_towerInv_square k K L M T hAut y⟩

/-- The comparison of bounded norm images in a square of finite Galois extensions with
coprime lower degrees, with the hypotheses as arguments. -/
theorem coprimeTorusNormComparison
    (hc : (Module.finrank k K).Coprime (Module.finrank k L))
    (hAut : Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L))
    (hInv₁ : ∀ (σ : L ≃ₐ[k] L) (z : L), vL (σ z) = vL z)
    (hInv₂ : ∀ (σ : M ≃ₐ[K] M) (z : M), vM (σ z) = vM z)
    (hInv₃ : ∀ (σ : M ≃ₐ[L] M) (z : M), vM (σ z) = vM z) :
    (torusNormIwahori K M vM T_K).comap (rationalExtend k K T.toGrp) =
      torusNormIwahori k L vL T :=
  le_antisymm (comap_le_torusNorm k K L M T vL vM hc hInv₁ hInv₂ hInv₃)
    (torusNorm_le_comap k K L M T vL vM hAut hInv₃)

end Square

/-- **Bounded norm images under a coprime extension.** Let `k ⊆ K, L ⊆ M` be finite Galois
extensions forming a square (`k → K → M` and `k → L → M` towers), with `[K : k]` and
`[L : k]` coprime and restriction `Gal(M/K) → Gal(L/k)` bijective. Let `T` be an affine
commutative group scheme over `k`, and `vL`, `vM` valuations of `L`, `M` with `vM` extending
`vL`, invariant under `Gal(L/k)`, `Gal(M/K)` and `Gal(M/L)` respectively. Then a point of
`T(k)` lies in the image under the norm of the bounded points of `T(L)` (for `vL`) exactly when
its image in `T(K)` lies in the image under the norm of the bounded points of `T(M)` (for
`vM`). -/
def CoprimeTorusNormComparisonStatement : Prop :=
  ∀ {k K L M : Type u} [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K M] [Algebra L M]
    [IsScalarTower k K M] [IsScalarTower k L M]
    [FiniteDimensional k K] [FiniteDimensional k L] [FiniteDimensional k M]
    [FiniteDimensional K M] [FiniteDimensional L M]
    [IsGalois k K] [IsGalois k L] [IsGalois k M] [IsGalois K M] [IsGalois L M]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]
    {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]
    (vL : Valuation L Γ) (vM : Valuation M Γ) [vL.HasExtension vM],
    (Module.finrank k K).Coprime (Module.finrank k L) →
    Function.Bijective (fun σ : M ≃ₐ[K] M => (σ.restrictScalars k).restrictNormal L) →
    (∀ (σ : L ≃ₐ[k] L) (z : L), vL (σ z) = vL z) →
    (∀ (σ : M ≃ₐ[K] M) (z : M), vM (σ z) = vM z) →
    (∀ (σ : M ≃ₐ[L] M) (z : M), vM (σ z) = vM z) →
    (torusNormIwahori K M vM ((CommGroupScheme.baseChange (baseMap k K)).obj T)).comap
        (rationalExtend k K T.toGrp) =
      torusNormIwahori k L vL T

theorem coprimeTorusNormComparisonStatement : CoprimeTorusNormComparisonStatement.{u, v} := by
  intro k K L M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ Γ _ vL vM _ hc hAut hInv₁ hInv₂ hInv₃
  exact coprimeTorusNormComparison k K L M T vL vM hc hAut hInv₁ hInv₂ hInv₃

end Langlands.Geometry.Building
