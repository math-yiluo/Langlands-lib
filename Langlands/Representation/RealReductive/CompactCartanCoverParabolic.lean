import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanCoverParameter

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "F" => formEquiv e
local notation "J" => hp.complexLieEquiv
local notation "D" => IsFiniteCentralCover.lieEquiv R S (And.left hp)
attribute [local instance 100] LieRing.ofAssociativeRing
open private RealReductiveGroup.complexLieCartan_rootVector from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis
include hp

theorem complexLieEquiv_cartan (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (Y : S.complexLieAlgebra) : J (S.complexLieCartan Y) = R.complexLieCartan (J Y) := by
  let f := (J).toLinearEquiv.toLinearMap.comp S.complexLieCartan.toLinearEquiv.toLinearMap
  let g := R.complexLieCartan.toLinearEquiv.toLinearMap.comp (J).toLinearEquiv.toLinearMap
  suffices h : (⊤ : Submodule ℂ S.complexLieAlgebra) ≤ LinearMap.ker (f - g) from
    sub_eq_zero.mp (LinearMap.mem_ker.mp (h (Submodule.mem_top (x := Y))))
  rw [← S.iSup_cartanRootSpace_eq_top hs.1]
  refine iSup_le fun β Z hZ => LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
  change J (S.complexLieCartan Z) = R.complexLieCartan (J Z)
  by_cases hz : Z = 0
  · simp [hz]
  obtain ⟨α, rfl⟩ := (F).surjective β
  have hy : J Z ∈ R.rootSpace 𝔱 α := by
    rw [← hp.map_rootSpace]
    exact ⟨Z, hZ, rfl⟩
  have he : J Z ∈ R.kAlgebra.toSubmodule ↔ Z ∈ S.kAlgebra.toSubmodule := by
    rw [← hp.map_kAlgebra]
    constructor
    · rintro ⟨U, hU, h⟩
      exact (show U = Z from (J).injective h) ▸ hU
    · exact fun h => ⟨Z, h, rfl⟩
  change J Z ∈ R.kAlgebra ↔ Z ∈ S.kAlgebra at he
  rw [R.mem_kAlgebra_iff_complexLieCartan, S.mem_kAlgebra_iff_complexLieCartan] at he
  by_cases hk : S.complexLieCartan Z = Z
  · rw [hk, he.mpr hk]
  have h1 := RealReductiveGroup.complexLieCartan_rootVector S hs (α := F α) (Y := Z) hZ hz
  have h2 := RealReductiveGroup.complexLieCartan_rootVector R ht hy ((map_ne_zero_iff _ (J).injective).mpr hz)
  rw [h1.resolve_left hk, h2.resolve_left (mt he.mp hk), map_neg]

theorem lieEquiv_cartan (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (Y : S.lieAlgebra) : D (S.lieCartan Y) = R.lieCartan (D Y) := by
  have he := hp.complexLieEquiv_cartan ht hs ((1 : ℂ) ⊗ₜ[ℝ] Y)
  simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he

theorem dagger_eq_iff (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (X : S.lieAlgebra) : R.dagger (D X : A) = (D X : A) ↔ S.dagger (X : B) = (X : B) := by
  rw [← R.mem_pSpace, ← S.mem_pSpace, R.mem_pSpace_iff_lieCartan, S.mem_pSpace_iff_lieCartan,
    ← hp.lieEquiv_cartan ht hs, ← map_neg]
  exact (D).injective.eq_iff

theorem commute_iff (X Y : S.lieAlgebra) :
    (D X : A) * (D Y : A) = (D Y : A) * (D X : A) ↔ (X : B) * (Y : B) = (Y : B) * (X : B) := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (X : B) * (Y : B))]
  change (⁅D X, D Y⁆ : R.lieAlgebra).val = (0 : R.lieAlgebra).val ↔
    (⁅X, Y⁆ : S.lieAlgebra).val = (0 : S.lieAlgebra).val
  rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← LieEquiv.map_lie]
  exact map_eq_zero_iff _ (D).injective

/-- Lift a subspace of the ambient algebra along the Lie differential. -/
def liftSpace (U : Submodule ℝ A) : Submodule ℝ B :=
  (U.comap (R.lieAlgebra.incl.toLinearMap.comp (D).toLinearEquiv.toLinearMap)).map
    S.lieAlgebra.incl.toLinearMap

theorem liftSpace_le (U : Submodule ℝ A) : hp.liftSpace U ≤ S.lieAlgebra.toSubmodule := by
  rintro _ ⟨Y, _, rfl⟩
  exact Y.property

theorem mem_liftSpace (U : Submodule ℝ A) (X : S.lieAlgebra) :
    (X : B) ∈ hp.liftSpace U ↔ (D X : A) ∈ U := by
  constructor
  · rintro ⟨Y, hY, he⟩
    obtain rfl : Y = X := Subtype.ext he
    exact hY
  · exact fun h => ⟨X, h, rfl⟩

/-- The differential restricted to a pair of corresponding subspaces. -/
def spaceEquiv {V : Submodule ℝ B} {U : Submodule ℝ A}
    (hv : V ≤ S.lieAlgebra.toSubmodule) (hu : U ≤ R.lieAlgebra.toSubmodule)
    (he : ∀ X : S.lieAlgebra, (X : B) ∈ V ↔ (D X : A) ∈ U) : V ≃ₗ[ℝ] U where
  toFun X := ⟨D ⟨X, hv X.property⟩, (he _).mp X.property⟩
  invFun Y := ⟨(D).symm ⟨Y, hu Y.property⟩, (he _).mpr (by rw [LieEquiv.apply_symm_apply]; exact Y.property)⟩
  left_inv X := by
    apply Subtype.ext
    exact congrArg (fun x : S.lieAlgebra => (x : B)) ((D).symm_apply_apply (⟨X, hv X.property⟩ : S.lieAlgebra))
  right_inv Y := by
    apply Subtype.ext
    exact congrArg (fun x : R.lieAlgebra => (x : A)) ((D).apply_symm_apply (⟨Y, hu Y.property⟩ : R.lieAlgebra))
  map_add' X Y := by
    apply Subtype.ext
    exact congrArg (fun x : R.lieAlgebra => (x : A)) (map_add D (⟨X, hv X.property⟩ : S.lieAlgebra) ⟨Y, hv Y.property⟩)
  map_smul' t X := by
    apply Subtype.ext
    exact congrArg (fun x : R.lieAlgebra => (x : A)) (map_smul D t (⟨X, hv X.property⟩ : S.lieAlgebra))

variable (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
  (P : ParabolicPair R) (hm : P.IsMinimal)
include ht hs hm

private theorem minimal_liftSpace (X : B) (hX : X ∈ S.lieAlgebra) (hd : S.dagger X = X)
    (hc : ∀ Y ∈ hp.liftSpace P.splitPart, Y * X = X * Y) : X ∈ hp.liftSpace P.splitPart := by
  let Z : S.lieAlgebra := ⟨X, hX⟩
  apply (hp.mem_liftSpace _ Z).mpr
  refine hm _ (D Z).property ((hp.dagger_eq_iff ht hs Z).mpr hd) ?_
  intro Y hY
  obtain ⟨W, hw⟩ := (D).surjective (⟨Y, P.splitPart_le hY⟩ : R.lieAlgebra)
  have he : (D W : A) = Y := congrArg Subtype.val hw
  rw [← he]
  exact (hp.commute_iff W Z).mpr (hc W ((hp.mem_liftSpace _ W).mpr (he.symm ▸ hY)))

/-- Lift a minimal parabolic pair by lifting its split component and regular element. -/
def liftMinimal (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (P : ParabolicPair R) (hm : P.IsMinimal) : ParabolicPair S where
  splitPart := hp.liftSpace P.splitPart
  splitPart_le := hp.liftSpace_le _
  dagger_eq := by
    rintro _ ⟨Y, hy, rfl⟩
    exact (hp.dagger_eq_iff ht hs Y).mp (P.dagger_eq _ hy)
  commute := by
    rintro _ ⟨Y, hy, rfl⟩ _ ⟨Z, hz, rfl⟩
    exact (hp.commute_iff Y Z).mp (P.commute _ hy _ hz)
  mem_splitPart := by
    intro X hx hd hc
    refine hp.minimal_liftSpace ht hs P hm X hx hd ?_
    rintro _ ⟨Y, hy, rfl⟩
    symm
    apply hc _ Y.property
    rintro _ ⟨Z, hz, rfl⟩
    exact (hp.commute_iff Z Y).mp (P.commute _ hz _ hy)
  regular := (D).symm ⟨P.regular, P.splitPart_le P.regular_mem⟩
  regular_mem := by
    apply (hp.mem_liftSpace _ _).mpr
    rw [LieEquiv.apply_symm_apply]
    exact P.regular_mem
  regular_spec := by
    rintro X hx hc _ ⟨Y, hy, rfl⟩
    let Z : S.lieAlgebra := ⟨X, hx⟩
    have he := (hp.commute_iff ((D).symm ⟨P.regular, P.splitPart_le P.regular_mem⟩) Z).mpr hc
    rw [LieEquiv.apply_symm_apply] at he
    exact (hp.commute_iff Y Z).mp (P.regular_spec _ (D Z).property he _ hy)

theorem isMinimal_liftMinimal : (hp.liftMinimal ht hs P hm).IsMinimal :=
  hp.minimal_liftSpace ht hs P hm

/-- Identification of split components of the two minimal parabolics. -/
def splitEquiv (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (P : ParabolicPair R) (hm : P.IsMinimal) :
    (hp.liftMinimal ht hs P hm).splitPart ≃ₗ[ℝ] P.splitPart :=
  hp.spaceEquiv (hp.liftSpace_le _) P.splitPart_le (hp.mem_liftSpace _)

theorem splitEquiv_regularElement :
    hp.splitEquiv ht hs P hm (hp.liftMinimal ht hs P hm).regularElement = P.regularElement := by
  apply Subtype.ext
  exact congrArg (fun x : R.lieAlgebra => (x : A)) ((D).apply_symm_apply
    (⟨P.regular, P.splitPart_le P.regular_mem⟩ : R.lieAlgebra))

end Langlands.RealReductive.IsCompactCartanCover
