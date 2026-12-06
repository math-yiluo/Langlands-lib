import Langlands.GroupScheme.Rational.GeneralLinearProductRootDatum
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Reductive.GeneralLinearWeyl
import Langlands.GroupScheme.Reductive.LocalSplitCorootTransport
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.LinearAlgebra.RootDatumCoweightFace

/-! # The split pinning of the general linear product -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinearProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I]

local notation "coords" => Option (I × Fin n)

/-- A family of block permutations acts on the matrix coordinates and fixes the scalar
coordinate. -/
def diagonalCoordinatePerm (w : I → Equiv.Perm (Fin n)) : Equiv.Perm coords where
  toFun := Option.map fun p => (p.1, w p.1 p.2)
  invFun := Option.map fun p => (p.1, (w p.1).symm p.2)
  left_inv := by
    rintro (_ | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro (_ | ⟨i, j⟩) <;> simp

variable (k : Type u) [Field k]

local notation "R" => CommRingCat.of k
local notation "S" => Spec R
local notation "T" => diagonalFactorTorus n I R
local notation "G" => groupScheme n I R
local notation "C" => splitTorus.characterLatticeEquiv k coords
local notation "P" => diagonalRootDatum n I k

/-- The action of the block permutations on diagonal characters, by pullback along the
inverse coordinate permutation. -/
def diagonalPermutationAction :
    (I → Equiv.Perm (Fin n)) →* (characterLattice T ≃ₗ[ℤ] characterLattice T) where
  toFun w := (((C).toIntLinearEquiv).trans
    (LinearEquiv.funCongrLeft ℤ ℤ (diagonalCoordinatePerm n I w).symm)).trans
    (C).symm.toIntLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro χ
    apply (C).injective
    change (C) ((C).symm _) = (C) χ
    rw [AddEquiv.apply_symm_apply]
    funext c
    cases c <;> rfl
  map_mul' w v := by
    apply LinearEquiv.ext
    intro χ
    apply (C).injective
    change (C) ((C).symm ((C) χ ∘ (diagonalCoordinatePerm n I (w * v)).symm)) =
      (C) ((C).symm ((C) ((C).symm ((C) χ ∘ (diagonalCoordinatePerm n I v).symm)) ∘
        (diagonalCoordinatePerm n I w).symm))
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    funext c
    cases c
    · rfl
    · rfl

omit [DecidableEq I] in
theorem characterLatticeEquiv_diagonalPermutationAction (w : I → Equiv.Perm (Fin n))
    (χ : characterLattice T) :
    (C) (diagonalPermutationAction n I k w χ) = (C) χ ∘ (diagonalCoordinatePerm n I w).symm :=
  AddEquiv.apply_symm_apply (C) _

private def diagonalPermIso (w : I → Equiv.Perm (Fin n)) : T ≅ T :=
  (splitTorus.exponentCommIso S coords
    (LinearEquiv.funCongrLeft ℤ ℤ (diagonalCoordinatePerm n I w).symm)).symm

private theorem diagonalPermIso_hom_proj (w : I → Equiv.Perm (Fin n)) (c : coords) :
    (diagonalPermIso n I k w).hom ≫ splitTorus.proj S coords c =
      splitTorus.proj S coords ((diagonalCoordinatePerm n I w).symm c) := by
  let e := diagonalCoordinatePerm n I w
  change splitTorus.exponentHom S coords coords (LinearEquiv.funCongrLeft ℤ ℤ e).toLinearMap ≫
    splitTorus.proj S coords c = _
  rw [splitTorus.exponentHom_comp_proj, ← splitTorus.exponentCharacter_single coords (e.symm c)]
  congr 1
  funext b
  change (Pi.single c (1 : ℤ) : coords → ℤ) (e b) =
    (Pi.single (e.symm c) (1 : ℤ) : coords → ℤ) b
  simp only [Pi.single_apply, Equiv.eq_symm_apply]

private theorem pointsEquiv_diagonalPermIso (w : I → Equiv.Perm (Fin n)) (U : Over S)
    (x : U ⟶ (T).X) (c : coords) :
    splitTorus.pointsEquiv coords U
      (x ≫ (CommGroupScheme.groupHom (diagonalPermIso n I k w).hom).hom.hom) c =
        splitTorus.pointsEquiv coords U x ((diagonalCoordinatePerm n I w).symm c) := by
  rw [splitTorus.pointsEquiv_apply, splitTorus.pointsEquiv_apply, Category.assoc,
    ← Grp.comp_hom_hom]
  exact congrArg (fun f : (T).toGrp ⟶ (Gm S).toGrp =>
    Gm.pointsEquiv S U (x ≫ f.hom.hom))
    (congrArg CommGroupScheme.groupHom (diagonalPermIso_hom_proj n I k w c))

private theorem characterAut_diagonalPermIso (w : I → Equiv.Perm (Fin n)) :
    characterAut (diagonalPermIso n I k w) = diagonalPermutationAction n I k w := by
  apply LinearEquiv.ext
  intro χ
  let m := (C) χ
  have hχ : χ = splitTorus.exponentCharacter S coords m := by
    rw [← AddEquiv.symm_apply_apply (C) χ, splitTorus.characterLatticeEquiv_symm_eq]
    rfl
  rw [hχ]
  change characterAut (diagonalPermIso n I k w) (splitTorus.exponentCharacter S coords m) = _
  rw [diagonalPermIso, splitTorus.characterAut_exponentCommIso_symm]
  change _ = (C).symm ((C) (splitTorus.exponentCharacter S coords m) ∘
    (diagonalCoordinatePerm n I w).symm)
  rw [← hχ, splitTorus.characterLatticeEquiv_symm_eq]
  rfl

private def diagonalPermPoint (w : I → Equiv.Perm (Fin n)) : Over.mk (𝟙 S) ⟶ (G).X :=
  (pointsEquiv n I R (Over.mk (𝟙 S))).symm (fun i => GeneralLinear.permGL _ (w i), 1)

omit [DecidableEq I] in
private theorem pointsEquiv_constantPoint_diagonalPermPoint (w : I → Equiv.Perm (Fin n))
    (U : Over S) :
    pointsEquiv n I R U ((G).constantPoint (diagonalPermPoint n I k w) U) =
      (fun i => GeneralLinear.permGL _ (w i), 1) := by
  change pointsEquiv n I R U (_ ≫ diagonalPermPoint n I k w) = _
  rw [pointsEquiv_naturality, diagonalPermPoint, MulEquiv.apply_symm_apply]
  refine Prod.ext (funext fun i => GeneralLinear.map_permGL _ (w i)) ?_
  exact map_one _

private theorem isNormalizingPoint_diagonalPermPoint (w : I → Equiv.Perm (Fin n)) :
    IsNormalizingPoint (diagonalFactorInclusion n I R) (diagonalPermPoint n I k w)
      (diagonalPermIso n I k w) := by
  apply hom_ext_points
  intro U x
  apply (pointsEquiv n I R U).injective
  rw [Grp.comp_hom_hom, ← Category.assoc,
    GroupScheme.comp_innerIso_hom (G) (diagonalPermPoint n I k w) U
      (x ≫ (diagonalFactorInclusion n I R).hom.hom), Grp.comp_hom_hom,
    ← Category.assoc, map_mul, map_mul, map_inv, pointsEquiv_diagonalFactorInclusion,
    pointsEquiv_diagonalFactorInclusion, pointsEquiv_constantPoint_diagonalPermPoint]
  apply Prod.ext
  · funext i
    change GeneralLinear.permGL _ (w i) * GeneralLinear.diagonalTorusUnits (Fin n) _
      (fun j => splitTorus.pointsEquiv coords U x (some (i, j.down))) *
      (GeneralLinear.permGL _ (w i))⁻¹ = _
    rw [GeneralLinear.permGL_conj_diagonalTorusUnits]
    congr 1
    funext j
    rw [pointsEquiv_diagonalPermIso]
    rfl
  · change 1 * splitTorus.pointsEquiv coords U x none * (1 : Γ(U.left, ⊤)ˣ)⁻¹ = _
    rw [one_mul, inv_one, mul_one, pointsEquiv_diagonalPermIso]
    rfl

/-- The transposition of the two coordinates of a root, acting trivially in other blocks. -/
def diagonalRootSwap (a : DiagonalRootIndex n I) (i : I) : Equiv.Perm (Fin n) :=
  if i = a.1 then Equiv.swap a.2.val.1 a.2.val.2 else 1

omit [Fintype I] in
private theorem diagonalCoordinatePerm_rootSwap_symm (a : DiagonalRootIndex n I) :
    (diagonalCoordinatePerm n I (diagonalRootSwap n I a)).symm =
      Equiv.swap (some (a.1, a.2.val.1)) (some (a.1, a.2.val.2)) := by
  rcases a with ⟨i, ⟨⟨j, l⟩, hjl⟩⟩
  apply Equiv.ext
  intro c
  rcases c with _ | ⟨i', c⟩
  · change (none : coords) = Equiv.swap (some (i, j)) (some (i, l)) none
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  · change some (i', (diagonalRootSwap n I ⟨i, ⟨(j, l), hjl⟩⟩ i').symm c) = _
    by_cases h : i' = i
    · subst i'
      simp [diagonalRootSwap, ← Equiv.Perm.inv_def, Equiv.swap_inv, Equiv.swap_apply_def]
      split_ifs <;> rfl
    · simp [diagonalRootSwap, ← Equiv.Perm.inv_def, Equiv.swap_apply_def, h]

theorem diagonalRootDatum_coroot' (a : DiagonalRootIndex n I) (χ : characterLattice T) :
    (P).coroot' a χ = (C) χ (some (a.1, a.2.val.1)) - (C) χ (some (a.1, a.2.val.2)) := by
  change (P).toLinearMap χ ((P).coroot a) = _
  rw [diagonalRootDatum_toLinearMap, splitTorus.latticePairing_eq_sum,
    diagonalRootDatum_coroot_coords]
  simp [Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

theorem diagonalRootDatum_root' (a : DiagonalRootIndex n I) (ν : cocharacterLattice T) :
    (P).root' a ν =
      splitTorus.cocharacterLatticeEquiv k coords ν (some (a.1, a.2.val.1)) -
        splitTorus.cocharacterLatticeEquiv k coords ν (some (a.1, a.2.val.2)) := by
  change (P).toLinearMap ((P).root a) ν = _
  rw [diagonalRootDatum_toLinearMap, splitTorus.latticePairing_eq_sum, diagonalRootDatum_root_coords]
  simp [Pi.sub_apply, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

theorem diagonalRootDatum_reflection (a : DiagonalRootIndex n I) :
    (P).reflection a = diagonalPermutationAction n I k (diagonalRootSwap n I a) := by
  apply LinearEquiv.ext
  intro χ
  apply (C).injective
  rw [RootPairing.reflection_apply, (C).map_sub]
  rw [show (C) ((P).coroot' a χ • (P).root a) =
    (P).coroot' a χ • (C) ((P).root a) from (C).toIntLinearEquiv.map_smul _ _]
  rw [diagonalRootDatum_coroot',
    diagonalRootDatum_root_coords, characterLatticeEquiv_diagonalPermutationAction,
    diagonalCoordinatePerm_rootSwap_symm]
  funext c
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
  let b₁ : coords := some (a.1, a.2.val.1)
  let b₂ : coords := some (a.1, a.2.val.2)
  have h : b₁ ≠ b₂ := fun h => a.2.property (congrArg Prod.snd (Option.some.inj h))
  change (C) χ c - ((C) χ b₁ - (C) χ b₂) *
    ((Pi.single b₁ (1 : ℤ) : coords → ℤ) c - (Pi.single b₂ (1 : ℤ) : coords → ℤ) c) =
    (C) χ (Equiv.swap b₁ b₂ c)
  by_cases h₁ : c = b₁
  · subst c
    simp [h]
  · by_cases h₂ : c = b₂
    · subst c
      simp [h.symm]
    · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem isRootDatumOf_diagonalRootDatum :
    IsRootDatumOf (diagonalFactorInclusion n I R) (P) := by
  refine ⟨diagonalRootDatum_toLinearMap n I k, diagonalRootDatum_root_range n I k, fun a => ?_⟩
  exact ⟨diagonalPermPoint n I k (diagonalRootSwap n I a),
    diagonalPermIso n I k (diagonalRootSwap n I a),
    isNormalizingPoint_diagonalPermPoint n I k (diagonalRootSwap n I a),
    (characterAut_diagonalPermIso n I k _).trans (diagonalRootDatum_reflection n I k a).symm⟩

/-- The base of the product datum can be chosen with all simple roots given by consecutive
diagonal entries in one matrix block. -/
theorem exists_diagonalRootDatum_base :
    ∃ B : (P).Base, ∀ a ∈ B.support, a.2.val.2.val = a.2.val.1.val + 1 := by
  classical
  have : (P).IsReduced := diagonalRootDatum_isReduced n I k
  let ν := (splitTorus.cocharacterLatticeEquiv k coords).symm
    (fun c => c.elim 0 fun p => (n : ℤ) - (p.2.val : ℤ))
  have hν (a : DiagonalRootIndex n I) : (P).root' a ν =
      (a.2.val.2.val : ℤ) - (a.2.val.1.val : ℤ) := by
    rw [diagonalRootDatum_root', AddEquiv.apply_symm_apply]
    simp
  have hreg (a : DiagonalRootIndex n I) : (P).root' a ν ≠ 0 := by
    rw [hν, sub_ne_zero]
    exact fun h => a.2.property (Fin.ext (Nat.cast_inj.mp h).symm)
  obtain ⟨B, hB⟩ := Langlands.LinearAlgebra.RootDatumCoweightFace.exists_base_support (P) ν hreg
  refine ⟨B, fun a ha => ?_⟩
  have ha' : a ∈ IsAddIndecomposable.baseOf (P).root ((P).flip.toLinearMap ν : _ →+ ℤ) := by
    rw [← hB]
    exact Finset.mem_coe.mpr ha
  rcases a with ⟨i, ⟨⟨j, l⟩, hjl⟩⟩
  rcases ha' with ⟨hpos, hind⟩
  change 0 < (P).root' ⟨i, ⟨(j, l), hjl⟩⟩ ν at hpos
  rw [hν] at hpos
  change 0 < (l.val : ℤ) - (j.val : ℤ) at hpos
  change l.val = j.val + 1
  by_contra hne
  have hz : j.val + 1 < l.val := by omega
  let z : Fin n := ⟨j.val + 1, hz.trans l.isLt⟩
  have hjz : j ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this
  have hzl : z ≠ l := fun h => hz.ne (congrArg Fin.val h)
  let b : DiagonalRootIndex n I := ⟨i, ⟨(j, z), hjz⟩⟩
  let c : DiagonalRootIndex n I := ⟨i, ⟨(z, l), hzl⟩⟩
  have hb : 0 < (P).root' b ν := by rw [hν]; simp [b, z]
  have hc : 0 < (P).root' c ν := by
    rw [hν]
    change 0 < (l.val : ℤ) - (z.val : ℤ)
    dsimp [z]
    omega
  have hsum : (P).root ⟨i, ⟨(j, l), hjl⟩⟩ = (P).root b + (P).root c := by
    apply (C).injective
    rw [(C).map_add, diagonalRootDatum_root_coords, diagonalRootDatum_root_coords,
      diagonalRootDatum_root_coords]
    exact (sub_add_sub_cancel _ _ _).symm
  rcases hind b hb c hc hsum with h | h
  · exact (P).ne_zero b h
  · exact (P).ne_zero c h

variable [IsAlgClosed k]

omit [DecidableEq I] in
theorem isConnectedReductive_groupScheme : IsConnectedReductive (G) :=
  DirectProduct.isConnectedReductive_tensor
    (isConnectedReductive_pi_of_isAlgClosed _
      (fun _ => isConnectedReductive_generalLinear k (Fin n)))
    isSplitTorus_gm.isConnectedReductive

variable [CharZero k]

/-- The split pinning on the product diagonal torus with the specified base. -/
def diagonalSplitPinning (B : (P).Base) : SplitPinning (G) where
  isConnectedReductive := isConnectedReductive_groupScheme n I k
  torus := T
  inclusion := diagonalFactorInclusion n I R
  isSplitTorus := isSplitTorus_splitTorus _
  isMaximalTorus := isMaximalTorus_diagonalFactorInclusion n I (k := k)
  rootIndex := DiagonalRootIndex n I
  rootDatum := P
  isRootDatum := isRootDatumOf_diagonalRootDatum n I k
  isReduced := diagonalRootDatum_isReduced n I k
  base := B
  pinning := RootPinning.ofSplitMaximalTorus (isConnectedReductive_groupScheme n I k)
    (isSplitTorus_splitTorus _) _ (isMaximalTorus_diagonalFactorInclusion n I (k := k)) _
    (isRootDatumOf_diagonalRootDatum n I k) B

end Langlands.GroupScheme.GeneralLinearProduct
