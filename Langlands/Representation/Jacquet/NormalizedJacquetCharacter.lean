import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Jacquet.Parabolic
import Langlands.Group.GL.OppositeBlocks
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Character values of normalized and unnormalized Jacquet modules

For a block shape `B` of `n`, a positive character `δ` of the Levi product `B.Levi F` and a
representation `ρ` of `GL_n(F)`, the normalized Jacquet module `B.normalizedJacquetOf δ ρ`
twisted back by `δ^{1/2}` is equivalent, through `B.jacquetModuleEquiv`, to the unnormalized
action of the block diagonal subgroup `B.leviSubgroup F` on the coinvariants of
`B.unipotentSubgroup F`, transported to `B.Levi F` along `B.leviEquivContinuous F`.
Consequently a character value `c` of the normalized Jacquet module at `m` gives the
character value `δ(m)^{1/2} c` of the unnormalized action at the block diagonal matrix of `m`.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.GeneralLinear.BlockShape

open Langlands.JacquetLanglands
open scoped NNReal

universe uF uV

variable {F : Type uF} [Field F] {n : ℕ} (B : BlockShape n)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The normalized Jacquet module twisted back by `δ^{1/2}` is the unnormalized action of the
block diagonal subgroup, pulled back to the Levi product. -/
def normalizedJacquetOfUntwistEquiv (δ : B.Levi F →* ℝ≥0ˣ)
    (ρ : Representation ℂ (GeneralLinear n F) V) :
    (twist (Jacquet.inverseHalfCharacter δ)⁻¹ (B.normalizedJacquetOf δ ρ)).Equiv
      ((Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
        (B.leviSubgroup_le_normalizer_unipotentSubgroup F)).comp
          (B.leviEquiv F).toMonoidHom) :=
  Representation.Equiv.mk (B.jacquetModuleEquiv ρ) (fun m => by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ x
    change B.jacquetModuleEquiv ρ
        ((((Jacquet.inverseHalfCharacter δ)⁻¹ m : ℂˣ) : ℂ) •
          B.normalizedJacquetOf δ ρ m (B.jacquetMk ρ v)) =
      Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
        (B.leviSubgroup_le_normalizer_unipotentSubgroup F) (B.leviEquiv F m)
        (B.jacquetModuleEquiv ρ (B.jacquetMk ρ v))
    rw [B.normalizedJacquetOf_mk, ← Jacquet.inverseHalfCharacter_apply, smul_smul,
      MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _),
      one_smul]
    rfl)

theorem normalizedJacquetOfUntwistEquiv_apply (δ : B.Levi F →* ℝ≥0ˣ)
    (ρ : Representation ℂ (GeneralLinear n F) V) (x : B.JacquetModule ρ) :
    B.normalizedJacquetOfUntwistEquiv δ ρ x = B.jacquetModuleEquiv ρ x := rfl

/-- The value of the inverse of the inverse half character is the positive square root. -/
theorem inverseHalfCharacter_inv_apply (δ : B.Levi F →* ℝ≥0ˣ) (m : B.Levi F) :
    (((Jacquet.inverseHalfCharacter δ)⁻¹ m : ℂˣ) : ℂ) =
      ((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) := by
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Jacquet.inverseHalfCharacter_apply,
    inv_inv]

section Topology

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The kernel of `(δ^{-1/2})⁻¹` contains the kernel of `δ`, so it is open when that of `δ`
is. -/
theorem isOpen_ker_inverseHalfCharacter_inv (δ : B.Levi F →* ℝ≥0ˣ)
    (hδ : IsOpen (δ.ker : Set (B.Levi F))) :
    IsOpen (((Jacquet.inverseHalfCharacter δ)⁻¹).ker : Set (B.Levi F)) := by
  refine Subgroup.isOpen_mono (fun m hm => ?_) hδ
  have hm' : δ m = 1 := hm
  change (Jacquet.inverseHalfCharacter δ)⁻¹ m = 1
  apply Units.ext
  rw [inverseHalfCharacter_inv_apply, hm']
  simp

/-- Admissibility passes from the normalized Jacquet module to the unnormalized action of the
block diagonal subgroup on the coinvariants of `B.unipotentSubgroup F`. -/
theorem isAdmissible_action_of_normalizedJacquetOf (δ : B.Levi F →* ℝ≥0ˣ)
    (hδ : IsOpen (δ.ker : Set (B.Levi F)))
    (ρ : Representation ℂ (GeneralLinear n F) V)
    (hJ : IsAdmissible (B.normalizedJacquetOf δ ρ)) :
    IsAdmissible (Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.leviSubgroup_le_normalizer_unipotentSubgroup F)) := by
  have htw : IsAdmissible
      (twist (Jacquet.inverseHalfCharacter δ)⁻¹ (B.normalizedJacquetOf δ ρ)) :=
    (isAdmissible_twist_iff _ _ (B.isOpen_ker_inverseHalfCharacter_inv δ hδ)).mpr hJ
  have hpull := (isAdmissible_iff_of_equiv (B.normalizedJacquetOfUntwistEquiv δ ρ)).mp htw
  exact (isAdmissible_comp_continuousMulEquiv_iff _ (B.leviEquivContinuous F)).mp hpull

variable [T2Space (B.Levi F)] [LocallyCompactSpace (B.Levi F)]
  [TotallyDisconnectedSpace (B.Levi F)]
  [T2Space (B.leviSubgroup F)] [LocallyCompactSpace (B.leviSubgroup F)]
  [TotallyDisconnectedSpace (B.leviSubgroup F)]

/-- A character value `c` of the normalized Jacquet module `B.normalizedJacquetOf δ ρ` at `m`
gives the character value `δ(m)^{1/2} c` of the unnormalized action of the block diagonal
subgroup at the block diagonal matrix of `m`. -/
theorem hasCharacterValue_action_of_normalizedJacquetOf (δ : B.Levi F →* ℝ≥0ˣ)
    (hδ : IsOpen (δ.ker : Set (B.Levi F)))
    (ρ : Representation ℂ (GeneralLinear n F) V)
    (hJ : IsAdmissible (B.normalizedJacquetOf δ ρ))
    (hA : IsAdmissible (Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.leviSubgroup_le_normalizer_unipotentSubgroup F)))
    (m : B.Levi F) {c : ℂ} (h : HasCharacterValue (B.normalizedJacquetOf δ ρ) hJ m c) :
    HasCharacterValue (Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
        (B.leviSubgroup_le_normalizer_unipotentSubgroup F)) hA (B.leviEquivContinuous F m)
      (((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) * c) := by
  have htw : IsAdmissible
      (twist (Jacquet.inverseHalfCharacter δ)⁻¹ (B.normalizedJacquetOf δ ρ)) :=
    (isAdmissible_twist_iff _ _ (B.isOpen_ker_inverseHalfCharacter_inv δ hδ)).mpr hJ
  have hpull := (isAdmissible_iff_of_equiv (B.normalizedJacquetOfUntwistEquiv δ ρ)).mp htw
  have h1 := h.twist _ (B.isOpen_ker_inverseHalfCharacter_inv δ hδ) htw
  rw [inverseHalfCharacter_inv_apply] at h1
  have h2 := (hasCharacterValue_iff_of_equivariant _ htw _ hpull
    (B.normalizedJacquetOfUntwistEquiv δ ρ).toLinearEquiv
    (fun g v => Representation.IntertwiningMap.isIntertwining _ _
      (B.normalizedJacquetOfUntwistEquiv δ ρ).toIntertwiningMap g v)
    m _).mp h1
  exact (hasCharacterValue_comp_continuousMulEquiv_iff (B.leviEquivContinuous F) _ hA
    hpull m _).mp h2

end Topology

/-- Character values of normalized and unnormalized Jacquet modules. Let `F` be a topological
field, `B` a block shape of `n` such that the Levi product `B.Levi F` and the block diagonal
subgroup `B.leviSubgroup F` are Hausdorff, locally compact and totally disconnected, `δ` a
positive character of `B.Levi F` with open kernel and `ρ` a complex representation of
`GL_n(F)` whose normalized Jacquet module `B.normalizedJacquetOf δ ρ` is admissible. Then the
action of `B.leviSubgroup F` on the coinvariants of `B.unipotentSubgroup F` is admissible, and
whenever the normalized Jacquet module has the character value `c` at `m`, this action has the
character value `δ(m)^{1/2} c` at the block diagonal matrix of `m`. -/
def NormalizedJacquetCharacterStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F] (n : ℕ)
    (B : BlockShape n) [T2Space (B.Levi F)] [LocallyCompactSpace (B.Levi F)]
    [TotallyDisconnectedSpace (B.Levi F)] [T2Space (B.leviSubgroup F)]
    [LocallyCompactSpace (B.leviSubgroup F)] [TotallyDisconnectedSpace (B.leviSubgroup F)]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (δ : B.Levi F →* ℝ≥0ˣ),
    IsOpen (δ.ker : Set (B.Levi F)) →
    ∀ (ρ : Representation ℂ (GeneralLinear n F) V)
      (hJ : IsAdmissible (B.normalizedJacquetOf δ ρ)),
      ∃ hA : IsAdmissible (Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
          (B.leviSubgroup_le_normalizer_unipotentSubgroup F)),
        ∀ (m : B.Levi F) (c : ℂ), HasCharacterValue (B.normalizedJacquetOf δ ρ) hJ m c →
          HasCharacterValue (Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F)
              (B.leviSubgroup_le_normalizer_unipotentSubgroup F)) hA
            (B.leviEquivContinuous F m) (((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) * c)

theorem normalizedJacquetCharacter : NormalizedJacquetCharacterStatement.{u, v} := by
  intro F _ _ _ n B _ _ _ _ _ _ V _ _ δ hδ ρ hJ
  exact ⟨B.isAdmissible_action_of_normalizedJacquetOf δ hδ ρ hJ, fun m _ h =>
    B.hasCharacterValue_action_of_normalizedJacquetOf δ hδ ρ hJ _ m h⟩

end Langlands.GeneralLinear.BlockShape
