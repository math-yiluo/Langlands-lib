import Langlands.Stabilization.Global.HeckeOrigin
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SplitTorusCharacterDescent
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # The twisted central height from rational points of a split torus -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.Stabilization.Global.HeckeCentralPower
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (θ : G ≅ G)

/-- A uniform exponent on rational points of the split component suffices. -/
def Killed (n : ℕ) : Prop :=
  ∀ x : rationalPoints (canonicalTorus F G).toGrp,
    let z := rationalPoints.map (canonicalComponent F G) x
    (rationalPoints.map θ.hom z * z) ^ n = 1

theorem log_neg (hG : IsConnectedReductive G) {n : ℕ} (hn : 0 < n) (h : Killed θ n)
    (x : AdelicGroupPoints F G) :
    characterLog F G (AdelicGroupPoints.map F G G θ.hom x) = - characterLog F G x := by
  have he (χ : rationalCharacters G) : n • (characterRestrict θ.hom χ + χ) = 0 := by
    apply canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply (isSplitComponent_canonicalComponent F G).1.1.1.hom_ext_kpoints
    intro a
    apply (Gm.affinePointsEquiv (𝟙 _)).injective
    change rationalCharacterEval (characterRestrict (canonicalComponent F G)
        (n • (characterRestrict θ.hom χ + χ))) a =
      rationalCharacterEval (characterRestrict (canonicalComponent F G) 0) a
    rw [map_zero, rationalCharacterEval_zero, rationalCharacterEval_characterRestrict,
      ← rationalCharacterEvalHom_apply, map_nsmul]
    change (rationalCharacterEval (characterRestrict θ.hom χ + χ) ^ n)
      (rationalPoints.map (canonicalComponent F G) a) = 1
    rw [MonoidHom.pow_apply, rationalCharacterEval_add,
      rationalCharacterEval_characterRestrict, ← map_mul, ← map_pow, h a, map_one]
  rw [characterLog_map]
  apply AddMonoidHom.ext
  intro χ
  let ℓ : rationalCharacters G →+ ℝ := characterLog F G x
  have hz := congrArg ℓ (he χ)
  rw [map_nsmul, map_add, map_zero, nsmul_eq_mul] at hz
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne'))

theorem inversion (hG : IsConnectedReductive G) {n : ℕ} (hn : 0 < n) (h : Killed θ n)
    (z : AdelicGroupPoints F G) (hz : z ∈ canonicalSubgroup F G) :
    AdelicGroupPoints.map F G G θ.hom z = z⁻¹ := by
  let a : canonicalSubgroup F G := ⟨_, map_mem_canonicalSubgroup θ hz⟩
  let b : canonicalSubgroup F G := ⟨_, (canonicalSubgroup F G).inv_mem hz⟩
  suffices a = b from congrArg Subtype.val this
  apply (positiveCentreLogEquiv F G hG).injective
  rw [positiveCentreLogEquiv_apply, positiveCentreLogEquiv_apply]
  change Multiplicative.ofAdd (characterLog F G (AdelicGroupPoints.map F G G θ.hom z)) =
    Multiplicative.ofAdd (characterLog F G z⁻¹)
  rw [log_neg θ hG hn h]
  exact (map_inv (characterLogHom F G) z).symm

omit [NumberField F] in
theorem finite (hf : Finite (Subgroup.center (rationalPoints G))) :
    ∃ n, 0 < n ∧ Killed θ n := by
  refine ⟨Nat.card (Subgroup.center (rationalPoints G)), Nat.card_pos, ?_⟩
  intro a
  let i := canonicalComponent F G
  let z := rationalPoints.map i a
  have hz : z ∈ Subgroup.center (rationalPoints G) :=
    (isSplitComponent_canonicalComponent F G).1.range_le_center ⟨a,rfl⟩
  have hz' : rationalPoints.map θ.hom z ∈ Subgroup.center (rationalPoints G) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : rationalPoints.map θ.hom (rationalPoints.map θ.inv y) = y := by
      simp [rationalPoints.map_apply]
      have hθ := congrArg (fun f : G ⟶ G => f.hom.hom) θ.inv_hom_id
      change θ.inv.hom.hom ≫ θ.hom.hom.hom = 𝟙 G.X at hθ
      rw [hθ, Category.comp_id]
    have he := congrArg (rationalPoints.map θ.hom)
      (Subgroup.mem_center_iff.mp hz (rationalPoints.map θ.inv y))
    rwa [map_mul, map_mul, hy] at he
  let w : Subgroup.center (rationalPoints G) := ⟨_, (Subgroup.center _).mul_mem hz' hz⟩
  have hw : w ^ Nat.card (Subgroup.center (rationalPoints G)) = 1 := pow_card_eq_one'
  exact congrArg Subtype.val hw

open GaloisPointComparison Langlands.Endoscopy.Truncation
open Matrix.GeneralLinearGroup

variable {E : Type} [Field E] [Algebra F E]

omit [NumberField F] in
/-- Even a character defined only over `E` takes values in `F` on the
rational points of the split component. -/
theorem fixed (σ : E ≃ₐ[F] E) (δ : rationalCharacters (baseChanged F E G))
    (x : rationalPoints (canonicalTorus F G).toGrp) :
    let z := rationalPoints.map (canonicalComponent F G) x
    let s := rationalCharacterEval δ (rationalExtend F E G z)
    Units.map σ.toRingEquiv.toRingHom s = s := by
  dsimp only
  let T := canonicalTorus F G
  let b := baseMap F E
  let f := (GroupScheme.baseChange b).map (canonicalComponent F G)
  have hT : IsSplitTorus T.toGrp := (isSplitComponent_canonicalComponent F G).1.1.1
  obtain ⟨χ, hχ⟩ := (hT.characterLattice_baseChange_bijective b T).surjective
    (rationalCharacters.equivCharacterLattice ((CommGroupScheme.baseChange b).obj T)
      (characterRestrict f δ))
  let ψ := (rationalCharacters.equivCharacterLattice T).symm χ
  have he : rationalCharacters.baseChange b ψ = characterRestrict f δ := hχ
  rw [rationalExtend_map, ← rationalCharacterEval_characterRestrict, ← he,
    rationalCharacterEval_extend]
  apply Units.ext
  exact σ.commutes _

private theorem pinned_scalar {n : ℕ} (s : Eˣ) :
    pinnedMatrix n E (scalar (Fin n) s) = (scalar (Fin n) s)⁻¹ := by
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry, ← map_inv]
  change (-1 : E) ^ i.val * (Matrix.scalar (Fin n) s⁻¹.val) j.rev i.rev * (-1) ^ j.val =
    (Matrix.scalar (Fin n) s⁻¹.val) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, mul_comm _ (s⁻¹.val), mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · have hrev : j.rev ≠ i.rev := fun h => hij (by simpa using congrArg Fin.rev h.symm)
    simp [Matrix.scalar_apply, hij, hrev]

omit [NumberField F] in
/-- The conjugate pinned twist, using a determinant coordinate over `E`. -/
theorem matrix {n : ℕ} (σ : E ≃ₐ[F] E)
    (e : rationalPoints G ≃* Matrix.GeneralLinearGroup (Fin n) E)
    (δ : rationalCharacters (baseChanged F E G))
    (hd : ∀ z, rationalCharacterEval δ (rationalExtend F E G z) = (e z).det)
    (ht : ∀ z, e (rationalPoints.map θ.hom z) =
      pinnedMatrix n E (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (e z))) :
    Killed θ n := by
  intro a
  let z := rationalPoints.map (canonicalComponent F G) a
  have hz : z ∈ Subgroup.center (rationalPoints G) :=
    (isSplitComponent_canonicalComponent F G).1.range_le_center ⟨a, rfl⟩
  have hc : e z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) E) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
  rw [center_eq_range_scalar] at hc
  obtain ⟨s, hs⟩ := hc
  have hfix := fixed σ δ a
  change Units.map σ.toRingEquiv.toRingHom (rationalCharacterEval δ (rationalExtend F E G z)) =
    rationalCharacterEval δ (rationalExtend F E G z) at hfix
  rw [hd, ← hs, det_scalar, Fintype.card_fin] at hfix
  apply e.injective
  change e ((rationalPoints.map θ.hom z * z) ^ n) = e 1
  rw [map_pow, map_one, map_mul, ht, ← hs, Matrix.GeneralLinearGroup.map_scalar,
    pinned_scalar, ← map_inv, ← map_mul, ← map_pow, mul_pow, inv_pow, ← map_pow,
    hfix, inv_mul_cancel, map_one]

theorem fixed_one (hG : IsConnectedReductive G) {n : ℕ} (hn : 0 < n) (h : Killed θ n)
    (z : AdelicGroupPoints F G) (hz : z ∈ canonicalSubgroup F G)
    (hf : AdelicGroupPoints.map F G G θ.hom z = z) : z = 1 := by
  have he := log_neg θ hG hn h z
  rw [hf] at he
  have hl : characterLog F G z = 0 := by
    apply AddMonoidHom.ext
    intro χ
    have hc : characterLog F G z χ = - characterLog F G z χ :=
      DFunLike.congr_fun he χ
    change characterLog F G z χ = 0
    linarith
  let a : canonicalSubgroup F G := ⟨z, hz⟩
  suffices a = 1 from congrArg Subtype.val this
  apply (positiveCentreLogEquiv F G hG).injective
  rw [map_one, positiveCentreLogEquiv_apply]
  exact congrArg Multiplicative.ofAdd hl

open Langlands.Stabilization.Spectral
open Langlands.TraceFormula.AdelicGroupAutomorphism

variable {T : AdelicTwist F G} [IsAffineHom G.X.hom] (D : HeckeData F G)
  (M : AdelicDiscreteModel T)

/-- Only the fixed positive centre is forced to disappear. -/
structure Conclusion : Prop where
  inverted : ∀ z ∈ canonicalSubgroup F G, D.θ z = z⁻¹
  height : Subsingleton M.A
  trivial : D.X ⊓ canonicalSubgroup F G = ⊥
  character : D.X ≤ canonicalSubgroup F G → D.X = ⊥ ∧ ∀ z : D.X, D.χ z = 1

theorem comparison (ht : ∀ x, D.θ x = adelicAut F T.theta x)
    (h : ∃ n, 0 < n ∧ Killed T.theta.asIso n) : Conclusion D M := by
  obtain ⟨n, hn, h⟩ := h
  have hi (z) (hz : z ∈ canonicalSubgroup F G) :=
    inversion T.theta.asIso M.induction.hG hn h z hz
  have hb : D.X ⊓ canonicalSubgroup F G = ⊥ := by
    apply bot_unique
    intro z hz
    apply Subgroup.mem_bot.mpr
    apply fixed_one T.theta.asIso M.induction.hG hn h z hz.2
    exact (ht z).symm.trans (D.fixed ⟨z, hz.1⟩)
  refine ⟨fun z hz => (ht z).trans (hi z hz),
    HeckeOrigin.height_zero M (fun z hz => (M.theta z).trans (hi z hz)), hb, ?_⟩
  intro hp
  rw [inf_eq_left.mpr hp] at hb
  refine ⟨hb, fun z => ?_⟩
  have hz : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (hb ▸ z.property))
  rw [hz, map_one]

end Langlands.Stabilization.Global.HeckeCentralPower

namespace Langlands.Stabilization.Global
open Spectral HeckeCentralPower GaloisPointComparison Langlands.Endoscopy.Truncation

/-- Rational criteria for the central normalization of the twisted comparison. -/
def HeckeCentralPowerStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {T : AdelicTwist F G} (D : HeckeData F G) (M : AdelicDiscreteModel T),
    (∀ x, D.θ x = Langlands.TraceFormula.AdelicGroupAutomorphism.adelicAut F T.theta x) →
    ((∃ n, 0 < n ∧ Killed T.theta.asIso n) → Conclusion D M) ∧
    (Finite (Subgroup.center (rationalPoints G)) → Conclusion D M) ∧
    ∀ {E : Type} [Field E] [Algebra F E] {n : ℕ}, 0 < n → ∀ (σ : E ≃ₐ[F] E)
      (e : rationalPoints G ≃* Matrix.GeneralLinearGroup (Fin n) E)
      (δ : rationalCharacters (baseChanged F E G)),
      (∀ z, rationalCharacterEval δ (rationalExtend F E G z) = (e z).det) →
      (∀ z, e (rationalPoints.map T.theta.asIso.hom z) =
        pinnedMatrix n E (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (e z))) →
      Conclusion D M

end Langlands.Stabilization.Global
