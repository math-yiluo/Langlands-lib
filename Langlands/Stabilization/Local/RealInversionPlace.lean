import Langlands.Stabilization.Local.RealInversion
import Langlands.ClassFieldTheory.Global.IdeleArchimedean

/-! # The distinguished complex factor and the quadratic action -/

noncomputable section
namespace Langlands.Stabilization.Local.RealInversion

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global
open scoped NumberField

universe u

variable {F E : Type u} [Field F] [Field E] [NumberField E]
  {w : NumberField.InfinitePlace E}

abbrev complexUnit (h : w.IsComplex) (z : ℂˣ) : w.Completionˣ :=
  Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex h).symm.toMonoidHom z

omit [NumberField E] in
theorem embedding_complexUnit (h : w.IsComplex) (z : ℂˣ) :
    InfinitePlace.Completion.extensionEmbedding w (complexUnit h z) = z.val :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex h).apply_symm_apply _

theorem atComplex_injective (h : w.IsComplex) : Function.Injective (atComplex h) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro z hz
  let x := IdeleGroup.ofCompletion (𝓞 E) E w (complexUnit h z)
  have hx : x ∈ principalIdeles E := (QuotientGroup.eq_one_iff x).mp hz
  obtain ⟨y, hy⟩ := hx
  have hy1 : y = 1 := by
    apply Units.ext
    obtain ⟨P, hP, hPr⟩ :=
      (Ring.not_isField_iff_exists_prime (R := 𝓞 E)).mp (RingOfIntegers.not_isField E)
    let v : Global.FinitePlace E := ⟨P, hPr, hP⟩
    apply (algebraMap E (FiniteCompletion E v)).injective
    rw [Units.val_one, map_one]
    exact congrArg (fun a : Ideles E => finiteProjection E v a.val) hy
  rw [hy1, map_one] at hy
  apply Units.ext
  rw [← embedding_complexUnit h z, ← ideleInfiniteCoordinate_ofCompletion_self w (complexUnit h z)]
  change InfinitePlace.Completion.extensionEmbedding w (ideleInfiniteCoordinate w x) = _
  rw [← hy, map_one, Units.val_one, map_one, Units.val_one]

variable [NumberField F] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  (hw : w.IsRamified F) {σ : E ≃ₐ[F] E}

local instance quadraticFinite : FiniteDimensional F E :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

omit [NumberField E] in
theorem card_aut : Nat.card (E ≃ₐ[F] E) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

omit [NumberField E] in
include hw in
theorem stabilizes (τ : E ≃ₐ[F] E) : τ ∈ MulAction.stabilizer (E ≃ₐ[F] E) w := by
  have htop : MulAction.stabilizer (E ≃ₐ[F] E) w = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [card_aut]
    exact NumberField.InfinitePlace.isRamified_iff_card_stabilizer_eq_two.mp hw
  rw [htop]
  exact Subgroup.mem_top _

omit [NumberField E] in
include hw in
theorem unique_above (v : NumberField.InfinitePlace E)
    (hv : v.comap (algebraMap F E) = w.comap (algebraMap F E)) : v = w := by
  obtain ⟨τ, hτ⟩ := NumberField.InfinitePlace.exists_smul_eq_of_comap_eq hv.symm
  exact hτ.symm.trans (MulAction.mem_stabilizer_iff.mp (stabilizes hw τ))

theorem conjugate_atComplex (hσ : σ ≠ 1) (z : ℂˣ) :
    ideleClassEquiv σ.toRingEquiv (atComplex hw.isComplex z) =
      atComplex hw.isComplex (conjugate z) := by
  have hs := stabilizes hw σ
  have hc := Reciprocity.isConj_of_mem_stabilizer w hs hσ
  let y := complexUnit hw.isComplex z
  let x := IdeleGroup.ofCompletion (𝓞 E) E w y
  have hy : ideleInfiniteCoordinate w (relativeIdeleAut F E σ x) =
      complexUnit hw.isComplex (conjugate z) := by
    apply Units.ext
    apply (InfinitePlace.Completion.extensionEmbedding w).injective
    rw [extensionEmbedding_ideleInfiniteCoordinate_of_isConj hc, embedding_complexUnit,
      ideleInfiniteCoordinate_ofCompletion_self, embedding_complexUnit]
    rfl
  change ideleClassMap E (relativeIdeleAut F E σ x) =
    ideleClassMap E (IdeleGroup.ofCompletion (𝓞 E) E w (complexUnit hw.isComplex (conjugate z)))
  rw [← hy]
  exact congrArg (ideleClassMap E) (relativeIdeleAut_ofCompletion_of_eq
    ((infinitePlaceEquiv_eq_self_iff σ w).mpr hs) y)

theorem act_twice (σ : E ≃ₐ[F] E) (a : IdeleClasses E) :
    ideleClassEquiv σ.toRingEquiv (ideleClassEquiv σ.toRingEquiv a) = a := by
  have hσσ : σ * σ = 1 := by
    rw [← pow_two, ← card_aut (F := F) (E := E)]
    exact pow_card_eq_one'
  change (ideleClassEquiv σ.toRingEquiv).trans (ideleClassEquiv σ.toRingEquiv) a = _
  rw [← ideleClassEquiv_trans]
  change ideleClassEquiv (σ * σ).toRingEquiv a = _
  rw [hσσ]
  exact DFunLike.congr_fun (ideleClassEquiv_refl (K := E)) a

end Langlands.Stabilization.Local.RealInversion
