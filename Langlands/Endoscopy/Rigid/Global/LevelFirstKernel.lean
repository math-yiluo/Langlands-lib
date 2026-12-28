import Langlands.Endoscopy.Rigid.Global.LevelFirstCohomology
import Langlands.Endoscopy.Rigid.Global.AdelicRestriction
import Langlands.Endoscopy.Rigid.Global.GlobalVanishingLevel

/-! # Finiteness of the kernel of the degree-one principal map

A cocycle with trivial adelic image is locally principal. On an open normal
subgroup acting trivially on the finite coefficient group, Chebotarev then
forces the cocycle to vanish.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution AdelicComplex GeometricAdeles
open scoped TensorProduct

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

section Local

variable (v : Place F)
local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "L" => AlgebraicClosure (Completion v)

/-- Evaluation of a principal point agrees with extension of scalars. -/
theorem specialize_principalEmbed (p : LevelPoints ι i (AlgebraicClosure F)) :
    Points.specialize ι v (principalEmbed ι i p) =
      embed ι i L (LevelPoints.extendEquiv ι i v p) := by
  apply Points.ext
  intro y
  apply Units.ext
  change evaluate ι v 1 (((p.eval (present ι i y)).val) ⊗ₜ[F] (1 : Langlands.Global.Adeles F)) = _
  rw [evaluate_tmul, map_one, map_one, mul_one]
  rfl

/-- Local triviality of a cocycle in the kernel. The point giving the
coboundary may be taken in the global geometric coefficient group. -/
theorem locally_principal (z : globalZ ι i) (hz : compare ι i z = 1) :
    ∃ p : LevelPoints ι i (AlgebraicClosure F),
      ∀ d : D, z.val (decomp ι v d) = (decomp ι v d • p) / p := by
  obtain ⟨a, ha⟩ := (cls_eq_one (embedZ ι i z)).mp hz
  have hfa : isogeny ι i Ā a = 1 := congrArg (fun x : adelicZ ι i => x.val.2) ha
  obtain ⟨q, hq⟩ := (isogeny_eq_one_iff ι i Ā a).mp hfa
  obtain ⟨p, hp⟩ := (LevelPoints.extendEquiv ι i v).surjective (evaluateLevel ι v i q)
  have hs : Points.specialize ι v a = embed ι i L (LevelPoints.extendEquiv ι i v p) := by
    rw [← hq, hp]
    rfl
  refine ⟨p, fun d => ?_⟩
  have hσ : (decomp ι v d • a) / a = principalEmbed ι i (z.val (decomp ι v d)) :=
    congrArg (fun x : adelicZ ι i => x.val.1 (decomp ι v d)) ha
  apply (LevelPoints.extendEquiv ι i v).injective
  apply embed_injective ι i L
  rw [← specialize_principalEmbed, ← hσ, map_div, specialize_T_smul, hs,
    map_div, map_div, local_embed_smul]

end Local

/-- A single open normal subgroup works for every cocycle in the kernel. -/
theorem exists_trivial_action (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) :
    ∃ U : OpenNormalSubgroup Γ, ∀ σ ∈ (U : Subgroup Γ),
      ∀ p : LevelPoints ι i (AlgebraicClosure F), σ • p = p := by
  let O := ⋂ p : LevelPoints ι i (AlgebraicClosure F), {σ : Γ | σ • p = p}
  have hO : IsOpen O := by
    refine isOpen_iInter_of_finite fun p => ?_
    exact (isOpen_discrete ({p} : Set (LevelPoints ι i (AlgebraicClosure F)))).preimage
      (show Continuous (fun σ : Γ => σ • p) from continuous_id.smul continuous_const)
  have h1 : (1 : Γ) ∈ O := Set.mem_iInter.mpr fun p => one_smul Γ p
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  exact ⟨U, fun σ hσ p => Set.mem_iInter.mp (hU hσ) p⟩

/-- Chebotarev forces a locally principal cocycle to vanish on the subgroup
acting trivially. -/
theorem eq_one_on_subgroup (z : globalZ ι i) (hz : compare ι i z = 1)
    (U : OpenNormalSubgroup Γ) (hU : ∀ σ ∈ (U : Subgroup Γ),
      ∀ p : LevelPoints ι i (AlgebraicClosure F), σ • p = p)
    (u : Γ) (hu : u ∈ U) : z.val u = 1 := by
  let O := (U : Set Γ) ∩ z.val ⁻¹' {z.val u}
  have hO : IsOpen O := U.isOpen.inter ((isOpen_discrete _).preimage z.property.1)
  obtain ⟨v, d, t, ht, he⟩ := exists_conj_decomp_mem (ι := ι) hO ⟨u, hu, rfl⟩
  have hd : decomp ι (.inr v) d ∈ U := by
    have := U.isNormal'.conj_mem _ ht t⁻¹
    rwa [show t⁻¹ * (t * decomp ι (.inr v) d * t⁻¹) * t⁻¹⁻¹ = decomp ι (.inr v) d by group]
      at this
  obtain ⟨p, hp⟩ := locally_principal (.inr v) z hz
  have heq : z.val (t * decomp ι (.inr v) d * t⁻¹) = z.val u := he
  rw [← heq, cocycle_conj hU z.property.2 t hd, hp, hU _ hd p, div_self', smul_one]

/-- Finiteness already holds before dividing out the global coboundaries. -/
theorem finite_ker (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) :
    Finite (compare ι i).ker := by
  classical
  obtain ⟨U, hU⟩ := exists_trivial_action ι i
  let Q := Γ ⧸ (U : Subgroup Γ)
  let f := fun z : (compare ι i).ker => fun q : Q => z.val.val q.out
  have hf (z : (compare ι i).ker) (σ : Γ) : f z (QuotientGroup.mk σ) = z.val.val σ := by
    let τ := (QuotientGroup.mk σ : Q).out
    have hτ : σ⁻¹ * τ ∈ (U : Subgroup Γ) := QuotientGroup.eq.mp
      (QuotientGroup.out_eq' (QuotientGroup.mk σ : Q)).symm
    have h := z.val.property.2 σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, eq_one_on_subgroup z.val z.property U hU _ hτ,
      smul_one, mul_one] at h
    exact h
  refine Finite.of_injective f fun x y e => Subtype.ext (Subtype.ext (funext fun σ => ?_))
  rw [← hf x σ, ← hf y σ, e]

/-- Finiteness of the kernel of the principal map in the global cocycle model. -/
def FiniteKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F), Finite (compare ι i).ker

theorem finiteKernel : FiniteKernelStatement.{u} := fun _ _ _ => finite_ker

end Langlands.Endoscopy.Rigid.Global.LevelFirst
