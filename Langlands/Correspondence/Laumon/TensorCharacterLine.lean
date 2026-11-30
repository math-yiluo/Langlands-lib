import Langlands.Correspondence.Laumon.SlopeCalculus
import Langlands.Correspondence.Laumon.SlopesProof

/-!
# Tensoring with a character line, and transport of slope summands

For a representation `A` and a representation `L` isomorphic to the character line
`ladicCharacterLine χ`, the tensor product `A ⊗ L` is isomorphic to the twist
`FiniteRepresentation.twist χ A` by `v ⊗ l ↦ e(l) v`, where `e : L ≃ E` is the given
isomorphism. Equivalences of representations carry slope summands onto slope summands and fixed
vectors onto fixed vectors.
-/

noncomputable section

universe uK uΩ uH uV uW uL

open TensorProduct
open Langlands.FiniteImageSplitting (map_fixedVectors_le map_coinvariantsKer_le)

namespace Langlands.Henniart.Laumon

section Transport

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivalence of representations carries the fixed vectors of a subgroup onto the fixed
vectors of that subgroup. -/
theorem fixedVectors_map_equiv (e : ρ.Equiv σ) (S : Subgroup G) :
    (fixedVectors ρ S).map (e.toLinearEquiv : V →ₗ[k] W) = fixedVectors σ S := by
  refine le_antisymm (map_fixedVectors_le e.toIntertwiningMap S) ?_
  intro w hw
  refine ⟨e.symm w, map_fixedVectors_le e.symm.toIntertwiningMap S ⟨w, hw, rfl⟩, ?_⟩
  exact e.toLinearEquiv.apply_symm_apply w

end Transport

section Slopes

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- Intertwiners carry slope summands into slope summands, for carriers in arbitrary
universes. -/
theorem slopeSummand_map_intertwining_le {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    {B : FiniteRepresentation.{0, uH, uW} (PadicAlgCl ℓ) H}
    (φ : A.representation.IntertwiningMap B.representation) (μ : ℝ) :
    (slopeSummand f A μ).map φ.toLinearMap ≤ slopeSummand f B μ := by
  unfold slopeSummand
  split_ifs with h0 hpos
  · exact map_fixedVectors_le φ _
  · exact (Submodule.map_inf_le _).trans
      (inf_le_inf (map_fixedVectors_le φ _) (map_coinvariantsKer_le φ _))
  · rw [Submodule.map_bot]

/-- An equivalence of representations carries each slope summand onto the slope summand of the
same slope. -/
theorem slopeSummand_map_of_equiv {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    {B : FiniteRepresentation.{0, uH, uW} (PadicAlgCl ℓ) H}
    (e : A.representation.Equiv B.representation) (μ : ℝ) :
    (slopeSummand f A μ).map (e.toLinearEquiv : A →ₗ[PadicAlgCl ℓ] B) = slopeSummand f B μ := by
  refine le_antisymm (slopeSummand_map_intertwining_le f e.toIntertwiningMap μ) ?_
  intro w hw
  refine ⟨e.symm w, slopeSummand_map_intertwining_le f e.symm.toIntertwiningMap μ ⟨w, hw, rfl⟩, ?_⟩
  exact e.toLinearEquiv.apply_symm_apply w

end Slopes

section CharacterLine

variable {H : Type uH} [Group H] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The carrier of the character line `ladicCharacterLine χ` is `E = PadicAlgCl ℓ`: the identity
of `E` as a linear equivalence. -/
def characterLineValue (χ : H →* (PadicAlgCl ℓ)ˣ) :
    ladicCharacterLine χ ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ :=
  LinearEquiv.refl _ _

/-- The twist `FiniteRepresentation.twist χ A` keeps the carrier of `A`: the identity of that
carrier as a linear equivalence. -/
def twistCarrierEquiv (χ : H →* (PadicAlgCl ℓ)ˣ)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) :
    A ≃ₗ[PadicAlgCl ℓ] FiniteRepresentation.twist χ A :=
  LinearEquiv.refl _ _

variable (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
  (L : FiniteRepresentation.{0, uH, uL} (PadicAlgCl ℓ) H) (χ : H →* (PadicAlgCl ℓ)ˣ)
  (e : FiniteRepresentation.Equiv L (ladicCharacterLine χ))

/-- The isomorphism `A ⊗ L ≅ A ⊗ χ`, `v ⊗ l ↦ e(l) v`, from an isomorphism `e` of `L` with the
character line of `χ`. -/
def tprodCharacterLineEquiv :
    (A.representation.tprod L.representation).Equiv
      (FiniteRepresentation.twist χ A).representation :=
  .mk (((TensorProduct.congr (LinearEquiv.refl _ _)
      (e.toLinearEquiv.trans (characterLineValue χ))).trans (TensorProduct.rid _ _)).trans
      (twistCarrierEquiv χ A)) fun g => by
    apply TensorProduct.ext'
    intro v l
    have he : e (L.representation g l) = (ladicCharacterLine χ).representation g (e l) := by
      rw [← Representation.Equiv.coe_toIntertwiningMap,
        Representation.IntertwiningMap.isIntertwining]
    change characterLineValue χ (e (L.representation g l)) • A.representation g v =
      (χ g : PadicAlgCl ℓ) • A.representation g (characterLineValue χ (e l) • v)
    rw [he, ladicCharacterLine_representation_apply, LinearEquiv.map_smul, map_smul, smul_smul,
      smul_eq_mul]

/-- `tprodCharacterLineEquiv` sends `v ⊗ l` to `e(l) v`. -/
theorem tprodCharacterLineEquiv_tmul (v : A) (l : L) :
    tprodCharacterLineEquiv A L χ e (v ⊗ₜ l) =
      twistCarrierEquiv χ A (characterLineValue χ (e l) • v) :=
  rfl

/-- `tprodCharacterLineEquiv` carries the image `W ⊗ L` of a subspace `W ⊗ L → A ⊗ L` onto `W`. -/
theorem map_range_tprodCharacterLineEquiv (W : Submodule (PadicAlgCl ℓ) A) :
    (LinearMap.range (TensorProduct.map W.subtype (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L))).map
      ((tprodCharacterLineEquiv A L χ e).toLinearEquiv :
        A ⊗[PadicAlgCl ℓ] L →ₗ[PadicAlgCl ℓ] FiniteRepresentation.twist χ A) =
      W.map (twistCarrierEquiv χ A : A →ₗ[PadicAlgCl ℓ] FiniteRepresentation.twist χ A) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap, Submodule.eq_top_iff']
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul w l =>
      show tprodCharacterLineEquiv A L χ e (W.subtype w ⊗ₜ l) ∈
        W.map (twistCarrierEquiv χ A : A →ₗ[PadicAlgCl ℓ] FiniteRepresentation.twist χ A)
      rw [tprodCharacterLineEquiv_tmul]
      exact Submodule.mem_map_of_mem (W.smul_mem _ w.2)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨(⟨w, hw⟩ : W) ⊗ₜ e.symm ((characterLineValue χ).symm 1),
      ⟨(⟨w, hw⟩ : W) ⊗ₜ e.symm ((characterLineValue χ).symm 1), rfl⟩, ?_⟩
    change tprodCharacterLineEquiv A L χ e (w ⊗ₜ e.symm ((characterLineValue χ).symm 1)) = _
    rw [tprodCharacterLineEquiv_tmul, Representation.Equiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, one_smul]
    rfl

end CharacterLine

section SlopeTransport

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]
  (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
  (L : FiniteRepresentation.{0, uH, uL} (PadicAlgCl ℓ) H) (χ : H →* (PadicAlgCl ℓ)ˣ)
  (e : FiniteRepresentation.Equiv L (ladicCharacterLine χ))

/-- A subspace of `A`, viewed in the twist of `A` (which has the same carrier). -/
theorem map_twistCarrierEquiv (W : Submodule (PadicAlgCl ℓ) A) :
    W.map (twistCarrierEquiv χ A : A →ₗ[PadicAlgCl ℓ] FiniteRepresentation.twist χ A) = W :=
  Submodule.map_id W

include e in
/-- The slope-`μ` part of the image `W ⊗ L` of `W ⊗ L → A ⊗ L` has the dimension of the
slope-`μ` part of `W` in the twist of `A` by `χ`. -/
theorem finrank_slopeSummand_inf_range_tprod (W : Submodule (PadicAlgCl ℓ) A) (μ : ℝ) :
    Module.finrank (PadicAlgCl ℓ) ↥(slopeSummand f
        (FiniteRepresentation.of (A.representation.tprod L.representation)) μ ⊓
        LinearMap.range (TensorProduct.map W.subtype
          (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L))) =
      Module.finrank (PadicAlgCl ℓ) ↥(slopeSummand f (FiniteRepresentation.twist χ A) μ ⊓ W) := by
  let t := tprodCharacterLineEquiv A L χ e
  rw [← LinearEquiv.finrank_map_eq t.toLinearEquiv,
    Submodule.map_inf _ t.toLinearEquiv.injective,
    slopeSummand_map_of_equiv f
      (A := FiniteRepresentation.of (A.representation.tprod L.representation))
      (B := FiniteRepresentation.twist χ A) t μ,
    map_range_tprodCharacterLineEquiv, map_twistCarrierEquiv]

include e in
/-- The image `W ⊗ L` meets the vectors fixed by a subgroup `S` of `A ⊗ L` trivially if and only if
`W` meets the vectors fixed by `S` in the twist of `A` by `χ` trivially. -/
theorem range_tprod_inf_fixedVectors_eq_bot_iff (W : Submodule (PadicAlgCl ℓ) A)
    (S : Subgroup H) :
    LinearMap.range (TensorProduct.map W.subtype (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L)) ⊓
        fixedVectors (FiniteRepresentation.of
          (A.representation.tprod L.representation)).representation S = ⊥ ↔
      W ⊓ fixedVectors (FiniteRepresentation.twist χ A).representation S = ⊥ := by
  let t := tprodCharacterLineEquiv A L χ e
  have h : (LinearMap.range (TensorProduct.map W.subtype (LinearMap.id : L →ₗ[PadicAlgCl ℓ] L)) ⊓
        fixedVectors (FiniteRepresentation.of
          (A.representation.tprod L.representation)).representation S).map
        (t.toLinearEquiv : A ⊗[PadicAlgCl ℓ] L →ₗ[PadicAlgCl ℓ] FiniteRepresentation.twist χ A) =
      W ⊓ fixedVectors (FiniteRepresentation.twist χ A).representation S := by
    rw [Submodule.map_inf _ t.toLinearEquiv.injective, map_range_tprodCharacterLineEquiv,
      map_twistCarrierEquiv, fixedVectors_map_equiv t S]
    rfl
  exact Submodule.map_eq_bot_iff.symm.trans (congrArg (· = ⊥) h).to_iff

end SlopeTransport

end Langlands.Henniart.Laumon
