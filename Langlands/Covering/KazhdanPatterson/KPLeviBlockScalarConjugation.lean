import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Geometric.IntersectionChamberCoordinates

/-! # Block scalar tests for Weyl conjugation of a covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation scalar)
open Geometric (blockIndex blockWeyl)
open CuspidalSupport (ConjugatesLevi blockMap)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationEquiv conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- A permutation lift normalizing the covered Levi acts by a Levi-conjugating
permutation in the base group. -/
theorem conjugatesLevi_of_coverNormalizer {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ) :
    ConjugatesLevi (F := F) B B w := by
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hx := (hg (⟨1, x⟩ : σ.Extension)).symm
  change projection σ (g⁻¹ * (⟨1, x⟩ : σ.Extension) * g) ∈ B.leviSubgroup F ↔
    x ∈ B.leviSubgroup F at hx
  have hx' : projection σ (⟨1, x⟩ : σ.Extension) = x := rfl
  simpa only [map_mul, map_inv, hw, hx'] using hx

set_option maxHeartbeats 600000 in
private theorem blockScalar_mulSingle (i : Fin B.length) (a : Fˣ) :
    B.leviEmbedding F (leviBlockInclusion B i (scalar a)) = B.blockScalar F (Pi.mulSingle i a) := by
  simp only [BlockShape.blockScalar, MonoidHom.comp_apply]
  apply congrArg (B.leviEmbedding F)
  funext j
  change (Pi.mulSingle i (scalar a) : B.Levi F) j =
    scalar ((Pi.mulSingle i a : Fin B.length → Fˣ) j)
  by_cases hj : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne hj, map_one]

/-- Linear conjugation by a Levi-normalizing permutation carries a scalar in a single
block to the scalar in its image block. -/
theorem permutation_conj_blockScalar {w : Equiv.Perm (Fin r)}
    (hw : ConjugatesLevi (F := F) B B w) (i : Fin B.length) (a : Fˣ) :
    permutation r F w * B.leviEmbedding F (leviBlockInclusion B i (scalar a)) *
        (permutation r F w)⁻¹ =
      B.leviEmbedding F (leviBlockInclusion B (blockMap B B w i) (scalar a)) := by
  rw [blockScalar_mulSingle, blockScalar_mulSingle]
  apply Units.ext
  ext x y
  obtain ⟨x, rfl⟩ := w.surjective x
  obtain ⟨y, rfl⟩ := w.surjective y
  change (permutation r F w * B.blockScalar F (Pi.mulSingle i a) *
    (permutation r F w)⁻¹) (w x) (w y) =
      B.blockScalar F (Pi.mulSingle (blockMap B B w i) a) (w x) (w y)
  rw [GeneralLinear.permutation_inv, GeneralLinear.mul_permutation_entry,
    GeneralLinear.permutation_mul_entry,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [Geometric.blockScalar_entry, w.injective.eq_iff,
    CuspidalSupport.TotalConjugatingCount.blockIndex_apply hw]
  by_cases hi : blockIndex B x = i
  · rw [hi, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hi,
      Pi.mulSingle_eq_of_ne (CuspidalSupport.TotalConjugatingCount.blockMap_injective hw |>.ne hi)]

section Action

variable [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))

/-- An irreducible covered Levi representation with distinct scalar values in its blocks can
be isomorphic to its Weyl conjugate only when the conjugating lift lies in the Levi. -/
theorem mem_leviPreimage_of_blockScalarPower_eigenvalues
    (e : ℕ) (hexp : ∀ a : A, a ^ e = 1) (a : Fˣ)
    (ρ : SmoothRep.{0, max uF uA, uV} ℂ (leviPreimage B σ)) (hρ : ρ.IsIrreducible)
    (z : Fin B.length → ℂ) (hz : Function.Injective z)
    (hzρ : ∀ i (v : ρ), ρ.representation (coveredLeviBlockScalarPower B σ κ H c m e i a) v =
      z i • v)
    (g : σ.Extension) {w : Equiv.Perm (Fin r)}
    (hw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ)
    (hiso : Nonempty (ρ ≅ (conjugationFunctor g hg).obj ρ)) :
    g ∈ leviPreimage B σ := by
  let t (i : Fin B.length) := coveredLeviBlockScalarPower B σ κ H c m e i a
  let p := blockMap B B w
  have hconj := conjugatesLevi_of_coverNormalizer B σ hw hg
  obtain ⟨iso⟩ := hiso
  let f := SmoothRep.equivOfIso iso
  let : ρ.representation.IsIrreducible := hρ
  let : Nontrivial ρ := CuspidalSupport.nontrivial_of_isIrreducible ρ.representation
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ)
  let y : ρ := f v
  have hy : y ≠ 0 := (map_ne_zero_iff f f.injective).mpr hv
  have hp (i : Fin B.length) : p i = i := by
    have ht : g * (t i).val * g⁻¹ = (t (p i)).val :=
      coveredLeviBlockScalarPower_conj B σ κ H c m e hexp g i (p i) a (by
        rw [hw]
        exact permutation_conj_blockScalar B hconj i a)
    have hback : conjugationEquiv g hg (t (p i)) = t i := by
      apply Subtype.ext
      change g⁻¹ * (t (p i)).val * g = (t i).val
      rw [← ht]
      simp [mul_assoc]
    have hf := Representation.IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap (t (p i)) v
    change f (ρ.representation (t (p i)) v) =
      ρ.representation (conjugationEquiv g hg (t (p i))) y at hf
    rw [hback, hzρ (p i), map_smul, hzρ i y] at hf
    exact hz (smul_left_injective ℂ hy hf)
  change projection σ g ∈ B.leviSubgroup F
  rw [hw, CuspidalSupport.permutation_mem_levi_iff]
  intro x
  exact (CuspidalSupport.TotalConjugatingCount.blockIndex_apply hconj x).trans (hp _)

end Action

end Langlands.KazhdanPatterson
