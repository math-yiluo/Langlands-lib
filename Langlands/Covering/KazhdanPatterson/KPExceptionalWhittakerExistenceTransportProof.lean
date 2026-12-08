import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceTransportStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalRingEquiv
import Langlands.Covering.KazhdanPatterson.RingEquivSteinberg
import Langlands.KTheory.HilbertNormResidueRingEquiv
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # Corollary II.2.6 of Kazhdan–Patterson along isomorphisms of local fields

This module proves `KPExceptionalWhittakerExistenceTransportStatement`: the conclusion of
Kazhdan–Patterson, Corollary II.2.6, passes from `F` to `F'` along a ring isomorphism
`e : F ≃+* F'` that is a homeomorphism. The data at `F'` are pulled back to `F`, the covers at
`F` and `F'` are identified by `steinbergKPCocycleRingEquiv`, and
`kpExceptionalWhittakerExistenceAtCover_ringEquiv` transports the conclusion at the cover.
-/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

universe u v

/-- Kazhdan–Patterson, Corollary II.2.6, is invariant under homeomorphic ring isomorphisms of
nonarchimedean local fields. -/
theorem kpExceptionalWhittakerExistenceTransport :
    KPExceptionalWhittakerExistenceTransportStatement.{u, v} := by
  intro F _ _ _ _ F' _ _ _ _ e he he' r n _ hF hζ' hn' H' hH' c hc' ψ' hψ' hA' σ' hσ'
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let μ : rootsOfUnity n F ≃* rootsOfUnity n F' := e.toMulEquiv.restrictRootsOfUnity n
  have hζ : (primitiveRoots n F).Nonempty := by
    obtain ⟨ζ', hζ'⟩ := hζ'
    exact ⟨e.symm ζ', (mem_primitiveRoots hn0).mpr
      (((mem_primitiveRoots hn0).mp hζ').map_of_injective e.symm.injective)⟩
  have hn : (n : F) ≠ 0 := fun h => hn' (by rw [← map_natCast e n, h, map_zero])
  -- The symbol at `F`.
  obtain ⟨H, hHdef, hH⟩ : ∃ H : Fˣ →* Fˣ →* rootsOfUnity n F,
      (H = KTheory.hilbertNormResiduePairing hζ ∨
        H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) ∧
      ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y) := by
    rcases hH' with h | h
    · refine ⟨KTheory.hilbertNormResiduePairing hζ, Or.inl rfl, fun x y => ?_⟩
      rw [h]
      exact KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζ' x y
    · refine ⟨(KTheory.hilbertNormResiduePairing hζ)⁻¹, Or.inr rfl, fun x y => ?_⟩
      rw [h, MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
        MonoidHom.inv_apply, map_inv,
        KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζ' x y]
  have hskew : ∀ x y, H x y * H y x = 1 := by
    intro x y
    rcases hHdef with rfl | rfl
    · exact KTheory.hilbertNormResidue_mul_swap hζ x y
    · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
        ← mul_inv, KTheory.hilbertNormResiduePairing_apply,
        KTheory.hilbertNormResiduePairing_apply, KTheory.hilbertNormResidue_mul_swap hζ x y,
        inv_one]
  -- The Steinberg data at `F`.
  have hc := typeASteinberg_ker_le_center_of_ringEquiv e hc'
  let ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F :=
    μ.symm.toMonoidHom.comp (ψ'.comp (typeASteinbergKernelMap e.toRingHom))
  have hρ : ∀ k, ψ' (typeASteinbergKernelMap e.toRingHom k) = μ (ψ k) :=
    fun k => (μ.apply_symm_apply _).symm
  have hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y := by
    intro α x y
    have h2 : typeASteinbergKernelMap e.toRingHom (typeASteinbergDefect α x y) =
        typeASteinbergDefect α (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) :=
      typeASteinbergKernelMap_defect e.toRingHom α x y
    change μ.symm (ψ' (typeASteinbergKernelMap e.toRingHom (typeASteinbergDefect α x y))) = _
    rw [h2, hψ', MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
      MonoidHom.inv_apply, hH, ← map_inv μ, μ.symm_apply_apply]
  let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
  have hσ : ∀ t u : Fin (r + 1) → Fˣ,
      steinbergKPCocycle hc ψ n hn hA H c (diagonalUnits t, diagonalUnits u) =
        torusPairing H c t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun i x y => hψ _ x y)
      (fun x y => by
        rw [MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
          ← mul_inv, hskew, inv_one])
  -- The isomorphism of covers.
  let Φ := steinbergKPCocycleRingEquiv e μ hc hc' ψ ψ' hρ H H' c n hn hn' hA hA' hH
  exact kpExceptionalWhittakerExistenceAtCover_ringEquiv e he he' Φ
    (fun x => steinbergKPCocycleRingEquiv_right e μ hc hc' ψ ψ' hρ H H' c n hn hn' hA hA' hH x)
    μ (fun a => steinbergKPCocycleRingEquiv_inl e μ hc hc' ψ ψ' hρ H H' c n hn hn' hA hA' hH a)
    hH (hF hζ hn H hHdef c hc ψ hψ hσ)

end Langlands.KazhdanPatterson
