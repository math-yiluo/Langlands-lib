import Langlands.Endoscopy.LocalDuality.QuadraticPairing
import Langlands.Endoscopy.LocalDuality.NormBoundaryProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof

/-! # The local character of a quadratic norm-one torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalClassField
open GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The norm character is the quadratic character of the norm quotient transported by
the norm boundary, and it is the duality character of the fixed dual point `−1`. -/
theorem quadraticPairing : QuadraticPairingStatement := by
  intro F E K _ _ _ _ _ _ _ _ _ _ _ h₂ T
  let := T.comm
  have : Algebra.IsQuadraticExtension F E := ⟨h₂⟩
  have : IsGalois F E := inferInstance
  let N := (Units.map (Algebra.norm F : E →* F)).range
  -- The norm boundary identifies the norm quotient with first cohomology.
  obtain ⟨e, he, -⟩ := normBoundary F E K
  -- The quadratic character of the norm quotient, with complex values.
  let sgn : Fˣ →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (normResidueSign F E)
  have hsgn (t : Fˣ) : ((sgn t : ℂˣ) : ℂ) = normSign E t := by
    rw [normSign_eq_normResidueSign]
    rfl
  have hN : N ≤ sgn.ker := by
    rintro _ ⟨z, rfl⟩
    rw [MonoidHom.mem_ker]
    change Units.map _ (normResidueSign F E (Units.map (Algebra.norm F : E →* F) z)) = 1
    rw [normResidueSign_norm, map_one]
  let χ₀ : NormOneH1 F E K →* ℂˣ := (QuotientGroup.lift N sgn hN).comp e.symm.toMonoidHom
  -- Every class is the boundary of a scalar.
  have hsurj (c : NormOneH1 F E K) : ∃ t : Fˣ, IsNormBoundary F E K t c := by
    obtain ⟨q, rfl⟩ := e.surjective c
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨t, (he t _).mp rfl⟩
  have hχ₀ (t : Fˣ) (c : NormOneH1 F E K) (h : IsNormBoundary F E K t c) :
      ((χ₀ c : ℂˣ) : ℂ) = normSign E t := by
    rw [← (he t c).mpr h, ← hsgn]
    change ((QuotientGroup.lift N sgn hN (e.symm (e (QuotientGroup.mk t))) : ℂˣ) : ℂ) = _
    rw [MulEquiv.symm_apply_apply, QuotientGroup.lift_mk]
  -- The norm character is precisely `χ₀`.
  have key (χ : NormOneH1 F E K →* ℂˣ) : IsNormCharacter F E K χ ↔ χ = χ₀ := by
    constructor
    · intro h
      ext c
      obtain ⟨t, ht⟩ := hsurj c
      rw [h t c ht, hχ₀ t c ht]
    · rintro rfl t c ht
      exact hχ₀ t c ht
  -- `χ₀` is nontrivial since some scalar is not a norm.
  have hne : χ₀ ≠ 1 := by
    intro h1
    have hNtop : N ≠ ⊤ := by
      intro htop
      have hidx := index_range_norm_eq_two (F := F) (E := E) h₂
      change N.index = 2 at hidx
      rw [htop, Subgroup.index_top] at hidx
      exact absurd hidx (by decide)
    obtain ⟨t, ht⟩ : ∃ t : Fˣ, t ∉ N := by
      by_contra hall
      push Not at hall
      exact hNtop (eq_top_iff.mpr fun t _ => hall t)
    obtain ⟨c, hc⟩ : ∃ c, IsNormBoundary F E K t c := ⟨e (QuotientGroup.mk t), (he t _).mp rfl⟩
    have hv := hχ₀ t c hc
    rw [h1, MonoidHom.one_apply, Units.val_one] at hv
    have hs : normSign E t = -1 := by
      unfold normSign
      split_ifs with hm
      · exact absurd hm ht
      · rfl
    rw [hs] at hv
    norm_num at hv
  -- Local duality for the norm-one torus.
  have hT : IsTorus T.toGrp := WeilGm.normOne_isTorus_of_finite_separable F E
  obtain ⟨-, -, -, d, hd, -⟩ := (torusDuality F K T hT).1
  -- Characters given by the graph of the evaluation cup at a fixed point.
  have graph (ξ : fixedDual (torusAction F K T)) (χ : NormOneH1 F E K →* ℂˣ) :
      (∀ c v, χ c = v ↔ HasTorusValue F K T ξ c v) ↔ χ = d (component _ ξ) := by
    constructor
    · intro h
      ext c
      rw [(h c _).mpr ((hd ξ c _).mp rfl)]
    · rintro rfl c v
      exact hd ξ c v
  refine ⟨⟨χ₀, (key χ₀).mpr rfl, fun χ hχ => (key χ).mp hχ⟩, fun τ χ => ?_⟩
  intro L s
  -- The fixed point `−1` corresponds to `χ₀`.
  have hs : χ₀ = d (component _ (quadraticKappa F E K h₂ τ)) := by
    obtain ⟨q, hq⟩ := d.surjective χ₀
    obtain ⟨ξ, rfl⟩ := QuotientGroup.mk_surjective q
    rcases quadraticKappa_cases F E K h₂ τ ξ with rfl | rfl
    · exact absurd (hq.symm.trans (by rw [QuotientGroup.mk_one, map_one])) hne
    · exact hq.symm
  have hgraph : IsNormCharacter F E K χ ↔
      ∀ c v, χ c = v ↔ HasTorusValue F K T (quadraticKappa F E K h₂ τ) c v := by
    rw [key, graph, hs]
  refine ⟨?_, hgraph⟩
  rw [hgraph]
  -- In the chart inverse to the embedding coordinate, the witness is forced to be `−1`.
  have hcoord (ξ : fixedDual (torusAction F K T)) :
      (∀ ν : ℤ, ξ.val (ofAdd (L ν)) = zpowersHom ℂˣ (-1) (ofAdd ν)) ↔
        ξ = quadraticKappa F E K h₂ τ := by
    constructor
    · intro h
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      obtain ⟨ν, hν⟩ := L.surjective x.toAdd
      change ξ.val (ofAdd x.toAdd) = (quadraticKappa F E K h₂ τ).val (ofAdd x.toAdd)
      rw [← hν, h ν, quadraticKappa_apply]
      change (-1 : ℂˣ) ^ ν = (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ τ
        ((quadraticCoordinate F E K h₂ τ).symm ν)
      rw [AddEquiv.apply_symm_apply]
    · rintro rfl ν
      rw [quadraticKappa_apply]
      change (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ τ
        ((quadraticCoordinate F E K h₂ τ).symm ν) = (-1 : ℂˣ) ^ ν
      rw [AddEquiv.apply_symm_apply]
  constructor
  · intro h
    exact ⟨quadraticKappa F E K h₂ τ, (hcoord _).mpr rfl, h⟩
  · rintro ⟨ξ, hξ, h⟩
    rw [(hcoord ξ).mp hξ] at h
    exact h

end Langlands.Endoscopy.LocalDuality
