import Langlands.Covering.KazhdanPatterson.KPUniformPrincipalBound
import Langlands.Covering.KazhdanPatterson.KPWhittakerCharacterScaling

/-! # Principal fixed vectors of generic representations of the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open ValuativeRel Conductor Filter _root_.Topology PrincipalLayer
open GeneralLinear (upperUnipotent)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

namespace PrincipalLayer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

private theorem conductor (ψ : UnitaryAdditiveCharacter F) :
    ∃ (a : Fˣ) (Φ : AddChar F ℂˣ), (∀ x, (Φ x : ℂ) = (ψ.scale a).complex x) ∧
      (∀ d : 𝒪[F], Φ (d : F) = 1) ∧
      ∀ y : F, (∀ d : 𝒪[F], Φ (y * (d : F)) = 1) → ∃ d : 𝒪[F], (d : F) = y := by
  obtain ⟨a,h0,z,hz,hz'⟩ := exists_scale_conductor_zero ψ
  let Φ := Circle.toUnits.compAddChar (ψ.scale a).toAddChar
  refine ⟨a,Φ,fun _ => rfl,?_,?_⟩
  · intro d
    apply Units.ext
    apply h0
    rw [FML.mem_lattice]
    exact (FML.ord_nonneg_iff_mem_integer F _).mpr d.property
  · intro y h
    by_cases hy : y ∈ 𝒪[F]
    · exact ⟨⟨y,hy⟩,rfl⟩
    have hy0 : y ≠ 0 := fun e => hy (e ▸ zero_mem _)
    obtain ⟨m,hm⟩ := exists_ord_eq_of_ne_zero hy0
    have hl : m < 0 := by
      by_contra! h'
      apply hy
      rw [← FML.ord_nonneg_iff_mem_integer, hm]
      exact WithTop.coe_le_coe.mpr h'
    have hd : y⁻¹ * z ∈ 𝒪[F] := by
      rw [← FML.ord_nonneg_iff_mem_integer, FML.ord_mul, AddValuation.map_inv, hm]
      refine le_trans ?_ (add_le_add_right hz _)
      change ((0 : ℤ) : WithTop ℤ) ≤ ((-m + -1 : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
    have e : Φ (y * (y⁻¹ * z)) = 1 := h ⟨_,hd⟩
    rw [mul_inv_cancel_left₀ hy0] at e
    exact (hz' (congrArg Units.val e)).elim

private theorem near_one (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    ∀ᶠ g in 𝓝 (1 : σ.Extension), projection σ g ∈ upperUnipotent (r+1) F →
      g ∈ kpWhittakerSubgroup σ D hn := by
  let := D.topology
  obtain ⟨N,hN,h1,hinj⟩ := D.isLocalHomeomorph_projection.isLocallyInjective 1
  let l := kpWhittakerLift σ D hn
  have h : Continuous (fun x => (l x).val) :=
    continuous_subtype_val.comp (continuous_kpWhittakerLift σ D hn)
  have he : {x | (l x).val ∈ N} ∈ 𝓝 (1 : upperUnipotent (r+1) F) :=
    (hN.preimage h).mem_nhds (by simpa using h1)
  obtain ⟨A,hA,hsub⟩ := (mem_nhds_subtype _ _ _).mp he
  have hp : A ∈ 𝓝 (projection σ 1) := by rw [map_one]; exact hA
  filter_upwards [hN.mem_nhds h1, D.continuous_projection.continuousAt.preimage_mem_nhds hp]
    with g hg hg' hu
  let x : upperUnipotent (r+1) F := ⟨projection σ g,hu⟩
  have hx : (l x).val ∈ N := hsub (show x ∈ Subtype.val ⁻¹' A from hg')
  have e : (l x).val = g := hinj hx hg (congrArg Subtype.val (kpWhittakerProjection_lift σ D hn x))
  exact e ▸ (l x).property

end PrincipalLayer

/-- The uniform lower bound for any admissible representation with nontrivial
Whittaker space on the canonical upper unipotent subgroup. -/
def KPGenericPrincipalBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI := D.topology
    ∀ (S : OpenSubgroup σ.Extension), IsCompact (S : Set σ.Extension) →
      Set.InjOn (projection σ) (S : Set σ.Extension) → ∀ (j : ℕ), 0 < j →
      (principalLevelSubgroup F r j : Set _) ⊆ projection σ '' (S : Set σ.Extension) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V),
      IsAdmissible ρ → ∀ (ψ : UnitaryAdditiveCharacter F),
      Nontrivial (kpWhittakerFunctionals σ D hn ψ ρ) →
      ∀ᶠ m : ℕ in atTop, (Nat.card 𝓀[F]) ^ ((m-j)*((r+1)*r)) ≤
        Module.finrank ℂ (fixedVectors ρ (upstairs (projection σ) S (m * 2)))

set_option maxHeartbeats 800000 in
theorem kpGenericPrincipalBound : KPGenericPrincipalBoundStatement := by
  intro F _ _ _ _ r n σ D hn S hS hi j hj hj' V _ _ ρ hρ ψ hψ
  let := D.topology
  have := D.isTopologicalGroup
  obtain ⟨a,Φ,hΦ,h0,hc⟩ := PrincipalLayer.conductor ψ
  have hpos : 0 < Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ ρ) := Module.rank_pos_of_free
  rw [rank_kpWhittakerFunctionals_scale D hn ψ a] at hpos
  have := Module.rank_pos_iff_of_free.mp hpos
  obtain ⟨ℓ,hℓ⟩ := exists_ne (0 : kpWhittakerFunctionals σ D hn (ψ.scale a) ρ)
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let t : Fin (r+1) → Fˣ := fun i => Units.mk0 (u : F) (by exact_mod_cast hu.ne_zero) ^ i.val
  let b := sectionMap σ (diagonalUnits t)
  refine kpUniformPrincipalBound F σ.Extension r (projection σ) D.continuous_projection
    D.isOpenMap_projection S hS hi j hj hj' u hu b ?_ Φ h0 hc (kpWhittakerSubgroup σ D hn)
    ?_ (PrincipalLayer.near_one σ D hn) V ρ hρ ℓ.val (fun e => hℓ (Subtype.ext e)) ?_
  · simp only [b, NormalizedTwoCocycle.Extension.projection_sectionMap,
      GeneralLinear.Iwasawa.diagonalUnits_val, t, Units.val_pow_eq_pow_val, Units.val_mk0]
  · intro x hx
    exact conj_mem_kpWhittakerSubgroup hn (torusSection σ t).property hx
  · intro x hx w
    rw [hΦ]
    exact ℓ.property ⟨x,hx⟩ w

end Langlands.KazhdanPatterson
