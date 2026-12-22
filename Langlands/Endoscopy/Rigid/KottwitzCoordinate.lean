import Langlands.Endoscopy.Rigid.DExtensionCoordinate
import Langlands.GaloisCohomology.Field.RelativeInflation
import Langlands.GaloisCohomology.Local.FiniteInvariantProof
import Langlands.GaloisCohomology.Local.TateClassProof
import Langlands.Cohomology.Profinite.Cyclic.Profinite

/-! # Realizing a finite fundamental cocycle on the distinguished extension -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology GaloisCohomology.Local ClassFieldTheory.Local
open groupCohomology

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] (E : DExtension F K)
    (N : OpenNormalSubgroup Gal(K/F)) (L : Type u) [Field L] [Algebra F L]
    [Algebra L K] [IsScalarTower F L K] [FiniteDimensional F L] [IsGalois F L]
    [Fintype Gal(L/F)]

/-- A finite fundamental cocycle and a coordinate on the extension with this factor set. -/
structure FundamentalCoordinate where
  a : cocycles₂ (unitsRepresentation F L)
  normalized : a (1,1) = 0
  tate : Tate.IsTateClass (unitsRepresentation F L) (H2π _ a)
  t : E.carrier → Kˣ
  lc : IsLocallyConstant t
  incl : ∀ x : DPoints F K, t (E.incl x) = x.val N
  mul : ∀ v w, t (v * w) = t v * Units.map (E.proj v).toMonoidHom (t w) *
    (unitInclusion L K (a ((E.proj v).restrictNormal L, (E.proj w).restrictNormal L))).toMul

namespace FundamentalCoordinate

private theorem normalized_rep {G : Type u} [Group G] (A : Rep.{u} Tate.IntegralScalar.{u} G)
    (α : H2 A) : ∃ a : cocycles₂ A, H2π A a = α ∧ a (1,1) = 0 := by
  induction α using H2_induction_on with
  | h a =>
    let b : G → A := fun _ => a (1,1)
    let c : cocycles₂ A := ⟨d₁₂ A b, d₁₂_apply_mem_cocycles₂ b⟩
    refine ⟨a - c, ?_, ?_⟩
    · have hc : H2π A c = 0 := (H2π_eq_zero_iff c).mpr ⟨b,rfl⟩
      rw [map_sub, hc, sub_zero]
    · change a (1,1) - (A.ρ 1 (a (1,1)) - a (1,1) + a (1,1)) = 0
      simp

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]

omit [Fintype Gal(L/F)] in
private theorem correction (hd : (N : Subgroup Gal(K/F)).index = Module.finrank F L)
    (ξ : Gal(K/F) → Gal(K/F) → Kˣ)
    (hξ : HasInvariant (invariant F K) ξ (rationalClass (1 / ((N : Subgroup Gal(K/F)).index : ℚ))))
    (a : cocycles₂ (unitsRepresentation F L))
    (ha : IsFiniteFundamentalClass F L K (H2π _ a)) :
    ∃ d : Gal(K/F) → Kˣ, IsLocallyConstant d ∧ ∀ g h,
      ξ g h * d (g * h) = d g * Units.map g.toMonoidHom (d h) *
        (unitInclusion L K (a (g.restrictNormal L, h.restrictNormal L))).toMul := by
  obtain ⟨z,hz,hval⟩ := hξ
  obtain ⟨w,hw,hrep⟩ := exists_cocycle_relativeToContinuous_H2π F L K a
  have he : cohomologyπ (unitsModule F K) 2 z = cohomologyπ (unitsModule F K) 2 w := by
    apply (invariant F K).injective
    rw [hw, hval, hd]
    exact ha.symm
  rw [← sub_eq_zero, ← map_sub, cohomologyπ_two_eq_zero_iff] at he
  obtain ⟨d,hlc,hd⟩ := he
  refine ⟨fun g => (d g).toMul, hlc.comp Additive.toMul, fun g h => ?_⟩
  have H := hd g h
  rw [map_sub] at H
  change cocycleFunction (unitsModule F K) z ![g,h] -
    cochainOf (unitsModule F K) (cocycleι (unitsModule F K) 2 w) ![g,h] = _ at H
  rw [hz, hrep] at H
  let d' : Gal(K/F) → Additive Kˣ := fun σ => d σ
  change Additive.ofMul (ξ g h) -
    unitInclusion L K (a (g.restrictNormal L, h.restrictNormal L)) =
    (Units.map g.toMonoidHom).toAdditive (d' h) - d' (g * h) + d' g at H
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_toMul]
  change Additive.ofMul (ξ g h) + d' (g * h) = d' g + (Units.map g.toMonoidHom).toAdditive (d' h) +
    unitInclusion L K (a (g.restrictNormal L, h.restrictNormal L))
  rw [sub_eq_iff_eq_add.mp H]
  abel

/-- At every level a distinguished extension has coordinates with a normalized
    fundamental cocycle as factor set. -/
theorem exists_of_distinguished (he : Topology.IsEmbedding E.incl)
    (hE : E.IsDistinguished (invariant F K))
    (hd : (N : Subgroup Gal(K/F)).index = Module.finrank F L) :
    Nonempty (FundamentalCoordinate E N L) := by
  obtain ⟨s,ξ,hs,hp,hξ,hi⟩ := hE
  obtain ⟨r,_,hr,hl⟩ := E.exists_coordinate he s hs hp
  obtain ⟨α,hα,_⟩ := (finiteInvariantStatement F L K).2.2.1
  obtain ⟨a,rfl,ha⟩ := normalized_rep (unitsRepresentation F L) α
  obtain ⟨d,hlc,hδ⟩ := correction N L hd _ (hi N) a hα
  let t (w : E.carrier) := (r w).val N * d (E.proj w)
  have hm (v w : E.carrier) : r (v * w) = r v * dAction (E.proj v) (r w) * ξ (E.proj v) (E.proj w) := by
    apply E.injective_incl
    rw [map_mul, map_mul, ← hp (E.proj v), ← E.conj_incl, hp, hξ, hr, hr, hr, map_mul]
    group
  have htm (v w : E.carrier) : t (v * w) = t v * Units.map (E.proj v).toMonoidHom (t w) *
      (unitInclusion L K (a ((E.proj v).restrictNormal L, (E.proj w).restrictNormal L))).toMul := by
    unfold t
    rw [hm, map_mul, map_mul]
    change ((r v).val N * Units.map (E.proj v).toMonoidHom ((r w).val N) *
      (ξ (E.proj v) (E.proj w)).val N) * _ = _
    rw [mul_assoc _ ((ξ _ _).val N), hδ]
    ac_rfl
  have ht1 : t 1 = 1 := by
    have h := htm 1 1
    have hu : ∀ x : Kˣ, Units.map (1 : Gal(K/F)).toMonoidHom x = x := fun _ => rfl
    rw [one_mul, map_one, hu, show (1 : Gal(K/F)).restrictNormal L = 1 from
      map_one (AlgEquiv.restrictNormalHom L), ha, map_zero, toMul_zero, mul_one] at h
    exact (mul_left_cancel ((mul_one _).trans h)).symm
  refine ⟨⟨a, ha, localTateClass finiteInvariantStatement F L K _ hα, t,
    (hl N).mul (hlc.comp_continuous E.continuous_proj), fun x => ?_, htm⟩⟩
  have hri : r (E.incl x) = x * r 1 := by
    apply E.injective_incl
    rw [map_mul, hr, hr, E.proj_incl, map_one, one_mul]
  unfold t at ht1 ⊢
  rw [map_one] at ht1
  rw [hri, E.proj_incl]
  change x.val N * (r 1).val N * d 1 = x.val N
  rw [mul_assoc, ht1, mul_one]

end FundamentalCoordinate
end Langlands.Endoscopy.Rigid
