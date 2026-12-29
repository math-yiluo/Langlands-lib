import Langlands.Endoscopy.Weighted.ReferenceResidueCycle
import Langlands.Endoscopy.Weighted.WeylContinuousDescent
import Langlands.ClassFieldTheory.Local.LocalUnramifiedNorm

/-! # Continuous splitting of an integral unramified factor set -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.IsWeilProjection
open groupCohomology LocalGalois.Separable PrimeDescent ClassFieldTheory.Local LocalClassField
open BrauerComparison

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {W : Type} [Group W]
local notation "Ω" => SeparableClosure F
variable {p : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection p)
  [MulDistribMulAction W (SeparableClosure F)ˣ]
variable (ha : ∀ (w : W) (a : (SeparableClosure F)ˣ), Units.map (p w).toMonoidHom a = w • a)

/-- The subgroup of valuation-one coefficients for the reference calculation. -/
def integralUnits (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Subgroup (SeparableClosure F)ˣ where
  carrier := {x | sepClosureValuation F x.val = 1}
  one_mem' := map_one _
  mul_mem' {x y} hx hy := by
    change sepClosureValuation F _ = 1 at hx hy ⊢
    rw [Units.val_mul, map_mul, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change sepClosureValuation F _ = 1 at hx ⊢
    rw [Units.val_inv_eq_inv_val,map_inv₀,hx,inv_one]

include d ha in
theorem descend_unit (a : Ωˣ) (hu : a ∈ integralUnits F) (hf : ∀ w : W, w • a = a) :
    ∃ x : Fˣ, normalizedUnitOrder F (.ofMul x) = 0 ∧ algebraMap F Ω x.val = a.val := by
  have hi : (fun σ : Gal(Ω/F) => Units.map σ.toMonoidHom a) = fun _ => a := by
    let : TopologicalSpace Ωˣ := ⊥
    let : DiscreteTopology Ωˣ := ⟨rfl⟩
    apply d.dense.equalizer (lc_unit_action F a).continuous continuous_const
    exact funext fun w => (ha w a).trans (hf w)
  have he (σ : Gal(Ω/F)) : σ a.val = a.val := congrArg Units.val (congrFun hi σ)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a.val).mpr he
  have hx₀ : x ≠ 0 := fun h => a.ne_zero (by rw [← hx,h,map_zero])
  refine ⟨Units.mk0 x hx₀, (normalizedUnitOrder_eq_zero_iff F _).mpr ?_,hx⟩
  apply (Valuation.HasExtension.val_map_eq_one_iff (ValuativeRel.valuation F)
    (sepClosureValuation F) x).mp
  rw [hx]
  exact hu

include ha in
theorem cyclic_norm (P : UnramifiedStage F) {n : ℕ} [NeZero n] (h : Module.finrank F P.K = n)
    (y : P.Kˣ) :
    (∏ i ∈ Finset.range n, d.φ ^ i • Units.map (algebraMap P.K Ω).toMonoidHom y) =
      Units.map (algebraMap F Ω).toMonoidHom (normUnits F P.K y) := by
  apply Units.ext
  change (Units.coeHom Ω) _ = algebraMap F Ω (Algebra.norm F y.val)
  rw [map_prod, IsScalarTower.algebraMap_apply F P.K Ω,Algebra.norm_eq_prod_automorphisms,map_prod]
  have he := d.prod_cycle P h (fun σ => algebraMap P.K Ω (σ y.val))
  refine Eq.trans ?_ he
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ha, AlgEquiv.restrictNormal_commutes]
  rfl

include ha in
/-- The cyclic norm equation has a solution fixed by inertia whenever the
right hand side is invariant and has valuation one. -/
theorem solve_norm {n : ℕ} [NeZero n] (a : Ωˣ) (hu : a ∈ integralUnits F)
    (hf : ∀ w : W, w • a = a) :
    ∃ b : Ωˣ, (∀ i, d.degree i = 1 → i • b = b) ∧ (∏ j ∈ Finset.range n, d.φ ^ j • b) = a := by
  obtain ⟨x,hx,he⟩ := d.descend_unit ha a hu hf
  let P := UnramifiedStage.ofDegree F n (NeZero.pos n)
  have hc : Continuous (algebraMap F P.K) := spectralFiniteExtension_algebraMap_continuous F P.K
  have hr : localRamificationFactor F P.K = 1 :=
    localRamificationFactor_eq_one_of_arithmeticUnramified F P.K P.unramified
  obtain ⟨y,hy⟩ := (mem_normSubgroup_iff_of_localUnramified F P.K hc hr x).mpr
    (by rw [hx]; exact dvd_zero _)
  refine ⟨Units.map (algebraMap P.K Ω).toMonoidHom y, fun i hi => ?_, ?_⟩
  · rw [← ha]
    apply Units.ext
    change (p i) (algebraMap P.K Ω y.val) = algebraMap P.K Ω y.val
    rw [← AlgEquiv.restrictNormal_commutes, d.inertia_trivial P i hi,AlgEquiv.one_apply]
  · rw [d.cyclic_norm ha P (UnramifiedStage.finrank_ofDegree F n (NeZero.pos n)),hy]
    exact Units.ext he

include d ha in
/-- For a locally extendible factor set with trivial mixed inertia pairs,
the unit condition along the powers of Frobenius kills its continuous class. -/
theorem unitClass_zero {f : W × W → Ωˣ} (hf : IsMulCocycle₂ f)
    (e : ExtendsLocally (Prod.map p p) f)
    (hl : ∀ i, d.degree i = 1 → ∀ g, f (i,g) = 1)
    (hr : ∀ i, d.degree i = 1 → ∀ g, f (g,i) = 1)
    (hu : ∀ i : ℕ, f (d.φ ^ i,d.φ) ∈ integralUnits F) : e.unitClass d.dense ha hf = 0 := by
  let D : InertiaSplitting f := ⟨d.degree,d.φ,d.lift,hl,hr⟩
  obtain ⟨n,hn⟩ := D.exists_period e
  let : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨b,hb,he⟩ := d.solve_norm ha (n := n) _ (D.scalar_mem hf _ hu n) (D.scalar_fixed hf hn)
  obtain ⟨v,hv,hd⟩ := D.extends_primitive hf b hb hn.right he (d.finite_degree _
    (UnramifiedStage.finrank_ofDegree F n hn.pos))
  have hs : LocallySplit e.lift := locallySplit_of_dense d.dense ha (lc_unit_action F) e.lc hv
    (fun g k => (hd g k).trans (e.restrict (g,k)).symm)
  unfold ExtendsLocally.unitClass
  exact hs.galoisClass_zero _ _

end Langlands.Endoscopy.Weighted.WeylCup.IsWeilProjection
