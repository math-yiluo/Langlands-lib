import Langlands.Stabilization.Global.HeckeTestChart

/-! # The global Hecke space and the twisted adelic tests coincide on a chart -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral

namespace HeckeStage.TestChart

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}

/-- Every element of the trivial central subgroup is the identity. -/
theorem coe_eq_one (hc : X.TestChart T K) (z : X.D.X) : z.val = 1 :=
  Subgroup.mem_bot.mp (hc.central ▸ z.2)

/-- With trivial central subgroup the central character is trivial. -/
theorem chi_eq_one (hc : X.TestChart T K) (z : X.D.X) : X.D.χ z = 1 := by
  have hz : z = 1 := Subtype.ext (hc.coe_eq_one z)
  rw [hz, map_one]

/-- Translating on the right by the automorphism of the infinite compact gives
the same functions as translating by the infinite compact itself. -/
theorem range_right (hc : X.TestChart T K) (f : AdelicGroupPoints F X.G → ℂ) :
    Set.range (fun (k : X.D.K) (x : AdelicGroupPoints F X.G) =>
        f (x * X.D.θ (ofInfinite F X.G k.val))) =
      Set.range (fun (k : T.K) (x : AdelicGroupPoints F X.G) =>
        f (x * ofInfinite F X.G k.val)) := by
  ext g
  constructor
  · rintro ⟨k, rfl⟩
    have hk : X.D.θ (ofInfinite F X.G k.val) ∈
        Set.range (fun k : X.D.K => ofInfinite F X.G k.val) := by
      rw [← hc.infinite]
      exact ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := hk
    refine ⟨⟨k'.val, hc.compact.ge k'.2⟩, ?_⟩
    funext x
    simp only [hk']
  · rintro ⟨k, rfl⟩
    have hk : ofInfinite F X.G k.val ∈
        Set.range (fun k : X.D.K => X.D.θ (ofInfinite F X.G k.val)) := by
      rw [hc.infinite]
      exact ⟨⟨k.val, hc.compact.le k.2⟩, rfl⟩
    obtain ⟨k', hk'⟩ := hk
    refine ⟨k', ?_⟩
    funext x
    simp only [hk']

/-- The right translates of `x ↦ f x⁻¹` are the functions `x ↦ f (k⁻¹ x⁻¹)`. -/
theorem range_left (hc : X.TestChart T K) (f : AdelicGroupPoints F X.G → ℂ) :
    Set.range (fun (k : X.D.K) (x : AdelicGroupPoints F X.G) =>
        f ((ofInfinite F X.G k.val)⁻¹ * x⁻¹)) =
      Set.range (fun (k : T.K) (x : AdelicGroupPoints F X.G) =>
        f (x * ofInfinite F X.G k.val)⁻¹) := by
  ext g
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨k.val, hc.compact.ge k.2⟩, ?_⟩
    funext x
    simp only [mul_inv_rev]
  · rintro ⟨k, rfl⟩
    refine ⟨⟨k.val, hc.compact.le k.2⟩, ?_⟩
    funext x
    simp only [mul_inv_rev]

/-- An element of the global Hecke space is a twisted adelic test. -/
theorem test_of_mem (hc : X.TestChart T K) {f : AdelicGroupPoints F X.G → ℂ}
    (hf : f ∈ X.D.space) :
    IsAdelicTestFunction F X.G f ∧ IsInfiniteSubgroupFiniteFunction F X.G T.K f ∧
      IsInfiniteSubgroupFiniteFunction F X.G T.K (fun x => f x⁻¹) := by
  obtain ⟨hs, ⟨C, hC, hfC⟩, -, b, hl, hr, hi, -⟩ := hf
  have := b.finite
  refine ⟨⟨hs, ?_, b.level.toSubgroup, b.level.isOpen, hi⟩, ?_, ?_⟩
  · have hsub : Function.support f ⊆ C := by
      intro x hx
      obtain ⟨y, hy, z, rfl⟩ := hfC x hx
      rw [hc.coe_eq_one z, mul_one]
      exact hy
    exact hC.closure_of_subset hsub
  · let M : X.D.K → AdelicGroupPoints F X.G → ℂ :=
      fun k x => f (x * X.D.θ (ofInfinite F X.G k.val))
    have hcol : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x k => M k x)) :=
      Submodule.finiteDimensional_of_le
        (Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hr x))
    have hrow := (HeckeStage.finite_rows_iff_columns M).mpr hcol
    have he := hc.range_right f
    rw [he] at hrow
    exact hrow
  · let M : X.D.K → AdelicGroupPoints F X.G → ℂ :=
      fun k x => f ((ofInfinite F X.G k.val)⁻¹ * x⁻¹)
    have hcol : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x k => M k x)) :=
      Submodule.finiteDimensional_of_le
        (Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hl x⁻¹))
    have hrow := (HeckeStage.finite_rows_iff_columns M).mpr hcol
    have he := hc.range_left f
    rw [he] at hrow
    exact hrow

/-- A twisted adelic test lies in the global Hecke space. -/
theorem mem_of_test (hc : X.TestChart T K) {f : AdelicGroupPoints F X.G → ℂ}
    (hf : IsAdelicTestFunction F X.G f ∧ IsInfiniteSubgroupFiniteFunction F X.G T.K f ∧
      IsInfiniteSubgroupFiniteFunction F X.G T.K (fun x => f x⁻¹)) :
    f ∈ X.D.space := by
  obtain ⟨⟨hs, hcs, Ll, hLl, hl⟩, hright, hleft⟩ := hf
  obtain ⟨Lr, hLr, hr⟩ := hs.2.2
  obtain ⟨φ, hφ⟩ := hc.finite
  -- Matrix coefficients of the left action, with the argument inverted.
  let Ml : X.D.K → AdelicGroupPoints F X.G → ℂ :=
    fun k x => f ((ofInfinite F X.G k.val)⁻¹ * x⁻¹)
  -- Matrix coefficients of the right action through the automorphism.
  let Mr : X.D.K → AdelicGroupPoints F X.G → ℂ :=
    fun k x => f (x * X.D.θ (ofInfinite F X.G k.val))
  have hl' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Ml)) := by
    have he := hc.range_left f
    rw [he]
    exact hleft
  have hr' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Mr)) := by
    have he := hc.range_right f
    rw [he]
    exact hright
  have hlc := (HeckeStage.finite_rows_iff_columns Ml).mp hl'
  have hrc := (HeckeStage.finite_rows_iff_columns Mr).mp hr'
  let level : OpenSubgroup (FiniteAdelicGroupPoints F X.G) :=
    X.D.Kf ⊓ { toSubgroup := Ll, isOpen' := hLl } ⊓
      OpenSubgroup.comap φ.toMonoidHom φ.continuous_toFun { toSubgroup := Lr, isOpen' := hLr }
  let b : X.D.Bound :=
    { coeff := Submodule.span ℂ (Set.range fun x k => Ml k x) ⊔
        Submodule.span ℂ (Set.range fun x k => Mr k x)
      finite := Submodule.finiteDimensional_sup _ _
      level := level
      le := inf_le_left.trans inf_le_left }
  refine ⟨hs, ⟨tsupport f, hcs, fun x hx => ⟨x, subset_tsupport f hx, 1, mul_one x⟩⟩,
    fun x z => ?_, b, fun x => ?_, fun x => ?_, fun k hk x => ?_, fun k hk x => ?_⟩
  · rw [hc.coe_eq_one z, hc.chi_eq_one z, mul_one, inv_one, Units.val_one, mul_one]
  · refine Submodule.mem_sup_left (Submodule.subset_span ⟨x⁻¹, ?_⟩)
    funext k
    simp only [Ml, inv_inv]
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, rfl⟩)
  · exact hl k hk.1.2 x
  · rw [hφ k]
    exact hr (φ k) hk.2 x

end HeckeStage.TestChart

open HeckeStage.TestChart in
/-- On a chart with trivial central subgroup, the identity on functions is an
equivalence between the global Hecke space and the twisted adelic tests. At every
sufficiently large finite set of places containing the bad places, each test lies
in the level space and has unit factors off that set. -/
theorem heckeTestChart : HeckeTestChartStatement := by
  intro hL hU F _ _ X _ _ T K hc
  have hcpt : IsCompact
      (CanonicalSelectedTrace.outside (G := X.G) K.L ∅ : Set (AdelicGroupPoints F X.G)) := by
    rw [← K.away_eq ∅, Subgroup.coe_map]
    exact (K.away ∅).isCompact.image continuous_subtype_val
  let e : X.D.space ≃ T.Test :=
    { toFun := fun f => ⟨f.val, hc.test_of_mem f.2⟩
      invFun := fun h => ⟨h.val, hc.mem_of_test h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨hc.chi_eq_one, e, fun _ => rfl, fun f => ?_⟩
  obtain ⟨b, hb⟩ := f.2.2.2.2
  obtain ⟨S, -, hS⟩ := (hL X.D X.U.K X.levels).2.1 b ∅
  have hu := (hU F X.G T K.L K.compact K.eventual hcpt).1 (e f)
  filter_upwards [eventually_ge_atTop X.V, eventually_ge_atTop S, hu] with V h1 h2 h3
  exact ⟨h1, (hS V h2).2 f.val f.2 hb, h3⟩

end Langlands.Stabilization.Global
