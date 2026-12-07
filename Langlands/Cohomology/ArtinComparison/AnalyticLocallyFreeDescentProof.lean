import Langlands.Cohomology.ArtinComparison.AnalyticLocallyFreeDescent
import Langlands.Cohomology.ArtinComparison.AnalyticPresentationRank
import Langlands.Cohomology.ArtinComparison.AnalyticVanishingZariski
import Langlands.Cohomology.ArtinComparison.SchurPresentationFree
import Langlands.Cohomology.ArtinComparison.PullbackOverOpens

/-! # Local freeness descends along complex analytification: the proof -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules Topology Filter
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

/-- On a Jacobson scheme, a sheaf of modules that is finite free near every closed point is
finite locally free. -/
theorem isFiniteLocallyFreeModule_of_closedPoints {X : Scheme.{0}} [JacobsonSpace X]
    {F : X.Modules}
    (h : ∀ z ∈ closedPoints X, ∃ (U : X.Opens) (_ : z ∈ U) (d : ℕ),
      Nonempty (free (Fin d) ≅ F.over U)) :
    IsFiniteLocallyFreeModule F := by
  intro x
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := closure {x}) ⟨x, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  obtain ⟨U, hzU, d, hb⟩ := h z hzc
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hz U U.isOpen hzU
  rw [Set.mem_singleton_iff] at hy
  exact ⟨U, hy ▸ hyU, d, hb⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Direct image along the restriction of a morphism of scalar sheaves to the opens over `U`
has a left adjoint. -/
theorem isRightAdjoint_pushforward_ringMapOverOpens {X Y : TopCat.{0}} {p : X ⟶ Y}
    {S : Y.Sheaf RingCat.{0}} {R : X.Sheaf RingCat.{0}}
    (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat p).obj R) (U : Opens Y) :
    (pushforward.{0} (ringMapOverOpens φ U)).IsRightAdjoint :=
  inferInstance

variable (R : Over (Spec (.of ℂ)))

/-- **Pointwise rank of an analytified presentation.** If `F` is presented on `U` by the matrix
of regular functions `Φ`, and the analytification of `F` is free of rank `d` on a classical open
`V` inside the complex points of `U`, then at every point `y` of `V` the complex matrix of values
of `Φ` has rank `|I| - d`. -/
theorem rank_complexLocalValue_add_eq_card {F : R.left.Modules} {U : R.left.Opens}
    {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (Φ : Matrix I K ((R.left.ringCatSheaf.over U).obj.obj (op (Over.mk (𝟙 U)))))
    (q : free I ⟶ F.over U)
    (hq : freeMat (Φ.map (scalarEnd (Over.mkIdTerminal (X := U)).op)) ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hq))
    {V : Opens (complexPoints R)} (hV : V ≤ complexZariskiOpen R U) {d : ℕ}
    (b : free (Fin d) ≅ ((complexModuleAnalytification R).obj F).over V)
    (y : complexPoints R) (hy : y ∈ V) :
    (Matrix.of fun i k => complexLocalValue R U (Φ i k) y).rank + d = Fintype.card I := by
  let φ := complexAnalytificationRingMap R
  let ψ := ringMapOverOpens φ U
  let Uan : Opens (complexPoints R) := complexZariskiOpen R U
  have := isRightAdjoint_pushforward_ringMapOverOpens φ U
  have : (SheafOfModules.pullback.{0} ψ).Additive := additive_of_isLeftAdjoint _
  obtain ⟨q₁, hq₁, ⟨hc₁⟩⟩ := exists_isColimit_freeMat_map (SheafOfModules.pullback.{0} ψ)
    (asIso (pullbackObjUnitToUnit ψ)).symm _ q hq hc ((pullbackOverOpensIso φ U).app F)
  let Φ₁ : Matrix I K (((complexHolomorphicRings R).over Uan).obj.obj (op (Over.mk (𝟙 Uan)))) :=
    Φ.map fun a => complexAnalytification R U a
  have hmat₁ : (Φ.map (scalarEnd (Over.mkIdTerminal (X := U)).op)).map
      (transportEnd (SheafOfModules.pullback.{0} ψ) (asIso (pullbackObjUnitToUnit ψ)).symm) =
      Φ₁.map (scalarEnd (Over.mkIdTerminal (X := Uan)).op) := by
    refine Matrix.ext fun i k => transportEnd_pullback_scalarEnd ψ _ _ _ _ fun Y => ?_
    apply Subtype.ext
    funext z
    exact (complexLocalValue_res (leOfHom Y.unop.hom) (Φ i k) z.2).symm
  revert hq₁
  rw [hmat₁]
  intro hq₁ hc₁
  let Φ₂ : Matrix I K (((complexHolomorphicRings R).over V).obj.obj (op (Over.mk (𝟙 V)))) :=
    Φ₁.map fun a => complexHolomorphicRestrict (homOfLE hV) a
  obtain ⟨q₂, hq₂, ⟨hc₂⟩⟩ := exists_isColimit_overMap_scalarEnd (complexHolomorphicRings R)
    (homOfLE hV) Φ₁ Φ₂ (fun _ _ _ => rfl) q₁ hq₁ hc₁
  have h := rank_holomorphicValue_add_eq_card V (Φ₂.map (scalarEnd (Over.mkIdTerminal (X := V)).op))
    q₂ hq₂ hc₂ b ⟨y, hy⟩
  convert h using 3
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.of_apply, Matrix.map_apply]
  exact (congrFun (holomorphicValue_scalarEnd V (Φ₂ i k)) ⟨y, hy⟩).symm

/-- Restriction of sections along `W ≤ V ≤ U` is restriction along `W ≤ U`. -/
theorem presheaf_map_map_apply {X : Scheme.{0}} {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (a : Γ(X, U)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op a) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Evaluation of regular functions on `U` at a complex point of `U`, as a ring
homomorphism. -/
def complexEval {U : R.left.Opens} (y : complexPoints R) (hy : y ∈ complexZariskiOpen R U) :
    Γ(R.left, U) →+* ℂ :=
  (Pi.evalRingHom (fun _ : complexZariskiOpen R U => ℂ) ⟨y, hy⟩).comp
    ((complexHolomorphicSections R (complexZariskiOpen R U)).val.toRingHom.comp
      (complexAnalytification R U))

theorem complexEval_apply {U : R.left.Opens} (y : complexPoints R)
    (hy : y ∈ complexZariskiOpen R U) (g : Γ(R.left, U)) :
    complexEval R y hy g = complexLocalValue R U g y := rfl

theorem mem_complexZariskiOpen_basicOpen_iff {U : R.left.Opens} (g : Γ(R.left, U))
    (y : complexPoints R) :
    y ∈ complexZariskiOpen R (R.left.basicOpen g) ↔ complexLocalValue R U g y ≠ 0 :=
  mem_basicOpen_iff_localValue_ne_zero g ((rationalPointEquiv ℂ R).symm y)

/-- **Freeness near a closed point.** Under the hypotheses of the descent statement, `F` is
finite free on a Zariski neighbourhood of every closed point. -/
theorem exists_free_nhds_of_closedPoint [Smooth R.hom] {F : R.left.Modules}
    [F.IsFinitePresentation]
    (hFan : IsFiniteLocallyFreeModule ((complexModuleAnalytification R).obj F)) (z : R.left)
    (hz : z ∈ closedPoints R.left) :
    ∃ (W : R.left.Opens) (_ : z ∈ W) (d : ℕ), Nonempty (free (Fin d) ≅ F.over W) := by
  classical
  obtain ⟨p₀, hp₀⟩ :=
    Langlands.AlgebraicGeometry.ClosedRationalPoints.exists_rationalPoint_of_isClosed z hz
  obtain ⟨U, hzU, I, K, _, _, Φ, q, hq, ⟨hc⟩⟩ := exists_scalarEnd_presentation (M := F) z
  obtain ⟨a, rfl⟩ : ∃ a : Matrix I K Γ(R.left, U), a = Φ := ⟨Φ, rfl⟩
  -- the complex point and an analytic trivialization near it
  set x₀ : complexPoints R := rationalPointEquiv ℂ R p₀ with hx₀
  have hx₀U : x₀ ∈ complexZariskiOpen R U := by
    change ((rationalPointEquiv ℂ R).symm x₀).left (IsLocalRing.closedPoint ℂ) ∈ U
    rw [hx₀, Equiv.symm_apply_apply, hp₀]
    exact hzU
  obtain ⟨V₁, hxV₁, d, ⟨b₁⟩⟩ := hFan x₀
  let V : Opens (complexPoints R) := V₁ ⊓ complexZariskiOpen R U
  have hVU : V ≤ complexZariskiOpen R U := inf_le_right
  have hx₀V : x₀ ∈ V := ⟨hxV₁, hx₀U⟩
  let i₁ : V ⟶ V₁ := homOfLE inf_le_left
  let G := overMap (complexHolomorphicRings R) i₁
  let b : free (Fin d) ≅ ((complexModuleAnalytification R).obj F).over V :=
    mapFreeIso G (Fin d) (overMapUnitIso (R := complexHolomorphicRings R) i₁).symm ≪≫
      G.mapIso b₁ ≪≫ (overFunctorMap (complexHolomorphicRings R) i₁).app _
  have hrank : ∀ y (hy : y ∈ V),
      (a.map (complexEval R y (hVU hy))).rank + d = Fintype.card I :=
    fun y hy => rank_complexLocalValue_add_eq_card R a q hq hc hVU b y hy
  -- an invertible maximal minor at the complex point
  obtain ⟨r, ρ, κ, hr, hρ, hB₀⟩ :=
    exists_rank_eq_isUnit_det_submatrix (a.map (complexEval R x₀ hx₀U))
  have hrd := hrank x₀ hx₀V
  rw [hr] at hrd
  obtain ⟨e, he⟩ : ∃ e : Fin r ⊕ Fin d ≃ I, ∀ j, e (Sum.inl j) = ρ j := by
    have hcompl : Fintype.card {i // i ∉ Set.range ρ} = d := by
      have h1 := Fintype.card_subtype_compl (fun i => i ∈ Set.range ρ)
      have h2 : Fintype.card {i // i ∈ Set.range ρ} = r := by
        convert (Fintype.card_congr (Equiv.ofInjective ρ hρ)).symm.trans (Fintype.card_fin r)
      omega
    exact ⟨(Equiv.sumCongr (Equiv.ofInjective ρ hρ) (Fintype.equivFinOfCardEq hcompl).symm).trans
      (Equiv.sumCompl (· ∈ Set.range ρ)), fun j => rfl⟩
  have hρe : e ∘ Sum.inl = ρ := funext he
  -- the determinant of the minor and the Schur defect
  set δ : Γ(R.left, U) := (a.submatrix ρ κ).det with hδ
  have hevδ : ∀ y (hy : y ∈ complexZariskiOpen R U),
      complexEval R y hy δ = ((a.map (complexEval R y hy)).submatrix ρ κ).det := fun y hy => by
    rw [hδ, RingHom.map_det]
    rfl
  have hδx₀ : complexLocalValue R U δ x₀ ≠ 0 := by
    rw [← complexEval_apply R x₀ hx₀U, hevδ]
    exact hB₀.ne_zero
  have hD : ∀ y (hy : y ∈ V), complexLocalValue R U δ y ≠ 0 → ∀ i k,
      complexLocalValue R U (schurDefect a ρ κ i k) y = 0 := by
    intro y hy hδy i k
    have h1 : schurDefect (a.map (complexEval R y (hVU hy))) ρ κ = 0 := by
      apply schurDefect_eq_zero_of_rank_le _ ρ κ
      · have := hrank y hy
        omega
      · rw [← hevδ y (hVU hy)]
        exact isUnit_iff_ne_zero.mpr hδy
    have h2 := congrFun (congrFun (schurDefect_map (complexEval R y (hVU hy)) a ρ κ) i) k
    rw [h1] at h2
    exact h2
  have hev : ∀ ik : I × K, ∀ᶠ y in 𝓝 x₀,
      complexLocalValue R U (schurDefect a ρ κ ik.1 ik.2) y = 0 := by
    intro ik
    let O : Opens (complexPoints R) := V ⊓ complexZariskiOpen R (R.left.basicOpen δ)
    have hx₀O : x₀ ∈ O := ⟨hx₀V, (mem_complexZariskiOpen_basicOpen_iff R δ x₀).mpr hδx₀⟩
    filter_upwards [O.isOpen.mem_nhds hx₀O] with y hy
    exact hD y hy.1 ((mem_complexZariskiOpen_basicOpen_iff R δ y).mp hy.2) ik.1 ik.2
  -- the Schur defect vanishes on a Zariski neighbourhood
  have hp₀U : p₀.left (IsLocalRing.closedPoint ℂ) ∈ U := by rw [hp₀]; exact hzU
  obtain ⟨W, hWU, hzW, hW⟩ := exists_le_res_eq_zero_of_eventually_complexLocalValue_eq_zero R
    (fun ik : I × K => schurDefect a ρ κ ik.1 ik.2) p₀ hp₀U hev
  have hzbO : z ∈ R.left.basicOpen δ := by
    rw [← hp₀]
    refine (mem_basicOpen_iff_localValue_ne_zero δ p₀).mpr ?_
    have h4 := hδx₀
    change localValue R U δ ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ R p₀)) ≠ 0
      at h4
    rwa [Equiv.symm_apply_apply] at h4
  let W₂ : R.left.Opens := W ⊓ R.left.basicOpen δ
  have hW₂W : W₂ ≤ W := inf_le_left
  have hW₂U : W₂ ≤ U := hW₂W.trans hWU
  have hzW₂ : z ∈ W₂ := ⟨hp₀ ▸ hzW, hzbO⟩
  let res₂ : Γ(R.left, U) →+* Γ(R.left, W₂) := (R.left.presheaf.map (homOfLE hW₂U).op).hom
  have hunit : IsUnit (res₂ δ) := by
    have h5 : res₂ δ = R.left.presheaf.map (homOfLE (inf_le_right : W₂ ≤ R.left.basicOpen δ)).op
        (R.left.presheaf.map (homOfLE (R.left.basicOpen_le δ)).op δ) :=
      (presheaf_map_map_apply _ _ δ).symm
    rw [h5]
    exact (R.left.toRingedSpace.isUnit_res_basicOpen δ).map _
  have hδ₂ : IsUnit ((a.map res₂).submatrix ρ κ).det := by
    have h6 : ((a.map res₂).submatrix ρ κ).det = res₂ δ := by
      rw [hδ, RingHom.map_det]
      rfl
    rw [h6]
    exact hunit
  have hD₂ : schurDefect (a.map res₂) ρ κ = 0 := by
    rw [← schurDefect_map]
    refine Matrix.ext fun i k => ?_
    change res₂ (schurDefect a ρ κ i k) = 0
    rw [show res₂ (schurDefect a ρ κ i k) = R.left.presheaf.map (homOfLE hW₂W).op
        (R.left.presheaf.map (homOfLE hWU).op (schurDefect a ρ κ i k)) from
      (presheaf_map_map_apply hWU hW₂W _).symm, hW (i, k), map_zero]
  have hΦ₂ := eq_mul_inv_mul_of_schurDefect_eq_zero (a.map res₂) ρ κ hδ₂ hD₂
  rw [← hρe] at hδ₂ hΦ₂
  -- the presentation restricted to `W₂` has a free cokernel
  let ψ₂ : Γ(R.left, W₂) →+* (R.left.ringCatSheaf.over W₂).obj.obj (op (Over.mk (𝟙 W₂))) :=
    RingHom.id _
  obtain ⟨q₂, hq₂, ⟨hc₂⟩⟩ := exists_isColimit_overMap_scalarEnd R.left.ringCatSheaf
    (homOfLE hW₂U) a ((a.map res₂).map ψ₂)
    (fun i l Y => presheaf_map_map_apply hW₂U (leOfHom Y.unop.hom) (a i l)) q hq hc
  exact ⟨W₂, hzW₂, d, nonempty_free_iso_of_eq_mul_inv_mul (Over.mkIdTerminal (X := W₂)).op
    ψ₂ e κ (a.map res₂) hδ₂ hΦ₂ q₂ hq₂ hc₂⟩

/-- **Local freeness descends along analytification.** A finitely presented sheaf of modules on a
smooth complex scheme whose analytification is finite locally free is finite locally free. -/
theorem analyticLocallyFreeDescent : AnalyticLocallyFreeDescentStatement := by
  intro R _ F hFP hFan
  have : JacobsonSpace R.left := LocallyOfFiniteType.jacobsonSpace R.hom
  exact isFiniteLocallyFreeModule_of_closedPoints fun z hz =>
    exists_free_nhds_of_closedPoint R hFan z hz

end Langlands.Cohomology.ArtinComparison
