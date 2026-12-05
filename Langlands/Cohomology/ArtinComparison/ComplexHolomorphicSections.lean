import Langlands.Cohomology.ArtinComparison.NormalCrossingsBoundedExtension
import Langlands.AlgebraicGeometry.PointTopology.SchemeLocalSections
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # Scalar holomorphic functions on complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold (localValue localValue_of_mem localValue_comp
  localValue_openOver)
open Langlands.AlgebraicGeometry.PointManifold.Analytic
  (continuous_regularEvaluation regularEvaluation)

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

/-- The open set of complex points belonging to an algebraic open subscheme. -/
def complexZariskiOpen (Y : Over (Spec (.of ℂ))) (U : Y.left.Opens) :
    Opens (complexPoints Y) :=
  ⟨{y | ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U}, by
    change IsOpen[schemePointTopology ℂ Y ℂ] {y : RingPoint ℂ Y ℂ |
      ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U}
    convert isOpen_schemePointLocus ℂ ℂ Y U using 1
    ext y
    change ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U ↔
      Set.range y.left ⊆ U
    erw [rationalPointEquiv_symm_left]
    exact (range_subset_open_iff_closedPoint ℂ Y ℂ U y).symm⟩

theorem complexLocalValue_res {U W : Y.left.Opens} (hWU : W ≤ U) (a : Γ(Y.left, U))
    {y : complexPoints Y} (hy : y ∈ complexZariskiOpen Y W) :
    complexLocalValue Y W (Y.left.presheaf.map (homOfLE hWU).op a) y =
      complexLocalValue Y U a y := by
  let p := (rationalPointEquiv ℂ Y).symm y
  have hg := Y.left.presheaf.germ_res_apply (homOfLE hWU) (p.left (IsLocalRing.closedPoint ℂ)) hy a
  change localValue Y W _ p = localValue Y U _ p
  rw [localValue_of_mem _ hy, localValue_of_mem _ (hWU hy)]
  exact congrArg (Langlands.AlgebraicGeometry.Picard.pointEval Y p) hg

private theorem rationalPointEquiv_symm_complexPoint_map (p : X ⟶ Y)
    (x : complexPoints X) :
    (rationalPointEquiv ℂ Y).symm ((schemePointTopCatFunctor ℂ ℂ).map p x) =
      (rationalPointEquiv ℂ X).symm x ≫ p := by
  change RingPoint ℂ X ℂ at x
  apply (rationalPointEquiv ℂ Y).injective
  change (rationalPointEquiv ℂ Y) ((rationalPointEquiv ℂ Y).symm (x ≫ p)) = _
  erw [Equiv.apply_symm_apply]

theorem complexLocalValue_map (p : X ⟶ Y) (U : Y.left.Opens) (a : Γ(Y.left, U))
    (x : complexPoints X) :
    complexLocalValue Y U a ((schemePointTopCatFunctor ℂ ℂ).map p x) =
      complexLocalValue X (p.left ⁻¹ᵁ U) (p.left.app U a) x := by
  unfold complexLocalValue
  rw [rationalPointEquiv_symm_complexPoint_map, localValue_comp]

variable {f g : complexPoints Y → ℂ} {y : complexPoints Y}

theorem IsComplexAnalyticAt.congr (hf : IsComplexAnalyticAt f y) (hfg : f =ᶠ[𝓝 y] g) :
    IsComplexAnalyticAt g y := by
  obtain ⟨U, hy, m, a, F, hF, he⟩ := hf
  change f =ᶠ[𝓝 y] fun z => F (fun i => complexLocalValue Y U (a i) z) at he
  exact ⟨U, hy, m, a, F, hF, hfg.symm.trans he⟩

theorem isComplexAnalyticAt_const (c : ℂ) :
    IsComplexAnalyticAt (fun _ : complexPoints Y => c) y :=
  ⟨⊤, trivial, 0, Fin.elim0, fun _ => c, analyticAt_const, EventuallyEq.rfl⟩

theorem isComplexAnalyticAt_complexLocalValue {U : Y.left.Opens} (a : Γ(Y.left, U))
    (hy : y ∈ complexZariskiOpen Y U) : IsComplexAnalyticAt (complexLocalValue Y U a) y :=
  ⟨U, hy, 1, fun _ => a, fun z => z 0, (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _, EventuallyEq.rfl⟩

theorem IsComplexAnalyticAt.comp (hf : IsComplexAnalyticAt f y) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H (f y)) : IsComplexAnalyticAt (H ∘ f) y := by
  obtain ⟨U, hy, m, a, F, hF, he⟩ := hf
  change f =ᶠ[𝓝 y] fun z => F (fun i => complexLocalValue Y U (a i) z) at he
  refine ⟨U, hy, m, a, H ∘ F, hH.comp_of_eq hF he.eq_of_nhds.symm, ?_⟩
  exact he.fun_comp H

theorem IsComplexAnalyticAt.comp₂ (hf : IsComplexAnalyticAt f y) (hg : IsComplexAnalyticAt g y)
    {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (f y, g y)) :
    IsComplexAnalyticAt (fun z => H (f z, g z)) y := by
  obtain ⟨U, hyU, m, a, F, hF, hf⟩ := hf
  obtain ⟨V, hyV, n, b, G, hG, hg⟩ := hg
  change f =ᶠ[𝓝 y] fun z => F (fun i => complexLocalValue Y U (a i) z) at hf
  change g =ᶠ[𝓝 y] fun z => G (fun i => complexLocalValue Y V (b i) z) at hg
  let W := U ⊓ V
  have hy : y ∈ complexZariskiOpen Y W := ⟨hyU, hyV⟩
  let c : Fin (m + n) → Γ(Y.left, W) := Fin.addCases
    (fun i => Y.left.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op (a i))
    (fun i => Y.left.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op (b i))
  let value (z : complexPoints Y) (i : Fin (m + n)) := complexLocalValue Y W (c i) z
  let l (w : Fin (m + n) → ℂ) (i : Fin m) := w (i.castAdd n)
  let r (w : Fin (m + n) → ℂ) (i : Fin n) := w (i.natAdd m)
  have hl (z) (hz : z ∈ complexZariskiOpen Y W) :
      l (value z) = fun i => complexLocalValue Y U (a i) z := by
    funext i
    simpa only [l, value, c, Fin.addCases_left] using
      complexLocalValue_res (inf_le_left : W ≤ U) (a i) hz
  have hr (z) (hz : z ∈ complexZariskiOpen Y W) :
      r (value z) = fun i => complexLocalValue Y V (b i) z := by
    funext i
    simpa only [r, value, c, Fin.addCases_right] using
      complexLocalValue_res (inf_le_right : W ≤ V) (b i) hz
  have hlAn : AnalyticAt ℂ l (value y) :=
    AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (m + n) => ℂ) (i.castAdd n)).analyticAt _
  have hrAn : AnalyticAt ℂ r (value y) :=
    AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (m + n) => ℂ) (i.natAdd m)).analyticAt _
  refine ⟨W, hy, m + n, c, fun w => H (F (l w), G (r w)), ?_, ?_⟩
  · refine hH.comp_of_eq ((hF.comp_of_eq hlAn (hl y hy)).prod
      (hG.comp_of_eq hrAn (hr y hy))) (Prod.ext ?_ ?_)
    · exact (congrArg F (hl y hy)).trans hf.eq_of_nhds.symm
    · exact (congrArg G (hr y hy)).trans hg.eq_of_nhds.symm
  · filter_upwards [hf, hg, (complexZariskiOpen Y W).isOpen.mem_nhds hy] with z hfz hgz hz
    change H (f z, g z) = H (F (l (value z)), G (r (value z)))
    rw [hl z hz, hr z hz, hfz, hgz]

theorem IsComplexAnalyticAt.add (hf : IsComplexAnalyticAt f y) (hg : IsComplexAnalyticAt g y) :
    IsComplexAnalyticAt (f + g) y :=
  hf.comp₂ hg (H := fun p => p.1 + p.2) (analyticAt_fst.add analyticAt_snd)

theorem IsComplexAnalyticAt.mul (hf : IsComplexAnalyticAt f y) (hg : IsComplexAnalyticAt g y) :
    IsComplexAnalyticAt (f * g) y :=
  hf.comp₂ hg (H := fun p => p.1 * p.2) (analyticAt_fst.mul analyticAt_snd)

theorem IsComplexAnalyticAt.neg (hf : IsComplexAnalyticAt f y) : IsComplexAnalyticAt (-f) y :=
  hf.comp (H := fun z => -z) analyticAt_id.neg

/-- A scheme morphism pulls back germs of scalar holomorphic functions. -/
theorem IsComplexAnalyticAt.pullback (p : X ⟶ Y) {x : complexPoints X}
    (hf : IsComplexAnalyticAt f ((schemePointTopCatFunctor ℂ ℂ).map p x)) :
    IsComplexAnalyticAt (f ∘ (schemePointTopCatFunctor ℂ ℂ).map p) x := by
  obtain ⟨U, hx, m, a, F, hF, hf⟩ := hf
  have hx' : x ∈ complexZariskiOpen X (p.left ⁻¹ᵁ U) := by
    change ((rationalPointEquiv ℂ Y).symm
      ((schemePointTopCatFunctor ℂ ℂ).map p x)).left (IsLocalRing.closedPoint ℂ) ∈ U at hx
    rw [rationalPointEquiv_symm_complexPoint_map] at hx
    exact hx
  refine ⟨p.left ⁻¹ᵁ U, hx', m, fun i => p.left.app U (a i), F, ?_, ?_⟩
  · simpa only [complexLocalValue_map] using hF
  · have hf' : ∀ᶠ z in 𝓝 x, f ((schemePointTopCatFunctor ℂ ℂ).map p z) =
        F (fun i => complexLocalValue Y U (a i) ((schemePointTopCatFunctor ℂ ℂ).map p z)) :=
      ((schemePointTopCatFunctor ℂ ℂ).map p).hom.continuous.continuousAt hf
    filter_upwards [hf'] with z hz
    simpa only [Function.comp_apply, complexLocalValue_map] using hz

/-- A local regular section has continuous scalar evaluation at each point of its domain. -/
theorem continuousAt_complexLocalValue {U : Y.left.Opens} (a : Γ(Y.left, U))
    (hy : y ∈ complexZariskiOpen Y U) : ContinuousAt (complexLocalValue Y U a) y := by
  let : TopologicalSpace (RingPoint ℂ Y ℂ) := schemePointTopology ℂ Y ℂ
  change RingPoint ℂ Y ℂ at y
  have hyU : y.left (IsLocalRing.closedPoint ℂ) ∈ U := by
    change ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ U at hy
    rwa [rationalPointEquiv_symm_left] at hy
  obtain ⟨W, hW, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset hyU
  let : IsAffine (openOver ℂ Y W).left := hW
  let chart := openPointMap ℂ Y ℂ W
  let q := openPointLift ℂ Y ℂ W y
    ((range_subset_open_iff_closedPoint ℂ Y ℂ W y).mpr hyW)
  have hq : chart q = y := openPointMap_lift ℂ Y ℂ W y _
  let aW : AffineCoordinateRing ℂ (openOver ℂ Y W) :=
    W.ι.appLE U ⊤ ((Scheme.Opens.ι_preimage_self W).ge.trans
    (W.ι.preimage_mono hWU)) a
  have hv : complexLocalValue Y U a ∘ chart =
      fun z : RingPoint ℂ (openOver ℂ Y W) ℂ => regularEvaluation z aW := by
    funext z
    have h := localValue_openOver W U hWU a (r := (rationalPointEquiv ℂ _).symm z)
    rw [Equiv.apply_symm_apply] at h
    change localValue Y U a ((rationalPointEquiv ℂ Y).symm
      ((schemePointTopCatFunctor ℂ ℂ).map (openOverι ℂ Y W) z)) = _
    erw [rationalPointEquiv_symm_complexPoint_map (openOverι ℂ Y W)
      (show complexPoints (openOver ℂ Y W) from z)]
    exact h
  change ContinuousAt (X := RingPoint ℂ Y ℂ) (complexLocalValue Y U a) y
  rw [← hq]
  apply (isOpenEmbedding_schemeAffineChart ℂ ℂ Y ⟨W, hW⟩).continuousAt_iff.mp
  change ContinuousAt (complexLocalValue Y U a ∘ chart) q
  rw [hv]
  exact (continuous_regularEvaluation aW).continuousAt

theorem IsComplexAnalyticAt.continuousAt (hf : IsComplexAnalyticAt f y) :
    ContinuousAt f y := by
  obtain ⟨U, hy, m, a, F, hF, hf⟩ := hf
  change f =ᶠ[𝓝 y] fun z => F (fun i => complexLocalValue Y U (a i) z) at hf
  have ha : ContinuousAt (fun z i => complexLocalValue Y U (a i) z) y :=
    continuousAt_pi.mpr fun i => continuousAt_complexLocalValue (a i) hy
  exact (hF.continuousAt.comp ha).congr hf.symm

/-- Scalar holomorphy on open subsets, expressed by germs of ambient functions. -/
def complexHolomorphicLocal (Y : Over (Spec (.of ℂ))) :
    TopCat.LocalPredicate (fun _ : complexPoints Y => ℂ) where
  pred {V} f := ∀ y : V, ∃ g : complexPoints Y → ℂ, IsComplexAnalyticAt g y.1 ∧
    ∀ᶠ z in 𝓝 y.1, ∀ hz : z ∈ V, f ⟨z, hz⟩ = g z
  res i _ hf y := by
    obtain ⟨g, hg, he⟩ := hf (i y)
    exact ⟨g, hg, he.mono fun _ hz h => hz (i.le h)⟩
  locality f h y := by
    obtain ⟨W, hy, i, hf⟩ := h y
    obtain ⟨g, hg, he⟩ := hf ⟨y.1, hy⟩
    refine ⟨g, hg, ?_⟩
    filter_upwards [he, W.isOpen.mem_nhds hy] with z hz hzW _
    exact hz hzW

/-- The algebra of scalar holomorphic functions on an analytic open subset. -/
def complexHolomorphicSections (Y : Over (Spec (.of ℂ))) (V : Opens (complexPoints Y)) :
    Subalgebra ℂ (V → ℂ) where
  carrier := {f | (complexHolomorphicLocal Y).pred f}
  algebraMap_mem' c y :=
    ⟨fun _ => c, isComplexAnalyticAt_const c, Eventually.of_forall fun _ _ => rfl⟩
  add_mem' {f g} hf hg y := by
    obtain ⟨a, ha, hfa⟩ := hf y
    obtain ⟨b, hb, hgb⟩ := hg y
    refine ⟨a + b, ha.add hb, ?_⟩
    filter_upwards [hfa, hgb] with z hz hz' h
    exact congrArg₂ (· + ·) (hz h) (hz' h)
  mul_mem' {f g} hf hg y := by
    obtain ⟨a, ha, hfa⟩ := hf y
    obtain ⟨b, hb, hgb⟩ := hg y
    refine ⟨a * b, ha.mul hb, ?_⟩
    filter_upwards [hfa, hgb] with z hz hz' h
    exact congrArg₂ (· * ·) (hz h) (hz' h)

/-- Restriction of scalar holomorphic sections. -/
def complexHolomorphicRestrict (i : V ⟶ W) :
    complexHolomorphicSections Y W →ₐ[ℂ] complexHolomorphicSections Y V where
  toFun f := ⟨fun y => f.1 (i y), (complexHolomorphicLocal Y).res i f.1 f.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Scalar holomorphic functions, with their ring structures and restriction maps. -/
def complexHolomorphicPresheaf (Y : Over (Spec (.of ℂ))) :
    (complexPoints Y).Presheaf CommRingCat where
  obj V := CommRingCat.of (complexHolomorphicSections Y V.unop)
  map i := CommRingCat.ofHom (complexHolomorphicRestrict i.unop).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of scalar holomorphic functions on the space of complex points. -/
def complexHolomorphicSheaf (Y : Over (Spec (.of ℂ))) :
    (complexPoints Y).Sheaf CommRingCat :=
  ⟨complexHolomorphicPresheaf Y,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
      (TopCat.subpresheafToTypes.isSheaf (complexHolomorphicLocal Y))⟩

end Langlands.Cohomology.ArtinComparison
