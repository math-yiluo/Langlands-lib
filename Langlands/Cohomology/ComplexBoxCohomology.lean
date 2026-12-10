import Langlands.Cohomology.CompactBoxCohomology
import Langlands.Cohomology.ComplexBoxSheafGluing
import Langlands.Cohomology.ComplexSectionLifting
import Langlands.Cohomology.OpenCoherentRestriction
import Mathlib.Topology.GDelta.MetrizableSpace

/-! # Positive-degree vanishing near complex coordinate boxes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology
open Langlands.AlgebraicGeometry.CoherentSheaves Langlands.Analysis.SeveralComplex
open Langlands.Cohomology.OpenMayerVietoris
open Stacks.SheafOfModules

namespace Langlands.Cohomology

variable {ι : Type} [Fintype ι]

private structure BoxModule (ι : Type) [Fintype ι] where
  X : TopCat.{0}
  O : Sheaf (Opens.grothendieckTopology (X : Type)) CommRingCat.{0}
  e : X → ι → ℂ
  coords : AnalyticSectionCoordinates O e
  M : SheafOfModules.{0} (LocallyFreeRank.toRingSheaf X O)
  coherent : IsCoherent M
  coherentRing : IsCoherent (SheafOfModules.unit (LocallyFreeRank.toRingSheaf X O))
  resolution : InjectiveResolution ((analyticModuleToComplexSheaf coords).obj M)

namespace BoxModule

variable (σ : BoxModule ι)

private abbrev rings := LocallyFreeRank.toRingSheaf σ.X σ.O

private instance : IsCoherent σ.M := σ.coherent

private instance : IsCoherent (SheafOfModules.unit σ.rings) := σ.coherentRing

private instance : MetrizableSpace σ.X := σ.coords.isOpenEmbedding.isEmbedding.metrizableSpace

private abbrev realChart := (complexRealCoordinates ι) ∘ σ.e

private theorem isEmbedding_realChart : IsEmbedding σ.realChart :=
  (complexRealCoordinates ι).isEmbedding.comp σ.coords.isOpenEmbedding.isEmbedding

private def relationModule (G : Opens σ.X) {m : Type} [Fintype m]
    (u : m → ToType (σ.M.val.obj (op G))) : BoxModule ι where
  X := TopCat.of G
  O := G.sheafRestrict.obj σ.O
  e x := σ.e x
  coords := σ.coords.restrict G
  M := (G.sheafOfModulesEquivOver σ.rings).functor.obj (kernel (freeToOver σ.M u))
  coherent := isCoherent_open_free_kernel σ.rings σ.M G (freeToOver σ.M u)
  coherentRing := isCoherent_openRestriction σ.rings (SheafOfModules.unit σ.rings) G
  resolution := injectiveResolution _

private theorem exists_coefficients_near_face {B : Set ((ι ⊕ ι) → ℝ)}
    (hB : B ⊆ range σ.realChart)
    (hface : ∀ τ : BoxModule ι, B ⊆ range τ.realChart →
      CohomologyVanishesNear τ.resolution 1 (τ.realChart ⁻¹' B))
    {G W : Opens σ.X} (hWG : W ≤ G) (hBW : σ.realChart ⁻¹' B ⊆ (W : Set σ.X))
    {m : Type} [Fintype m] (u : m → ToType (σ.M.val.obj (op G)))
    [Epi (freeToOver σ.M u)] (s : ToType (σ.M.val.obj (op W))) :
    ∃ (V : Opens σ.X) (hVW : V ≤ W), σ.realChart ⁻¹' B ⊆ (V : Set σ.X) ∧
      ∃ c : m → ToType (σ.rings.obj.obj (op V)),
        res σ.M (homOfLE hVW) s = ∑ j, c j • res σ.M (homOfLE (hVW.trans hWG)) (u j) := by
  let τ := σ.relationModule G u
  have hτ : B ⊆ range τ.realChart := by
    intro z hz
    obtain ⟨x, rfl⟩ := hB hz
    exact ⟨⟨x, hWG (hBW hz)⟩, rfl⟩
  exact exists_freeToOver_coefficients_of_vanishesNear σ.coords σ.M hWG u hBW
    τ.resolution (hface τ hτ) s

local instance (D : Opens σ.X) :
    Module (σ.O.obj.obj (op D)) (ToType (σ.M.val.obj (op D))) :=
  inferInstanceAs (Module (ToType (σ.rings.obj.obj (op D))) (ToType (σ.M.val.obj (op D))))

private theorem exists_family_coefficients_near_face {B : Set ((ι ⊕ ι) → ℝ)}
    (hB : B ⊆ range σ.realChart)
    (hface : ∀ τ : BoxModule ι, B ⊆ range τ.realChart →
      CohomologyVanishesNear τ.resolution 1 (τ.realChart ⁻¹' B))
    {G W : Opens σ.X} (hWG : W ≤ G) (hBW : σ.realChart ⁻¹' B ⊆ (W : Set σ.X))
    {m n : Type} [Fintype m] [Fintype n] (u : m → ToType (σ.M.val.obj (op G)))
    [Epi (freeToOver σ.M u)] (s : n → ToType (σ.M.val.obj (op W))) :
    ∃ (D : Opens σ.X) (hDW : D ≤ W), σ.realChart ⁻¹' B ⊆ (D : Set σ.X) ∧
      ∃ A : Matrix m n (σ.O.obj.obj (op D)),
        moduleRowMul (fun j => res σ.M (homOfLE (hDW.trans hWG)) (u j)) A =
          fun k => res σ.M (homOfLE hDW) (s k) := by
  classical
  choose V hVW hBV c hc using fun k => σ.exists_coefficients_near_face hB hface hWG hBW u (s k)
  let D : Opens σ.X := W ⊓ ⟨⋂ k, (V k : Set σ.X), isOpen_iInter_of_finite fun k => (V k).isOpen⟩
  have hDW : D ≤ W := inf_le_left
  have hDV (k : n) : D ≤ V k := fun _ hx => mem_iInter.mp hx.2 k
  refine ⟨D, hDW, fun _ hx => ⟨hBW hx, mem_iInter.mpr fun k => hBV k hx⟩,
    fun j k => resR σ.rings (homOfLE (hDV k)) (c k j), funext fun k => ?_⟩
  have h := congrArg (res σ.M (homOfLE (hDV k))) (hc k)
  simp only [res_sum_smul, res_res, homOfLE_comp] at h
  exact h.symm

variable [DecidableEq ι]

private theorem preimage_complexBoxSlice {a b : (ι ⊕ ι) → ℝ} {i : ι ⊕ ι} {l r : ℝ}
    (hal : a i ≤ l) (hrb : r ≤ b i) :
    σ.e ⁻¹' complexBoxSlice a b i l r =
      σ.realChart ⁻¹' Icc a b ∩ (fun x => σ.realChart x i) ⁻¹' Icc l r :=
  (preimage_box_slice σ.realChart hal hrb).symm

private theorem face_subset_range {a b : (ι ⊕ ι) → ℝ} (hbox : Icc a b ⊆ range σ.realChart)
    {i : ι ⊕ ι} {t : ℝ} (hat : a i ≤ t) (htb : t ≤ b i) :
    Icc (Function.update a i t) (Function.update b i t) ⊆ range σ.realChart := by
  intro z hz
  have hz' : z ∈ id ⁻¹' Icc (Function.update a i t) (Function.update b i t) := hz
  rw [← preimage_box_slice id hat htb] at hz'
  exact hbox hz'.1

private theorem preimage_face_subset_slices {a b : (ι ⊕ ι) → ℝ} {i : ι ⊕ ι} {l t r : ℝ}
    (hal : a i ≤ l) (hlt : l ≤ t) (htr : t ≤ r) (hrb : r ≤ b i) :
    σ.realChart ⁻¹' Icc (Function.update a i t) (Function.update b i t) ⊆
      (σ.e ⁻¹' complexBoxSlice a b i l t) ∩ (σ.e ⁻¹' complexBoxSlice a b i t r) := by
  rw [← preimage_box_slice σ.realChart (hal.trans hlt) (htr.trans hrb),
    σ.preimage_complexBoxSlice hal (htr.trans hrb),
    σ.preimage_complexBoxSlice (hal.trans hlt) hrb]
  exact fun _ hx => ⟨⟨hx.1, hlt.trans hx.2.1, hx.2.2⟩, ⟨hx.1, hx.2.1, hx.2.2.trans htr⟩⟩

omit [DecidableEq ι] in
private theorem complexBoxSlice_subset_image {B : Set ((ι ⊕ ι) → ℝ)} {W : Opens σ.X}
    (hB : B ⊆ range σ.realChart) (hBW : σ.realChart ⁻¹' B ⊆ (W : Set σ.X)) :
    complexRealCoordinates ι ⁻¹' B ⊆ σ.e '' (W : Set σ.X) := by
  intro z hz
  obtain ⟨x, hx⟩ := hB hz
  have hxB : σ.realChart x ∈ B := hx.symm ▸ hz
  exact ⟨x, hBW hxB, (complexRealCoordinates ι).injective hx⟩

private theorem glue_finiteGeneratorsNear_slices {a b : (ι ⊕ ι) → ℝ}
    (hab : a ≤ b) (hbox : Icc a b ⊆ range σ.realChart) (i : ι ⊕ ι)
    {l t r : ℝ} (hal : a i ≤ l) (hlt : l ≤ t) (htr : t ≤ r) (hrb : r ≤ b i)
    (hface : ∀ τ : BoxModule ι,
      let B := Icc (Function.update a i t) (Function.update b i t)
      B ⊆ range τ.realChart → CohomologyVanishesNear τ.resolution 1 (τ.realChart ⁻¹' B))
    (hleft : HasFiniteGeneratorsNear σ.M (σ.e ⁻¹' complexBoxSlice a b i l t))
    (hright : HasFiniteGeneratorsNear σ.M (σ.e ⁻¹' complexBoxSlice a b i t r)) :
    HasFiniteGeneratorsNear σ.M (σ.e ⁻¹' complexBoxSlice a b i l r) := by
  classical
  obtain ⟨U, hU, m, _, u, _⟩ := hleft
  obtain ⟨V, hV, n, _, v, _⟩ := hright
  let W := U ⊓ V
  have hWU : W ≤ U := inf_le_left
  have hWV : W ≤ V := inf_le_right
  have hB := σ.face_subset_range hbox (hal.trans hlt) (htr.trans hrb)
  have hBW : σ.realChart ⁻¹' Icc (Function.update a i t) (Function.update b i t) ⊆
      (W : Set σ.X) :=
    (σ.preimage_face_subset_slices hal hlt htr hrb).trans (inter_subset_inter hU hV)
  obtain ⟨D, hDW, hBD, A, hA⟩ := σ.exists_family_coefficients_near_face hB hface hWU hBW u
    (fun j => res σ.M (homOfLE hWV) (v j))
  obtain ⟨E, hEW, hBE, C, hC⟩ := σ.exists_family_coefficients_near_face hB hface hWV hBW v
    (fun j => res σ.M (homOfLE hWU) (u j))
  let O := D ⊓ E
  have hOD : O ≤ D := inf_le_left
  have hOE : O ≤ E := inf_le_right
  have hOU : O ≤ U := hOD.trans (hDW.trans hWU)
  have hOV : O ≤ V := hOE.trans (hEW.trans hWV)
  have hBO : complexBoxSlice a b i t t ⊆ σ.e '' (O : Set σ.X) :=
    σ.complexBoxSlice_subset_image hB (fun _ hx => ⟨hBD hx, hBE hx⟩)
  have h := hasFiniteGeneratorsNear_of_box_relations σ.M σ.coords hab i hU hV hBO
    hOU hOV u v (A.map (σ.O.obj.map (homOfLE hOD).op)) (C.map (σ.O.obj.map (homOfLE hOE).op))
    (funext fun j => by
      have hj := congrArg (res σ.M (homOfLE hOD)) (congrFun hA j)
      have hres := congrFun (res_moduleRowMul σ.M (homOfLE hOD)
        (fun k => res σ.M (homOfLE (hDW.trans hWU)) (u k)) A) j
      simp only [res_res, homOfLE_comp] at hres hj
      exact hres.symm.trans hj)
    (funext fun j => by
      have hj := congrArg (res σ.M (homOfLE hOE)) (congrFun hC j)
      have hres := congrFun (res_moduleRowMul σ.M (homOfLE hOE)
        (fun k => res σ.M (homOfLE (hEW.trans hWV)) (v k)) C) j
      simp only [res_res, homOfLE_comp] at hres hj
      exact hres.symm.trans hj)
  rw [σ.preimage_complexBoxSlice hal (htr.trans hrb),
    σ.preimage_complexBoxSlice (hal.trans hlt) hrb, ← inter_union_distrib_left, ← preimage_union,
    Icc_union_Icc_eq_Icc hlt htr, ← σ.preimage_complexBoxSlice hal hrb] at h
  exact h

private theorem cohomologySplitsNear_slices {a b : (ι ⊕ ι) → ℝ}
    (hab : a ≤ b) (hbox : Icc a b ⊆ range σ.realChart) (i : ι ⊕ ι)
    (hg : HasFiniteGeneratorsNear σ.M (σ.realChart ⁻¹' Icc a b))
    {l t r : ℝ} (hal : a i ≤ l) (hlt : l ≤ t) (htr : t ≤ r) (hrb : r ≤ b i)
    (hface : ∀ τ : BoxModule ι,
      let B := Icc (Function.update a i t) (Function.update b i t)
      B ⊆ range τ.realChart → CohomologyVanishesNear τ.resolution 1 (τ.realChart ⁻¹' B)) :
    CohomologySplitsNear σ.resolution 0 (σ.e ⁻¹' complexBoxSlice a b i l t)
      (σ.e ⁻¹' complexBoxSlice a b i t r) := by
  classical
  obtain ⟨G, hG, m, _, u, _⟩ := hg
  have hleft : σ.e ⁻¹' complexBoxSlice a b i l t ⊆ (G : Set σ.X) := by
    rw [σ.preimage_complexBoxSlice hal (htr.trans hrb)]
    exact inter_subset_left.trans hG
  have hright : σ.e ⁻¹' complexBoxSlice a b i t r ⊆ (G : Set σ.X) := by
    rw [σ.preimage_complexBoxSlice (hal.trans hlt) hrb]
    exact inter_subset_left.trans hG
  apply cohomologySplitsNear_zero_of_sections
  intro A B hA hB s
  change ToType (σ.M.val.obj (op (A ⊓ B))) at s
  let W := (A ⊓ B) ⊓ G
  have hWAB : W ≤ A ⊓ B := inf_le_left
  have hWG : W ≤ G := inf_le_right
  have hfaceRange := σ.face_subset_range hbox (hal.trans hlt) (htr.trans hrb)
  have hBW : σ.realChart ⁻¹' Icc (Function.update a i t) (Function.update b i t) ⊆
      (W : Set σ.X) := fun _ hx =>
    let h := σ.preimage_face_subset_slices hal hlt htr hrb hx
    ⟨⟨hA h.1, hB h.2⟩, hleft h.1⟩
  obtain ⟨D, hDW, hBD, c, hc⟩ :=
    σ.exists_coefficients_near_face hfaceRange hface hWG hBW (W := W) u
      (res σ.M (homOfLE hWAB) s)
  have hDG : D ≤ G := hDW.trans hWG
  have hfaceD : complexBoxSlice a b i t t ⊆ σ.e '' (D : Set σ.X) :=
    σ.complexBoxSlice_subset_image hfaceRange hBD
  obtain ⟨U, V, hU, hV, hUVD, x, y, hxy⟩ :=
    exists_sections_sub_of_box_combination σ.M σ.coords hab i hleft hright hfaceD hDG u
      (res σ.M (homOfLE hDW) (res σ.M (homOfLE hWAB) s)) c hc
  let A' := A ⊓ U
  let B' := B ⊓ V
  have hA'A : A' ≤ A := inf_le_left
  have hB'B : B' ≤ B := inf_le_left
  have hA'U : A' ≤ U := inf_le_right
  have hB'V : B' ≤ V := inf_le_right
  have hUV : A' ⊓ B' ≤ U ⊓ V := inf_le_inf hA'U hB'V
  refine ⟨A', B', hA'A, hB'B, fun _ hx => ⟨hA hx, hU hx⟩, fun _ hx => ⟨hB hx, hV hx⟩,
    res σ.M (homOfLE hA'U) x, res σ.M (homOfLE hB'V) y, ?_⟩
  change res σ.M (homOfLE (inf_le_inf hA'A hB'B)) s =
    res σ.M (homOfLE inf_le_left : A' ⊓ B' ⟶ A') (res σ.M (homOfLE hA'U) x) -
      res σ.M (homOfLE inf_le_right : A' ⊓ B' ⟶ B') (res σ.M (homOfLE hB'V) y)
  have hsub (p q : ToType (σ.M.val.obj (op (U ⊓ V)))) :
      res σ.M (homOfLE hUV) (p - q) =
        res σ.M (homOfLE hUV) p - res σ.M (homOfLE hUV) q :=
    map_sub (σ.M.val.map (homOfLE hUV).op).hom p q
  have h := congrArg (res σ.M (homOfLE hUV)) hxy
  simp only [hsub, res_res, homOfLE_comp] at h
  simp only [res_res, homOfLE_comp]
  exact h.symm

end BoxModule

/-- A coherent analytic module admits a finite generating row near a compact
coordinate box and has zero positive-degree cohomology on that box, in the
sense of shrinking neighborhoods. -/
theorem finiteGeneratorsNear_and_cohomologyVanishesNear_complexBox [DecidableEq ι]
    {X : TopCat.{0}} {O : Sheaf (Opens.grothendieckTopology (X : Type)) CommRingCat.{0}}
    {e : X → ι → ℂ} (C : AnalyticSectionCoordinates O e)
    (M : SheafOfModules.{0} (LocallyFreeRank.toRingSheaf X O))
    [IsCoherent M] [IsCoherent (SheafOfModules.unit (LocallyFreeRank.toRingSheaf X O))]
    (I : InjectiveResolution ((analyticModuleToComplexSheaf C).obj M))
    {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (hbox : Icc a b ⊆ range ((complexRealCoordinates ι) ∘ e)) :
    HasFiniteGeneratorsNear M (((complexRealCoordinates ι) ∘ e) ⁻¹' Icc a b) ∧
      ∀ q : ℕ, CohomologyVanishesNear I (q + 1) (((complexRealCoordinates ι) ∘ e) ⁻¹' Icc a b) := by
  let σ : BoxModule ι := ⟨X, O, e, C, M, inferInstance, inferInstance, I⟩
  refine neighborhoodProperty_and_vanishing_on_boxes BoxModule.resolution BoxModule.realChart
    BoxModule.isEmbedding_realChart (fun τ => HasFiniteGeneratorsNear τ.M) ?_ ?_ ?_ ?_ σ hab hbox
  · intro τ x
    exact hasFiniteGeneratorsNear_singleton τ.M x
  · intro τ K hK
    exact hK.exists_open τ.M
  · intro τ a b hab hbox i
    dsimp only
    intro l t r hal hlt htr hrb hface hleft hright
    rw [← τ.preimage_complexBoxSlice hal (htr.trans hrb)] at hleft
    rw [← τ.preimage_complexBoxSlice (hal.trans hlt) hrb] at hright
    rw [← τ.preimage_complexBoxSlice hal hrb]
    exact τ.glue_finiteGeneratorsNear_slices hab hbox i hal hlt htr hrb hface hleft hright
  · intro τ a b hab hbox i
    dsimp only
    intro hg l t r hal hlt htr hrb hface
    rw [← τ.preimage_complexBoxSlice hal (htr.trans hrb), ← τ.preimage_complexBoxSlice (hal.trans hlt) hrb]
    exact τ.cohomologySplitsNear_slices hab hbox i hg hal hlt htr hrb hface

end Langlands.Cohomology
