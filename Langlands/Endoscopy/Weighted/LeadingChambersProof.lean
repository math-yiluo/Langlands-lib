import Langlands.Endoscopy.Weighted.LeadingChambersRealization
import Langlands.Endoscopy.Weighted.LeadingChambersEmbeddingProof

/-! # Common rational chambers of an aligned leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.ChamberEmbedding

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie RealInnerProductSpace

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T U q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
  {Y : Inherited t S W v₀ e P} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G} {l : T ⊆ R}

variable (M : ChamberEmbedding t S u e)

local notation "ι" => (Function.Embedding.mk M.emb M.emb.injective)
local notation "rG" => (t.rootVectors e R)
local notation "rH" => (u.rootVectors e T)
local notation "bG" => (t.inside e S)
local notation "bH" => (u.inside e (S ∩ T))

variable {N : ℕ}

variable (h : H.Aligned l s g) (ht : t.Invariant e)

/-- The ambient relative height space uses the common kernel of all ambient roots. -/
def chamberIsometry : Y.M.ChamberIsometry t e Y.height R (M.chambers h ht) where
  isometry := (LinearIsometryEquiv.ofEq _ _
    (by rw [relativeSpace, t.centralSpace_rootVectors])).trans (t.relativeIso e S R)
  vertexMap_eq φ := by
    apply Subtype.ext
    let U := relativeSpace rG bG
    have he : U = bG ⊓ (t.inside e R)ᗮ := by
      unfold U relativeSpace
      rw [t.centralSpace_rootVectors]
    change ((U.orthogonalProjectionOnto (Y.coord φ : t.flat e ∅) : t.flat e ∅) : V) =
      (t.relative e S R).starProjection (((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm φ
        : t.flat e S) : V)
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · have hm := (le_of_eq he) (U.orthogonalProjectionOnto (Y.coord φ : t.flat e ∅)).property
      exact ((t.relativeIso e S R) ⟨_, hm⟩).property
    · intro w hw
      have hw' : (⟨w, t.flat_anti e (Set.empty_subset S) hw.1⟩ : t.flat e ∅) ∈ U := by
        rw [he]
        exact ((t.relativeIso e S R).symm ⟨w, hw⟩).property
      exact U.sub_starProjection_mem_orthogonal (Y.coord φ : t.flat e ∅) _ hw'

/-- For a chosen face use one incident chamber and its partner to compute the two heights. -/
theorem nonempty_pair (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v₀) (hu : u.Invariant e) (hw : u.Position w₀)
    (Q : Finset (t.flat e ∅)) (hQ : Q ∈ faces rG bG) :
    Nonempty (M.fan.Pair H (M.chambers h ht) Q) := by
  obtain ⟨⟨J⟩, hJ⟩ := M.ambient_parabolic Y hN hX ht hv Q
  obtain ⟨⟨K⟩, hK⟩ := M.centralizer_parabolic H hN hX hu hw Q
  rw [M.posSet_point hQ] at hJ hK
  obtain ⟨A, ha, hb, hs, hm⟩ := h.exists_face_pair J K
  have hD := Y.faceData_chamberEquiv ht J
  have hD' := H.H.faceData_chamberEquiv hu K
  have hP := exists_parabolics_superset M.roots hQ
  let b := Y.chamberEquiv.symm ⟨hP.choose, hP.choose_spec.1⟩
  have hsub : Q ⊆ (Y.chamberEquiv b).val := by
    rw [show b = Y.chamberEquiv.symm ⟨hP.choose, hP.choose_spec.1⟩ from rfl,
      Equiv.apply_symm_apply]
    exact hP.choose_spec.2
  have hinc : SubgroupFunctor.range (Y.parabolics.chart b).p ≤ SubgroupFunctor.range J.Q.p :=
    (hD.chamber b).mpr (by rw [hJ]; exact hsub)
  have hinc' : SubgroupFunctor.range (H.H.parabolics.chart (M.partner H b)).p ≤
      SubgroupFunctor.range K.Q.p :=
    (hD'.chamber _).mpr (by rw [hK, M.partner_eq]; exact M.partnerRoots_mono hsub)
  refine ⟨⟨J, K, A, ha, hb, hP, ?_, ?_, hs, ?_, ?_⟩⟩
  · intro v
    rw [ha]
    exact J.height_eq_chamber_comp ht hD ⟨b, hinc⟩ v
  · intro v
    rw [hb]
    exact K.height_eq_chamber_comp hu hD' ⟨_, hinc'⟩ v
  · intro φ hφ
    have he := hD.levi
    rw [hJ] at he
    change (Y.coord φ : t.flat e ∅) ∈ (faceSpace rG bG Q)ᗮ
    rw [faceSpace_eq_inside t e J.contains he]
    exact J.coord_mem_orthogonal ht φ hφ
  · intro v' v
    obtain ⟨φ, hφ, he⟩ := M.fan.exists_lift h ht Q J K hm v' v
    exact ⟨φ, hφ, Subtype.ext he⟩

/-- All rational chart data over a single local field use the same embedded root lists. -/
def charts (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v₀) (hu : u.Invariant e) (hw : u.Position w₀) : M.fan.Charts H where
  C := M.chambers h ht
  ambient := rfl
  centralizer := rfl
  levi := rfl
  coord := Y.coord_eval_val
  isometry := M.chamberIsometry h ht
  hpos v := by
    have he : (M.chambers h ht).ambientHeight v = Y.chamberHeights Y.chamberEquiv v := by
      funext Q
      unfold CentralizerChambers.ambientHeight Inherited.chamberHeights
      by_cases hQ : Q ∈ parabolics rG bG
      · rw [dite_eq_left hQ, dite_eq_left hQ]
        rfl
      · rw [dite_eq_right hQ, dite_eq_right hQ]
    rw [he]
    exact Y.isPositiveOrthogonalSet_of_form_lt faceParabolicStatement hN hX ht hv
      Y.formLtAcrossWalls v
  face Q hQ := Classical.choice (M.nonempty_pair h ht hN hX hv hu hw Q hQ)
  Hc := M.heights H
  hunder := M.under h ht
  hH' v := M.positive_restricted h ht v (M.positive_heights H hN hX hu hw v)
  hH := M.positive_heights H hN hX hu hw
  J Q L _ := (M.exists_refinement H hN hX hu hw Q L).choose
  X Q L _ := (M.exists_refinement H hN hX hu hw Q L).choose_spec.choose
  hX v Q _ L _ := (M.exists_refinement H hN hX hu hw Q L).choose_spec.choose_spec v

end Langlands.Endoscopy.Weighted.Facet.ChamberEmbedding

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- A single embedding supplied over the first field suffices, since its image and the root
labels only depend on the shared transport data. -/
theorem leadingChambers_of_embedding (hE : LeviWeylEmbeddingStatement.{i,x,y,r,u,w}) :
    LeadingChambersStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ d N
    hN hX ht hv Y Y' Z hT o o' _ u w₀ H H' s g g' hu hw _ hs _ hts h h'
  obtain ⟨a, ha, hmaps, hr⟩ := hE hN hX ht hv hT o hu hw hs hts h
  have hR := rootSet_of_splitApartment splitApartmentStatement hN hX ht hv.1 Y
  have hU := rootSet_of_splitApartment splitApartmentStatement hN hX hu hw.1 H.H
  let M := ChamberEmbedding.ofWeyl hT.1 hs hts Y.sub ht hR hU ha hmaps hr
  exact ⟨M.fan, ⟨M.charts h ht hN hX hv.1 hu hw.1⟩, ⟨M.charts h' ht hN hX hv.1 hu hw.1⟩⟩

/-- The common chamber arrangement and its two rational chart realizations. -/
theorem leadingChambers : LeadingChambersStatement.{i,x,y,r,u,u',w} :=
  leadingChambers_of_embedding leviWeylEmbedding

end Langlands.Endoscopy.Weighted.Facet
