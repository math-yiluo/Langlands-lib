import Langlands.Cohomology.ArtinComparison.CoherenceFromRowRelations
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Transport of local relations through charts -/

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : TopCat.{0}} (e : OpenPartialHomeomorph X Y)

/-- Open subsets of a chart source and target corresponding through the chart. -/
structure CorrespondingOpens (U : Opens X) (V : Opens Y) : Prop where
  source : (U : Set X) ⊆ e.source
  target : (V : Set Y) ⊆ e.target
  mapsTo : MapsTo e U V
  symmMapsTo : MapsTo e.symm V U

namespace CorrespondingOpens

variable {e}

/-- The chart carries an open in its source to an open. -/
def image (U : Opens X) (hU : (U : Set X) ⊆ e.source) : Opens Y :=
  ⟨e '' U, e.isOpen_image_of_subset_source U.isOpen hU⟩

theorem image_pair (U : Opens X) (hU : (U : Set X) ⊆ e.source) :
    CorrespondingOpens e U (image U hU) where
  source := hU
  target := by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hU hx)
  mapsTo := fun x hx => ⟨x, hx, rfl⟩
  symmMapsTo := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [e.left_inv (hU hx)]

theorem symm {U : Opens X} {V : Opens Y} (p : CorrespondingOpens e U V) :
    CorrespondingOpens e.symm V U :=
  ⟨p.target, p.source, p.symmMapsTo, p.mapsTo⟩

theorem le_source {U U' : Opens X} {V V' : Opens Y} (p : CorrespondingOpens e U V)
    (p' : CorrespondingOpens e U' V') (h : V ≤ V') : U ≤ U' := by
  intro x hx
  have h' := p'.symmMapsTo (h (p.mapsTo hx))
  rwa [e.left_inv (p.source hx)] at h'

theorem le_target {U U' : Opens X} {V V' : Opens Y} (p : CorrespondingOpens e U V)
    (p' : CorrespondingOpens e U' V') (h : U ≤ U') : V ≤ V' :=
  p.symm.le_source p'.symm h

end CorrespondingOpens

/-- Section ring equivalences on corresponding opens that commute with restrictions. -/
structure ChartSectionEquiv (O : X.Sheaf CommRingCat) (A : Y.Sheaf CommRingCat) where
  equiv {U : Opens X} {V : Opens Y} (p : CorrespondingOpens e U V) :
    O.presheaf.obj (op U) ≃+* A.presheaf.obj (op V)
  map_res {U U' : Opens X} {V V' : Opens Y} (p : CorrespondingOpens e U V)
    (p' : CorrespondingOpens e U' V') (i : U' ⟶ U) (j : V' ⟶ V) (s : O.presheaf.obj (op U)) :
    equiv p' (O.presheaf.map i.op s) = A.presheaf.map j.op (equiv p s)

private theorem restrict_comp {O : X.Sheaf CommRingCat} {U V W : Opens X}
    (i : V ⟶ U) (j : W ⟶ V) (s : O.presheaf.obj (op U)) :
    O.presheaf.map (j ≫ i).op s = O.presheaf.map j.op (O.presheaf.map i.op s) := by
  rw [op_comp, Functor.map_comp, CommRingCat.comp_apply]

/-- Local generation of row relations transports through charts with compatible section rings. -/
theorem hasLocallyGeneratedRowRelations_of_charts (O : X.Sheaf CommRingCat)
    (h : ∀ x : X, ∃ (Y : TopCat.{0}) (e : OpenPartialHomeomorph X Y)
      (A : Y.Sheaf CommRingCat), x ∈ e.source ∧ HasLocallyGeneratedRowRelations A ∧
        Nonempty (ChartSectionEquiv e O A)) :
    HasLocallyGeneratedRowRelations O := by
  intro U I _ f x
  obtain ⟨Y, e, A, hx, hA, ⟨σ⟩⟩ := h x.1
  let U₀ := U ⊓ (⟨e.source, e.open_source⟩ : Opens X)
  have hU₀ : (U₀ : Set X) ⊆ e.source := inf_le_right
  let i₀ : U₀ ⟶ U := homOfLE inf_le_left
  let V₀ := CorrespondingOpens.image U₀ hU₀
  have p₀ : CorrespondingOpens e U₀ V₀ := CorrespondingOpens.image_pair U₀ hU₀
  let f₀ (j : I) := O.presheaf.map i₀.op (f j)
  let f' (j : I) := σ.equiv p₀ (f₀ j)
  obtain ⟨V₁, j₁, hx₁, k, r', hr', hgen⟩ :=
    hA V₀ I f' ⟨e x.1, p₀.mapsTo (show x.1 ∈ U₀ from ⟨x.2, hx⟩)⟩
  have hV₁ : (V₁ : Set Y) ⊆ e.target := fun _ hy => p₀.target (j₁.le hy)
  let U₁ := CorrespondingOpens.image (e := e.symm) V₁ hV₁
  have p₁ : CorrespondingOpens e U₁ V₁ :=
    (CorrespondingOpens.image_pair (e := e.symm) V₁ hV₁).symm
  let i₁ : U₁ ⟶ U₀ := homOfLE (p₁.le_source p₀ j₁.le)
  let r (l : Fin k) (j : I) := (σ.equiv p₁).symm (r' l j)
  have hr l j : σ.equiv p₁ (r l j) = r' l j := (σ.equiv p₁).apply_symm_apply _
  have hxU₁ : x.1 ∈ U₁ := by
    have hx' := p₁.symmMapsTo hx₁
    rwa [e.left_inv hx] at hx'
  refine ⟨U₁, i₁ ≫ i₀, hxU₁, k, r, ?_, ?_⟩
  · intro l
    have hrow j : σ.equiv p₁ (O.presheaf.map (i₁ ≫ i₀).op (f j)) =
        A.presheaf.map j₁.op (f' j) := by
      rw [restrict_comp]
      exact σ.map_res p₀ p₁ i₁ j₁ (f₀ j)
    apply (σ.equiv p₁).injective
    simpa only [map_sum, map_mul, map_zero, hrow, hr] using hr' l
  · intro W a t ht y
    have hW : (W : Set X) ⊆ e.source := fun _ hw => p₁.source (a.le hw)
    let Z := CorrespondingOpens.image W hW
    have pW : CorrespondingOpens e W Z := CorrespondingOpens.image_pair W hW
    let a' : Z ⟶ V₁ := homOfLE (pW.le_target p₁ a.le)
    let t' (j : I) := σ.equiv pW (t j)
    have hrow j : σ.equiv pW (O.presheaf.map (a ≫ (i₁ ≫ i₀)).op (f j)) =
        A.presheaf.map (a' ≫ j₁).op (f' j) := by
      rw [← Category.assoc, restrict_comp]
      exact σ.map_res p₀ pW (a ≫ i₁) (a' ≫ j₁) (f₀ j)
    have ht' : ∑ j, A.presheaf.map (a' ≫ j₁).op (f' j) * t' j = 0 := by
      simpa only [map_sum, map_mul, map_zero, hrow] using congrArg (σ.equiv pW) ht
    obtain ⟨L, b', hyL, s', hs'⟩ := hgen Z a' t' ht' ⟨e y.1, pW.mapsTo y.2⟩
    have hL : (L : Set Y) ⊆ e.target := fun _ hz => pW.target (b'.le hz)
    let T := CorrespondingOpens.image (e := e.symm) L hL
    have pT : CorrespondingOpens e T L :=
      (CorrespondingOpens.image_pair (e := e.symm) L hL).symm
    let b : T ⟶ W := homOfLE (pT.le_source pW b'.le)
    let s (l : Fin k) := (σ.equiv pT).symm (s' l)
    have hs l : σ.equiv pT (s l) = s' l := (σ.equiv pT).apply_symm_apply _
    have hyT : y.1 ∈ T := by
      have hy' := pT.symmMapsTo hyL
      rwa [e.left_inv (hW y.2)] at hy'
    refine ⟨T, b, hyT, s, fun j => (σ.equiv pT).injective ?_⟩
    have hrs l :
        σ.equiv pT (O.presheaf.map (b ≫ a).op (r l j)) =
          A.presheaf.map (b' ≫ a').op (r' l j) := by
      rw [σ.map_res p₁ pT (b ≫ a) (b' ≫ a'), hr]
    rw [σ.map_res pW pT b b', map_sum]
    simpa only [map_mul, hs, hrs] using hs' j

end Langlands.Cohomology.ArtinComparison
