import Langlands.Endoscopy.Weighted.RootFamilyGeometry
import Langlands.Endoscopy.Weighted.NonstandardCentralizersProof
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Langlands.Endoscopy.Weighted.TorusLeviChartProof
import Langlands.Endoscopy.Weighted.RelativeLeviRootsProof
import Langlands.Endoscopy.Weighted.EllipticLiftFinitenessProof

/-! # Centre directions and finite parameters of the two root families -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace EllipticRootFamily

omit [Finite Γ] in
/-- In an ordinary row there is no extra fixed-point condition from the twist. -/
private theorem ordinary_centers {Y : EndoscopicLifts (DualTorus B)}
    {P : PlacedInduction B Γ Y} (o : P.Ordinary) :
    Y.fixedM = P.M.onTorusData.fixed ∧ Y.fixedG = P.G.onTorusData.fixed := by
  have h : twistFixed B P.θ = ⊤ := by
    rw [o.twist]
    apply top_unique
    intro t _
    change dualAction B 1 t = t
    rw [map_one]
    rfl
  rw [P.fixM, P.fixG, h, inf_top_eq, inf_top_eq]
  exact ⟨rfl, rfl⟩

private theorem ordinary_levis (hc : TorusLeviChartStatement B Γ E)
    {Y : EndoscopicLifts (DualTorus B)} {P : PlacedInduction B Γ Y} (o : P.Ordinary)
    (c : TorusLeviChart P.M.onTorusData P.G.onTorusData)
    (c' : ∀ p, TorusLeviChart P.M'.onTorusData (P.Gs p).onTorusData) :
    Y.StandardLevis := by
  constructor
  · rw [(ordinary_centers o).1, (ordinary_centers o).2]
    exact (hc _ _ c).1
  · intro p
    rw [P.fixM', P.fixGs]
    exact (hc _ _ (c' p)).1

/-- A chart cuts the base directions by the given representatives of the coroots. -/
private theorem chart_cut (hc : TorusLeviChartStatement K Γ E)
    {M H : TorusPlacedDual K Γ} (c : TorusLeviChart M H) (Φ : Set K.Y)
    (hΦ : H.placement.characters '' Φ = Set.range H.datum.datum.coroot) :
    torusDirections K H.fixed = cutByCoroots K LinearMap.id (torusDirections K M.fixed) Φ := by
  obtain ⟨pair, eq, _⟩ := hc M H c
  rw [eq Φ hΦ, torusDirections_inf_closure _ _ (leviCenterProduct K _ _ pair).1]

variable {S : EllipticRootBase D K B Γ E} (F : EllipticRootFamily S)

omit [Finite Γ] in
private theorem base_image (S : EllipticRootBase D K B Γ E) :
    S.aR.map S.h.toLinearMap = torusDirections D S.Mε.fixed :=
  Submodule.map_comap_eq_of_surjective S.h.surjective _

omit [Finite Γ] in
private theorem map_barred (S : EllipticRootBase D K B Γ E) (U : Submodule ℝ E) :
    U.map S.a = ((U.map S.h.toLinearMap).map (restrictDirections (D := D) (B := K) S.i)).map
      (restrictDirections (D := K) (B := B) S.j) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

omit [Finite Γ] in
private theorem barred_base (L : S.Bar) :
    S.aR.map S.a = torusDirections B (F.bar L).Y.fixedM := by
  rw [map_barred, base_image, S.restrictR, (F.bar L).restrictR]

/-- Before the adjoint projection use the pullback of the barred coroots along `j`. -/
private theorem barred_pre (hc : TorusLeviChartStatement K Γ E) (L : S.Bar) :
    (L.space.map S.h.toLinearMap).map (restrictDirections (D := D) (B := K) S.i) =
      torusDirections K (F.bar L).G.fixed := by
  let b := (restrictDirections (D := D) (B := K) S.i).comp S.h.toLinearMap
  have hcut : L.space = cutByCoroots K b S.aR (S.j '' (B.datum.coroot '' L.roots)) := by
    ext x
    rw [RelativeLeviRoots.space, mem_cutByCoroots, mem_cutByCoroots]
    simp only [Set.forall_mem_image]
    rfl
  rw [chart_cut hc (F.bar L).chart _ (F.bar L).roots, hcut, ← Submodule.map_comp,
    map_cutByCoroots, Submodule.map_comp, base_image, S.restrictR]

private theorem barred_restrict (hc : TorusLeviChartStatement B Γ E)
    (hk : TorusLeviChartStatement K Γ E) (L : S.Bar) :
    (torusDirections K (F.bar L).G.fixed).map (restrictDirections (D := K) (B := B) S.j) =
      torusDirections B (F.bar L).Y.fixedG := by
  rw [← barred_pre F hk L, ← map_barred, RelativeLeviRoots.space, map_cutByCoroots,
    barred_base F L, (ordinary_centers (F.bar L).ordinary).1,
    (ordinary_centers (F.bar L).ordinary).2]
  exact (chart_cut hc (F.bar L).original _ (F.bar L).originalRoots).symm

private theorem epsilon_images (hc : TorusLeviChartStatement D Γ E) (q : S.Lift) (l : S.Eps q) :
    S.aR.map S.r = torusDirections S.Mε.datum
      (LocalDuality.pinnedFixedCentre S.Mε.datum S.Mε.action) ∧
    l.space.map S.h.toLinearMap = torusDirections D (F.eps q l).G.fixed := by
  have h := (hc _ _ (F.eps q l).chart).2.2 S.h.toLinearMap S.r S.aR
    (base_image S) S.coordinates
  rw [(F.eps q l).roots] at h
  exact h

private theorem realize_geometry (hd : TorusLeviChartStatement D Γ E)
    (hk : TorusLeviChartStatement K Γ E) (hb : TorusLeviChartStatement B Γ E) : F.Geometry where
  kernel := (leviCenterProduct D _ _ S.levis.original).1
  pre L := (hk _ _ (F.bar L).chart).1
  ad L := ordinary_levis hb (F.bar L).ordinary (F.bar L).original (F.bar L).induced
  epsilon q l := (hd _ _ (F.eps q l).chart).1
  ambient := Submodule.map_comap_eq_of_surjective S.h.surjective _
  levi := Submodule.map_comap_eq_of_surjective S.h.surjective _
  induced _ := Submodule.map_comap_eq_of_surjective S.h.surjective _
  base := base_image S
  eps q l := (epsilon_images F hd q l).2
  bar := barred_pre F hk
  restrictL := barred_restrict F hb hk

variable [FiniteDimensional ℝ E]

/-- The first ellipticity test already bounds the common set. -/
private theorem finite_parameters {Λ : Type}
    (X : EllipticDiagram.{0,0,u,0,0} (DualTorus D) (DualTorus B) E Λ)
    (levis : Finite Λ) (eps : ∀ q, Finite (X.Epsilon q)) (tw : Finite X.twisted.inducedElliptic)
    (bar : ∀ L, Finite (X.barred L).inducedElliptic) :
    Finite X.I ∧ Finite X.J ∧ Finite X.Common := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  let f : X.Common → X.twisted.inducedElliptic × Λ := fun x =>
    (⟨x.val.1, x.property.1⟩, x.val.2)
  apply Finite.of_injective f
  intro x y h
  exact Subtype.ext (congrArg (fun z => (z.1.val, z.2)) h)

private theorem realize_indices (hd : TorusLeviChartStatement D Γ E)
    (g : F.Geometry) : F.Indices := by
  have b := relativeLeviRoots B B.I E S.a B.datum.coroot S.aR
  have e := fun q => relativeLeviRoots S.Mε.datum (S.diagram q).A.I E S.r (S.first q) S.aR
  have levis : Finite S.Bar := b.1
  have epsilon : ∀ q, Finite (S.Eps q) := fun q => (e q).1
  have twisted : Finite S.X.inducedElliptic :=
    (ellipticLiftFiniteness D Γ S.X S.P S.levis (.inl S.twisted) S.equations).2
  have barred : ∀ L, Finite (F.bar L).Y.inducedElliptic := fun L =>
    (ellipticLiftFiniteness B Γ _ (F.bar L).P (g.ad L)
      (.inr (F.bar L).ordinary) (F.bar L).equations).2
  obtain ⟨hI, hJ, hCommon⟩ := finite_parameters F.diagram levis epsilon twisted barred
  refine ⟨?_, ?_, levis, epsilon, twisted, barred, hI, hJ, hCommon⟩
  · intro L
    exact b.2.2.2.2 _ (leviCenterProduct B _ _ (g.ad L).original).1 (barred_base F L)
  · intro q
    let l : S.Eps q := .centralizer _ _ _ _ ⊥
    exact (e q).2.2.2.2 _ ⟨_, pinnedFixedCentre_eq_latticeAnnihilator _ _⟩
      (epsilon_images F hd q l).1

end EllipticRootFamily

open EllipticRootFamily in
/-- The two complete elliptic families realize the required centre spaces and finite indices. -/
theorem rootFamilyGeometry (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    RootFamilyGeometryStatement D K B Γ E := by
  intro S F
  have hd := torusLeviChart D Γ E
  have g := realize_geometry F hd (torusLeviChart K Γ E) (torusLeviChart B Γ E)
  exact ⟨g, realize_indices F hd g⟩

end Langlands.Endoscopy.Weighted
