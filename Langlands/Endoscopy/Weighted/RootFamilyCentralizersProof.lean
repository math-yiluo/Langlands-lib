import Langlands.Endoscopy.Weighted.RootFamilyCentralizers
import Langlands.Endoscopy.Weighted.DiagramLeviTransferProof
import Langlands.Endoscopy.Weighted.NonstandardCentralizersProof
import Langlands.Endoscopy.Weighted.TorusLeviChartProof

/-! # Both centralizer operations for the complete elliptic families: proof

The four assertions of `RootFamilyCentralizersStatement` are proved in turn. The
retained second roots are compared with the induced roots of the barred rows, the
matched first roots with the retained second roots, the nonstandard centralizers are
assembled from the defining root sets, and `nonstandardCentralizers` supplies the
Levi spaces. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u

namespace RelativeLeviRoots
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {D : BasedDatum.{0,0,0}} {I : Type}
  {a : V →ₗ[ℝ] DualDirections D} {b : I → D.Y} {R : Submodule ℝ V}

/-- The space of a relative Levi lies in the base space. -/
theorem space_le (L : RelativeLeviRoots D a b R) : L.space ≤ R := fun _ hx => hx.1

/-- A relative Levi consists exactly of the roots vanishing on its space. -/
theorem roots_eq_zeroRoots (L : RelativeLeviRoots D a b R) :
    L.roots = zeroRoots D a b L.space := by
  obtain ⟨U, hU, hJ⟩ := L.property
  ext k
  constructor
  · intro hk x hx
    exact hx.2 (b k) ⟨k, hk, rfl⟩
  · intro hk
    change k ∈ L.val
    rw [hJ]
    intro u hu
    refine hk u (show u ∈ R ∧ ∀ y ∈ b '' L.roots, a u y = 0 from ⟨hU hu, ?_⟩)
    rintro y ⟨k', hk', rfl⟩
    have hk'' : k' ∈ L.val := hk'
    rw [hJ] at hk''
    exact hk'' u hu

/-- A relative Levi is determined by its space. -/
theorem space_injective :
    Function.Injective (fun L : RelativeLeviRoots D a b R => L.space) := by
  intro L L' h
  apply Subtype.ext
  change L.roots = L'.roots
  have h' : L.space = L'.space := h
  rw [roots_eq_zeroRoots L, roots_eq_zeroRoots L', h']

end RelativeLeviRoots

variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace EllipticRootBase
variable (S : EllipticRootBase D K B Γ E)

/-- On `aR`, the barred coordinate `a` is `r` composed with the quotient and the
projection of the diagram at any lift. -/
theorem a_apply_eq (q : S.Lift) {x : E} (hx : x ∈ S.aR) (y : B.Y) :
    S.a x y = S.r x ((S.diagram q).T.π ((S.diagram q).T.f y)) := by
  rw [S.quotient q, S.projection q]
  change S.h x ((S.i.comp S.j) y) = _
  rw [← S.coordinates x hx]
  rfl

end EllipticRootBase

namespace EllipticRootFamily
variable {S : EllipticRootBase D K B Γ E} (F : EllipticRootFamily S) (g : F.Geometry)

/-- The first coroots of the ambient diagram are the first coroot family of the base. -/
theorem ambient_first (q : S.Lift) (I : Set (S.diagram q).A.I) :
    (F.ambient g q).first I = S.first q '' I :=
  Set.image_image _ _ _

/-- The retained second roots are the matched roots of the forward epsilon Levi. -/
theorem matchRoot_forward [Finite Γ] (q : S.Lift) (L : S.Bar) :
    (S.diagram q).table.matchRoot '' (S.forward q L).roots = (F.ambient g q).kept L := by
  have hT := (diagramLeviTransfer D S.Mε.datum B (S.diagram q).A (S.diagram q).F Γ
    (S.diagram q).T).1 (S.diagram q).table
  ext k
  rw [Equiv.image_eq_preimage_symm, Set.mem_preimage]
  change (∀ x ∈ L.space ⊓ S.aR,
      S.r x ((S.diagram q).T.e₁ ((S.diagram q).A.datum.coroot
        ((S.diagram q).table.matchRoot.symm k))) = 0) ↔
    ∀ x ∈ L.space, S.a x ((S.diagram q).T.e₂ ((S.diagram q).F.datum.coroot k)) = 0
  constructor
  · intro h x hx
    have hxR : x ∈ S.aR := L.space_le hx
    rw [S.a_apply_eq q hxR]
    have h' := (hT (S.r x) ((S.diagram q).table.matchRoot.symm k)).1 (h x ⟨hx, hxR⟩)
    rwa [Equiv.apply_symm_apply] at h'
  · intro h x hx
    apply (hT (S.r x) _).2
    rw [Equiv.apply_symm_apply, ← S.a_apply_eq q hx.2]
    exact h x hx.1

/-- The retained second roots at a lift `q = s z`, written with the projected
representative `s̄ τ(z)` of the barred row. -/
theorem second_kept_projected (q : S.Lift) (L : S.Bar) (z : S.X.fixedM)
    (hz : QuotientGroup.mk (S.X.s * z.val) = q.val) :
    (F.ambient g q).second ((F.ambient g q).kept L) =
      {y ∈ B.datum.coroot '' L.roots |
        ((F.bar L).Y.s * dualProjection (S.i.comp S.j) z.val) (.ofAdd y) = 1} := by
  have hc := S.centralizer q z hz
  rw [(F.bar L).parameter]
  ext y
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have hy : (S.diagram q).T.e₂ ((S.diagram q).F.datum.coroot k) ∈
        (S.diagram q).T.e₂ '' Set.range (S.diagram q).F.datum.coroot := ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [hc] at hy
    obtain ⟨⟨m, hm⟩, h1⟩ := hy
    refine ⟨⟨m, ?_, hm⟩, h1⟩
    rw [L.roots_eq_zeroRoots]
    intro x hx
    rw [hm]
    exact hk x hx
  · rintro ⟨⟨m, hm, rfl⟩, h1⟩
    have hy : B.datum.coroot m ∈ {y ∈ Set.range B.datum.coroot |
        (S.s * dualProjection (D := D) (E := B) (S.i.comp S.j) z.val) (.ofAdd y) = 1} :=
      ⟨⟨m, rfl⟩, h1⟩
    rw [← hc] at hy
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hy
    refine ⟨_, ⟨k, ?_, rfl⟩, hk⟩
    intro x hx
    change S.a x ((S.diagram q).T.e₂ ((S.diagram q).F.datum.coroot k)) = 0
    rw [hk]
    exact hx.2 _ ⟨m, hm, rfl⟩

/-- The retained coroots map onto the coroots of the induced group at the projected lift. -/
theorem projectedRoots (q : S.Lift) (L : S.Bar) : F.ProjectedRoots g q L := by
  obtain ⟨z, hz⟩ := q.property
  let t : (F.bar L).Y.fixedM :=
    ⟨dualProjection (S.i.comp S.j) z.val, (F.bar L).levi z.property⟩
  have ht : QuotientGroup.mk ((F.bar L).Y.s * t.val) = ((F.proj L).project q).val := by
    simp only [LiftProjection.project]
    rw [← hz, ← QuotientGroup.mk_mul, inv_mul_cancel_left, QuotientGroup.map_mk]
    rfl
  have h := (F.bar L).inducedRoots _ t ht
  dsimp only [ProjectedRoots]
  rw [F.second_kept_projected g q L z hz]
  exact h

end EllipticRootFamily

/-- The statement, given the fixed-centre equation of a Levi chart in the barred
coordinates (the second assertion of `TorusLeviChartStatement` for `B`). -/
theorem rootFamilyCentralizers_of_chart (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    [Finite Γ] (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hchart : ∀ (M H : TorusPlacedDual B Γ), TorusLeviChart M H → ∀ Φ : Set B.Y,
      H.placement.characters '' Φ = Set.range H.datum.datum.coroot →
        H.fixed = M.fixed ⊓ latticeAnnihilator (AddSubgroup.closure Φ)) :
    RootFamilyCentralizersStatement D K B Γ E := by
  intro S F g
  let N : NonstandardCentralizers (F.geometry g) :=
    { diagram := F.ambient g
      r := S.r
      coordinates := fun x hx => S.coordinates x hx
      barRoots := fun L => B.datum.coroot '' L.roots
      roots := fun _ l => l.roots
      barSubset := fun _ => Set.image_subset_range _ _
      uniqueBar := fun _ _ h => RelativeLeviRoots.space_injective h
      uniqueEps := fun _ _ _ h => RelativeLeviRoots.space_injective h
      barSpace := fun _ => rfl
      epsSpace := fun q l => by
        change l.space = cutByCoroots S.Mε.datum S.r S.aR ((F.ambient g q).first l.roots)
        rw [F.ambient_first g q]
        rfl
      forward := fun q L => F.matchRoot_forward g q L
      backward := fun q l => by
        ext y
        change y ∈ B.datum.coroot '' zeroRoots B S.a B.datum.coroot (l.space ⊓ S.aR) ↔
          y ∈ Set.range B.datum.coroot ∧ ∀ x ∈ l.space, S.a x y = 0
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, rfl⟩, fun x hx => hk x ⟨hx, l.space_le hx⟩⟩
        · rintro ⟨⟨k, rfl⟩, hk⟩
          exact ⟨k, fun x hx => hk x hx.1, rfl⟩
      induced := fun q L => by
        change (F.bar L).Y.induced ((F.proj L).project q) = (F.bar L).Y.M' ⊓ _
        rw [(F.bar L).P.fixGs, (F.bar L).P.fixM']
        exact hchart (F.bar L).P.M'.onTorusData ((F.bar L).P.Gs ((F.proj L).project q)).onTorusData
          ((F.bar L).induced _) _ (F.projectedRoots g q L) }
  refine ⟨F.projectedRoots g, F.matchRoot_forward g, ⟨N, rfl, rfl, fun _ => rfl,
    fun q l => F.ambient_first g q l.roots⟩, ?_⟩
  obtain ⟨U, hU⟩ := (nonstandardCentralizers D K B Γ E S.Bar).2 F.diagram (F.geometry g) N
  refine ⟨U, fun q => ?_⟩
  rw [hU q]
  change (S.diagram q).T.e₂ '' ((S.diagram q).F.datum.coroot '' Set.univ) = _
  rw [Set.image_univ]

/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3 (5)–(8): root
realization of both centralizer operations and of the Levi spaces for the complete
elliptic root families. -/
theorem rootFamilyCentralizers (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    RootFamilyCentralizersStatement D K B Γ E :=
  rootFamilyCentralizers_of_chart D K B Γ E fun M H c => (torusLeviChart B Γ ℝ M H c).2.1

end Langlands.Endoscopy.Weighted
