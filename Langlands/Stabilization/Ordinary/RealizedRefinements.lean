import Langlands.Stabilization.Ordinary.RealizedDiscrete
import Langlands.Stabilization.Ordinary.RealizedDomains
import Langlands.Stabilization.Ordinary.RealizedLevelTarget

/-! # Compatible refinements of ordinary projected and discrete levels -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Ordinary.RealizedLevels

universe w
variable {F : Type} [Field F] [NumberField F]

section CompactOpen

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
  {A : CentralDatum F H}

private theorem neighborhood (L : A.Level) :
    ∃ U : Set (AdelicGroupPoints F H), IsOpen U ∧ 1 ∈ U ∧
      ∀ x : awaySubgroup F H L.V, x.val ∈ U ↔ x ∈ L.K := by
  obtain ⟨U, ho, hu⟩ := isOpen_induced_iff.mp L.isOpen
  have he (x : awaySubgroup F H L.V) : x.val ∈ U ↔ x ∈ L.K :=
    Set.ext_iff.mp hu x
  exact ⟨U, ho, (he 1).mpr L.K.one_mem, he⟩

omit [IsAffine H.X.left] in
private theorem restrict_away {V W : Finset (Place F)} (h : V ⊆ W)
    {x : AdelicGroupPoints F H} (hx : x ∈ awaySubgroup F H W) :
    x ∈ awaySubgroup F H V :=
  (mem_awaySubgroup F H V).mpr fun v hv => (mem_awaySubgroup F H W).mp hx v (h hv)

/-- For large enough sets of places every enlargement of one fixed outside
level is also an enlargement of a second fixed outside level. -/
theorem eventually_enlarges (L N : A.Level) :
    ∀ᶠ W : Finset (Place F) in atTop, ∀ M : A.Level, M.V = W →
      Enlarges L M → Enlarges N M := by
  obtain ⟨U, hu, hu1, eu⟩ := neighborhood L
  obtain ⟨P, hp, hp1, ep⟩ := neighborhood N
  filter_upwards [eventually_ge_atTop N.V,
    eventually_awayPart_mem (N.compact.image continuous_subtype_val) hu hu1,
    eventually_away_mem (L.compact.image continuous_subtype_val) hp hp1]
    with W hW hu' hp' M hm h
  subst W
  refine ⟨hW, ?_, ?_⟩
  · intro k hk
    let y := awayPart F H M.V k.val
    let x : awaySubgroup F H L.V := ⟨y.val, restrict_away h.le y.property⟩
    have hx := (eu x).mp (hu' k.val ⟨k, hk, rfl⟩)
    have he := h.project x hx
    exact (awayPart_mono F H M.V (Finset.Subset.refl _) k.val) ▸ he
  · intro k hk
    obtain ⟨j, hj, he⟩ := h.embed k hk
    let x : awaySubgroup F H N.V := ⟨k.val, restrict_away hW k.property⟩
    exact ⟨x, (ep x).mp (hp' k.val ⟨j, hj, he⟩ k.property), rfl⟩

end CompactOpen

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {G : GlobalKGroup F} {B : PlaceTests F} {C : Coordinates B G}
  {i : G.Index} {A : CentralDatum F (G.component i).G} {L M : A.Level}

namespace OutsideFits

private theorem all_places (y : awaySubgroup F (G.component i).G M.V)
    (hy : ∀ p : FinitePlace F, Sum.inr p ∉ M.V →
      (C.loc (.inr p) i).atPlace y.val ∈ (B (.inr p)).K (C.label (.inr p) i)) :
    ∀ p : FinitePlace F,
      (C.loc (.inr p) i).atPlace y.val ∈ (B (.inr p)).K (C.label (.inr p) i) := by
  intro p
  by_cases hp : Sum.inr p ∈ M.V
  · have he : (C.loc (.inr p) i).atPlace y.val = 1 := by
      apply toPlacePoints_injective (C.loc (.inr p) i)
      rw [toPlacePoints_atPlace, map_one]
      exact (mem_awaySubgroup F (G.component i).G M.V).mp y.property _ hp
    rw [he]
    exact one_mem _
  · exact hy p hp

/-- Product outside levels at nested place sets satisfy both the projection
and embedding clauses of spectral enlargement. -/
theorem enlarges (hL : OutsideFits C i L) (hM : OutsideFits C i M)
    (h : L.V ⊆ M.V) : Enlarges L M where
  le := h
  project k hk := by
    apply (hM _).mpr
    intro p hp
    have he : (C.loc (.inr p) i).atPlace (awayPart F (G.component i).G M.V k.val).val =
        (C.loc (.inr p) i).atPlace k.val := by
      apply toPlacePoints_injective (C.loc (.inr p) i)
      rw [toPlacePoints_atPlace, toPlacePoints_atPlace, atPlace_awayPart_of_notMem _ _ _ hp]
    rw [he]
    exact (hL k).mp hk p (fun hp' => hp (h hp'))
  embed k hk := by
    let x : awaySubgroup F (G.component i).G L.V := ⟨k.val, restrict_away h k.property⟩
    exact ⟨x, (hL x).mpr (fun p _ => all_places (M := M) k ((hM k).mp hk) p), rfl⟩

/-- Enlarging a product outside level preserves its local description. -/
theorem of_enlarges (hL : OutsideFits C i L) (h : Enlarges L M) : OutsideFits C i M := by
  intro k
  constructor
  · intro hk p hp
    obtain ⟨x, hx, he⟩ := h.embed k hk
    rw [← he]
    exact (hL x).mp hx p (fun hp' => hp (h.le hp'))
  · intro hk
    let x : awaySubgroup F (G.component i).G L.V := ⟨k.val, restrict_away h.le k.property⟩
    have hx := (hL x).mpr (fun p _ => all_places (M := M) k hk p)
    have he : awayPart F (G.component i).G M.V x.val = k := by
      apply Subtype.ext
      have ha : atPlaces F (G.component i).G M.V k.val = 1 := k.property
      change (ofPlaces F (G.component i).G M.V (atPlaces F (G.component i).G M.V k.val))⁻¹ *
        k.val = k.val
      rw [ha, map_one, inv_one, one_mul]
    exact he ▸ h.project x hx

end OutsideFits

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G}

theorem Matches.closed (hA : Matches Z ζ i A) :
    IsClosed (CentralFibre.domain A.Z : Set (AdelicGroupPoints F (G.component i).G)) := by
  rw [hA.image]
  exact isClosed_domain_map Z.induced.isTorus.isConnectedReductive_of_fieldSplitting (Z.embed i)

/-- Equality with spectral enlargement in the larger projected test space. -/
theorem realize_transition (hF : FitsStatement F G Z ζ Lv)
    (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)
    (hE : EnlargementStatement F G Z ζ Lv)
    (h : L.V ⊆ M.V) (harch : ∀ w, Sum.inl w ∈ L.V)
    (hL : OutsideFits (coordinates Lv ζ) i L) (hM : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (f : (Lv.tests ζ).At L.V) :
    realize hF hA hK M (fun w => h (harch w))
        (transition (Lv.tests ζ).unit (blocks_mono h) f) =
      (hL.enlarges hM h).enlarge hA.closed (realize hF hA hK L harch f) := by
  apply M.adelic_injective
  rw [Enlarges.adelic_enlarge]
  exact Subtype.ext (adelic_transition hF hA hK hE h harch hL hM hg f)

theorem Target.realize_transition {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G}
    {R : Realization d} {ζ : Z.Character} (T : TransferSetup R ζ)
    {A : CentralDatum F (T.aux.H.component T.aux.index).G} {L M : A.Level}
    (hF : FitsStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels)
    (hA : Matches T.central.torus T.targetCharacter T.aux.index A)
    (hK : ArchFits (coordinates T.targetLevels T.targetCharacter) T.aux.index A)
    (hE : EnlargementStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels)
    (h : L.V ⊆ M.V) (harch : ∀ w, Sum.inl w ∈ L.V)
    (hL : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index L)
    (hM : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → T.target.Good p)
    (g : T.target.At L.V) :
    Target.realize T hF hA hK M (fun w => h (harch w))
        (transition T.target.unit (blocks_mono h) g) =
      (hL.enlarges hM h).enlarge hA.closed (Target.realize T hF hA hK L harch g) := by
  change RealizedLevels.realize hF hA hK M (fun w => h (harch w))
    (RealizedTests.TargetLevels.toLevels T M.V (transition T.target.unit (blocks_mono h) g)) = _
  rw [Target.toLevels_transition T h hg]
  exact RealizedLevels.realize_transition hF hA hK hE h harch hL hM
    (fun p hp hq => (Target.good_iff T p).mpr (hg p hp hq)) _

namespace Discrete

open DiscreteCoverage

variable {D : DiscreteSystem.{w} G}

/-- After enlarging past a finite set, refinements of any initial discrete
level agree with the prescribed transfer levels on all outside subgroups. -/
theorem eventually_compatible (L : D.Level)
    (h₀ : ∀ i, ∃ N : (D.component i).A.Level, OutsideFits (coordinates Lv D.ζ) i N) :
    ∀ᶠ W : Finset (Place F) in atTop, ∀ M : D.Level, M.V = W → Refines L M →
      CompatibleLevel Lv M := by
  have : Finite G.Index := G.finite
  choose N hN using h₀
  have he : ∀ᶠ W : Finset (Place F) in atTop, ∀ i, ∀ M : (D.component i).A.Level,
      M.V = W → Enlarges (L.test i) M → Enlarges (N i) M :=
    eventually_all.mpr fun i => eventually_enlarges (L.test i) (N i)
  filter_upwards [he] with W hw M hm h i
  exact (hN i).of_enlarges (hw i (M.test i) ((M.places i).trans hm) (h.component i))

/-- Refinements with fixed spherical and torus data, prescribed outside levels
and at least the displayed places in `E`. -/
def refinements (Lv : TransferLevels G) (L : D.Level) (E : Finset (Place F)) : Set D.Level :=
  {M | E ⊆ M.V ∧ Refines L M ∧ CompatibleLevel Lv M}

theorem cofinal (L : D.Level)
    (h₀ : ∀ i, ∃ N : (D.component i).A.Level, OutsideFits (coordinates Lv D.ζ) i N)
    (E : Finset (Place F)) :
    (refinements Lv L E).Nonempty := by
  obtain ⟨W, hW, hw, M, hm, h, _⟩ :=
    ((eventually_ge_atTop E).and ((eventually_compatible L h₀).and
      (eventually_discreteLevel L (fun _ => 0)))).exists
  exact ⟨M, hm.symm ▸ hW, h, hw M hm h⟩

theorem directed (Lv : TransferLevels G) (L : D.Level) (E : Finset (Place F)) :
    DirectedOn Refines (refinements Lv L E) := by
  rintro M ⟨hm, hm', cm⟩ N ⟨_, hn', _⟩
  obtain ⟨R, hr, hr', cr⟩ := cofinal (Lv := Lv) M (fun i => ⟨M.test i, cm i⟩) N.V
  have hl : Refines L R := ⟨hm'.le.trans hr'.le, hr'.levels.trans hm'.levels,
    hr'.torus.trans hm'.torus⟩
  exact ⟨R, ⟨hm.trans hr'.le, hl, cr⟩, hr',
    ⟨hr, hl.levels.trans hn'.levels.symm, hl.torus.trans hn'.torus.symm⟩⟩

/-- Simultaneous source coverage past any exceptional set, retaining the
initial discrete spherical and torus data. -/
theorem source_covers_finite {S : Setting F} {d : S.Datum} {R : Realization d}
    {D : DiscreteSystem.{w} S.G} {T : TransferSetup R D.ζ} (P : TransferData T)
    (L : D.Level) (hLv : LevelsStatement F S.G D.Z D.ζ T.sourceLevels)
    (hF : FitsStatement F S.G D.Z D.ζ T.sourceLevels)
    (hC : CoverageStatement F S.G D.Z D.ζ T.sourceLevels)
    (hK : ∀ i, ArchFits (coordinates T.sourceLevels D.ζ) i (D.component i).A)
    (E : Finset (Place F)) {J : Type*} [Fintype J] (x : J → AdelicDiscrete.Tests D) :
    ∃ M ∈ refinements T.sourceLevels L (P.exceptional ∪ E),
      ∀ j, ∃ f : T.source.At M.V, (fits D hF hK M).adelic f = x j := by
  have h₀ : ∀ i, ∃ N : (D.component i).A.Level,
      OutsideFits (coordinates T.sourceLevels D.ζ) i N := by
    intro i
    obtain ⟨N, _, hn⟩ := hLv P.exceptional P.good.admissible.infinite_mem P.good.sourceIntegral
      (fun p hp => (P.sourceGood p hp).1) i _ (matches_component D i) P.exceptional subset_rfl
    exact ⟨N, hn⟩
  obtain ⟨N, _, _, hn⟩ := cofinal L h₀ P.exceptional
  choose V hv using fun j => threshold hC hK ⟨N, hn⟩ (x j)
  obtain ⟨M, hm, h, hc⟩ := cofinal L h₀ (P.exceptional ∪ E ∪ Finset.univ.biUnion V)
  refine ⟨M, ⟨Finset.subset_union_left.trans hm, h, hc⟩, fun j => ?_⟩
  exact hv j M M.V (fits D hF hK M)
    ((Finset.subset_biUnion_of_mem V (Finset.mem_univ j)).trans
      (Finset.subset_union_right.trans hm)) hc

end Discrete
end Langlands.Stabilization.Ordinary.RealizedLevels
