import Langlands.Stabilization.Ordinary.RealizedLevels
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Stabilization.Geometric.CentralHeightLift
import Langlands.Stabilization.Geometric.CentralCharacterConventionProof
import Langlands.Global.AdelicIntegralSubgroups
import Langlands.Global.AdelicRestrictedProductTest

/-! # Integral outside levels for ordinary central data -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G}
  {i : G.Index} {V : Finset (Place F)}

/-- Every selection from the integral subgroups is adelic. For a fixed regular
function, selecting a nonintegral value wherever possible gives uniformity. -/
private theorem uniform_integralLevels (G : GlobalKGroup F) (i : G.Index) :
    IsUniformlyIntegral F (G.component i).G (G.integralLevels i) := by
  intro a
  let P (p : FinitePlace F) (x : PlaceGroupPoints F (G.component i).G (.inr p)) :=
    (G.component i).G.affinePointEvaluation (placeCompletion F (.inr p)) x a ∈
      p.adicCompletionIntegers F
  have select (p : FinitePlace F) : ∃ x ∈ G.integralLevels i (.inr p),
      P p x → ∀ y ∈ G.integralLevels i (.inr p), P p y := by
    by_cases h : ∀ y ∈ G.integralLevels i (.inr p), P p y
    · exact ⟨1, Subgroup.one_mem _, fun _ => h⟩
    push Not at h
    obtain ⟨x, hx, hn⟩ := h
    exact ⟨x, hx, fun he => (hn he).elim⟩
  choose x hx h using select
  let y : ∀ v, PlaceGroupPoints F (G.component i).G v
    | .inl _ => 1
    | .inr p => x p
  have hy : ∀ v, y v ∈ G.integralLevels i v
    | .inl _ => Subgroup.one_mem _
    | .inr p => hx p
  obtain ⟨g, hg⟩ := (G.restricted_integralLevels i y).mpr (Eventually.of_forall hy)
  filter_upwards [eventually_atPlace_evaluation_mem F _ g a] with p hp
  rw [hg] at hp
  exact h p hp

/-- Impose integrality at every finite place. On the away subgroup the conditions
at the finite places of `V` hold automatically. -/
private def integralAway (G : GlobalKGroup F) (i : G.Index) (V : Finset (Place F)) :
    Subgroup (awaySubgroup F (G.component i).G V) :=
  (finiteIntegralSubgroup F (G.component i).G (fun p => G.integralLevels i (.inr p)) ∅).comap
    (awaySubgroup F (G.component i).G V).subtype

private theorem open_integralAway (G : GlobalKGroup F) (i : G.Index) (V : Finset (Place F)) :
    IsOpen (integralAway G i V : Set (awaySubgroup F (G.component i).G V)) := by
  change IsOpen ((Subtype.val : awaySubgroup F (G.component i).G V → _) ⁻¹'
    (finiteIntegralSubgroup F (G.component i).G (fun p => G.integralLevels i (.inr p)) ∅ :
      Set (AdelicGroupPoints F (G.component i).G)))
  refine (isOpen_finiteIntegralSubgroup F (G.component i).G
    (fun p => G.integralLevels i (.inr p)) ?_ ?_).preimage continuous_subtype_val
  · intro p
    let l := (G.localization (.inr p)).component i
    have he : (G.integralLevels i (.inr p) : Set _) = l.fromPlacePoints ⁻¹'
        (G.integral p ((G.localization (.inr p)).index i) : Set _) :=
      Set.ext (G.mem_integralLevels i p)
    rw [he]
    exact (G.compactOpen p ((G.localization (.inr p)).index i)).2.preimage
      l.continuous_fromPlacePoints
  · intro g
    exact Sum.inr_injective.tendsto_cofinite.eventually (G.eventually_mem_integralLevels i g)

private theorem mem_integralAway (x : awaySubgroup F (G.component i).G V) :
    x ∈ integralAway G i V ↔ ∀ p : FinitePlace F,
      atPlace F (G.component i).G (.inr p) x.val ∈ G.integralLevels i (.inr p) := by
  rw [integralAway, Subgroup.mem_comap, Subgroup.subtype_apply, mem_finiteIntegralSubgroup]
  exact ⟨fun h p => h p (Finset.notMem_empty _), fun h p _ => h p⟩

private theorem compact_integralAway (G : GlobalKGroup F) (i : G.Index)
    (harch : ∀ w, Sum.inl w ∈ V) :
    IsCompact (integralAway G i V : Set (awaySubgroup F (G.component i).G V)) := by
  let C : ∀ v, Set (PlaceGroupPoints F (G.component i).G v)
    | .inl _ => {1}
    | .inr p => G.integralLevels i (.inr p)
  have hc : ∀ v, IsCompact (C v)
    | .inl _ => isCompact_singleton
    | .inr p => (G.compactOpen p ((G.localization (.inr p)).index i)).1.image
        ((G.localization (.inr p)).component i).continuous_toPlacePoints
  have he : (integralAway G i V : Set (awaySubgroup F (G.component i).G V)) =
      Subtype.val ⁻¹' {g | ∀ v, atPlace F (G.component i).G v g ∈ C v} := by
    ext x
    change x ∈ integralAway G i V ↔ ∀ v, atPlace F (G.component i).G v x.val ∈ C v
    rw [mem_integralAway]
    constructor
    · rintro h (w | p)
      · exact (mem_awaySubgroup F _ V).mp x.property _ (harch w)
      · exact h p
    · exact fun h p => h (.inr p)
  rw [he]
  exact (isClosed_awaySubgroup F _ V).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_setOf_forall_atPlace_mem F _ C (uniform_integralLevels G i) hc)

/-- Comparison in the local components, using integrality only away from `V`. -/
private theorem integralAway_iff (hint : Lv.IntegralOutside V)
    (x : awaySubgroup F (G.component i).G V) :
    x ∈ integralAway G i V ↔ ∀ p : FinitePlace F, Sum.inr p ∉ V →
      ((G.localization (.inr p)).component i).atPlace x.val ∈
        Lv.K (.inr p) ((G.localization (.inr p)).index i) := by
  rw [mem_integralAway]
  constructor
  · intro h p hp
    rw [hint p hp, ← ComponentLocalization.fromPlacePoints_atPlace]
    exact (G.mem_integralLevels i p _).mp (h p)
  · intro h p
    by_cases hp : Sum.inr p ∈ V
    · rw [(mem_awaySubgroup F _ V).mp x.property _ hp]
      exact Subgroup.one_mem _
    rw [G.mem_integralLevels, ComponentLocalization.fromPlacePoints_atPlace, ← hint p hp]
    exact h p hp

/-- At good places the local character is trivial on the part of the torus
mapping into the level, in coefficient coordinates. -/
private theorem good_character (z : AdelicGroupPoints F Z.Z.toGrp) (p : FinitePlace F)
    (hp : (Lv.tests ζ).Good p)
    (hz : ((G.localization (.inr p)).component i).atPlace (Z.embedAdeles i z) ∈
      Lv.K (.inr p) ((G.localization (.inr p)).index i)) :
    ζ.atPlace (.inr p) (atPlace F Z.Z.toGrp (.inr p) z) = 1 := by
  obtain ⟨t, ht⟩ := Z.toPlacePoints_surjective (.inr p) (atPlace F Z.Z.toGrp (.inr p) z)
  rw [← ht]
  refine hp.unramified ((G.localization (.inr p)).index i) t ?_
  let l := (G.localization (.inr p)).component i
  have he := congrArg l.fromPlacePoints ((centralHeight Z).1 i (.inr p) t)
  rw [ComponentLocalization.fromPlacePoints_toPlacePoints, ht, ← atPlace_map,
    ComponentLocalization.fromPlacePoints_atPlace] at he
  change rationalPoints.map ((Z.localTorus (.inr p)).embed ((G.localization (.inr p)).index i)) t ∈
    Lv.K (.inr p) ((G.localization (.inr p)).index i)
  rw [he]
  exact hz

private theorem character_eq_one (harch : ∀ w, Sum.inl w ∈ V)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∉ V → (Lv.tests ζ).Good p)
    (x : awaySubgroup F (G.component i).G V)
    (hx : ∀ p : FinitePlace F, Sum.inr p ∉ V →
      ((G.localization (.inr p)).component i).atPlace x.val ∈
        Lv.K (.inr p) ((G.localization (.inr p)).index i))
    (z : AdelicGroupPoints F Z.Z.toGrp) (hz : Z.embedAdeles i z = x.val) :
    ζ.character z = 1 := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  have : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  have hloc (v : Place F) : ζ.atPlace v (atPlace F Z.Z.toGrp v z) = 1 := by
    by_cases hv : v ∈ V
    · have he : atPlace F Z.Z.toGrp v z = 1 := by
        apply (GroupScheme.isEmbedding_affinePointsTarget Z.Z.toGrp (G.component i).G
          (placeCompletion F v) (Z.embed i)).injective
        rw [map_one, ← atPlace_map]
        change atPlace F (G.component i).G v (Z.embedAdeles i z) = 1
        rw [hz]
        exact (mem_awaySubgroup F _ V).mp x.property v hv
      rw [he, map_one]
    rcases v with w | p
    · exact (hv (harch w)).elim
    · apply good_character (i := i) z p (hg p hv)
      rw [hz]
      exact hx p hv
  have hlim := (ζ.character.continuous.tendsto z).comp (tendsto_truncate F Z.Z.toGrp z)
  have hs (s : Finset (Place F)) : ζ.character (AdelicGroupPoints.truncate F Z.Z.toGrp s z) = 1 := by
    rw [ζ.character_truncate]
    exact Finset.prod_eq_one fun v _ => hloc v
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun s => (hs s).symm)

/-- Integral transfer levels at good places give a compatible ordinary level
for every finite enlargement of the exceptional set. -/
theorem levels (F : Type) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (Lv : TransferLevels G) :
    LevelsStatement F G Z ζ Lv := by
  intro E harch hint hg i A hA V hEV
  have ha : ∀ w, Sum.inl w ∈ V := fun w => hEV (harch w)
  have hi : Lv.IntegralOutside V := fun p hp => hint p (fun h => hp (hEV h))
  have hgood : ∀ p : FinitePlace F, Sum.inr p ∉ V → (Lv.tests ζ).Good p :=
    fun p hp => hg p (fun h => hp (hEV h))
  refine ⟨⟨V, integralAway G i V, compact_integralAway G i ha, open_integralAway G i V,
    ?_, ?_⟩, rfl, fun x => integralAway_iff hi x⟩
  · intro x hx
    have hm : x.val.val ∈ (Z.embedAdeles i).range := by rw [← hA.image]; exact x.property
    obtain ⟨z, hz⟩ := hm
    have he := character_eq_one ha hgood x.val ((integralAway_iff hi x.val).mp hx) z hz
    have hm' : Z.embedAdeles i z ∈ A.Z := by rw [hz]; exact x.property
    have he' : awayInclusion V A.Z x = ⟨Z.embedAdeles i z, hm'⟩ := Subtype.ext hz.symm
    apply Circle.ext
    rw [he', hA.character]
    exact congrArg (fun u : ℂˣ => (u : ℂ)) he
  · intro x hx
    let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    rw [hA.image] at hx ⊢
    exact ofPlaces_atPlaces_mem_map V (Z.embed i) hx

end Langlands.Stabilization.Ordinary.RealizedLevels
