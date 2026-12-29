import Langlands.Ngo.Support.AffineDimensionOpen
import Langlands.Ngo.Support.DeltaRegularityProof
import Langlands.AbelianScheme.ChevalleyRankSemicontinuityProof

/-! # The affine rank locus and the closed points in a support -/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.Ngo.Support

open AbelianScheme GroupScheme

namespace AffineDimensionOpen

/-- Test the rank locus using the specified geometric fibre of the relative
neutral component, even when the group is disconnected. -/
private theorem rank_iff {S : Scheme.{u}} {P : CommGroupScheme S} {d : ℕ}
    (hd : SmoothOfRelativeDimension d P.X.hom) {x : S} {δ : ℕ}
    (hδ : HasAffineDimensionAt P x δ) (n : ℕ) :
    x ∈ chevalleyRankLocus P (fun _ t => t ≤ n) ↔ δ ≤ n := by
  have hs := SmoothOfRelativeDimension.smooth d P.X.hom
  let s := geometricPoint S x
  let G := (CommGroupScheme.baseChange s).obj P
  have hx : x ∈ Set.range s := by
    refine ⟨closedPoint (AlgebraicClosure (S.residueField x)), ?_⟩
    exact S.fromSpecResidueField_apply x
      (toAlgebraicClosure (S.residueField x) (closedPoint (AlgebraicClosure (S.residueField x))))
  obtain ⟨a, t, hr⟩ := (chevalleyRanksWellDefined S P hs).1 _ s
  have ht : HasAffineDimensionAt P x t := by
    obtain ⟨H, i, hi, -⟩ := hδ
    have hgi := RelativeIdentityComponent.smoothBaseChange S P.toGrp hs H.toGrp
      (CommGroupScheme.groupHom i) hi _ s
    have hg : Smooth G.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd P.X.hom s))
    obtain ⟨B, q, hq, -, hker⟩ := (GeometricChevalley.on_component
      (i := (CommGroupScheme.baseChange s).map i) hgi hg hr).1
    exact ⟨H, i, hi, B, q, hq, hker⟩
  have he := (ChevalleyRankOpenness.mem_iff chevalleyRanksWellDefined P hs
    (fun _ v => v ≤ n) s hx hr)
  rw [((affineDimensionAt S P d hd).1 x).unique hδ ht]
  exact he

end AffineDimensionOpen

/-- Semicontinuity followed by the Jacobson property gives a closed point
of minimum affine dimension in any prescribed support neighbourhood. -/
theorem affineDimensionOpen : AffineDimensionOpenStatement.{u} := by
  intro S P d hd
  have ho (n : ℕ) : IsOpen {s : S | ∃ t : ℕ, HasAffineDimensionAt P s t ∧ t ≤ n} := by
    have eq : {s : S | ∃ t : ℕ, HasAffineDimensionAt P s t ∧ t ≤ n} =
        chevalleyRankLocus P (fun _ t => t ≤ n) := by
      ext x
      obtain ⟨δ, hδ, hu⟩ := (affineDimensionAt S P d hd).1 x
      rw [AffineDimensionOpen.rank_iff hd hδ]
      exact ⟨fun ⟨t, ht, hn⟩ => hu t ht ▸ hn, fun hn => ⟨δ, hδ, hn⟩⟩
    rw [eq]
    exact (chevalleyRankSemicontinuity S P (SmoothOfRelativeDimension.smooth d P.X.hom)).2.2.2 n
  have hsp : AffineDimensionSpecializes P := by
    intro x y hxy δ ε hδ hε
    obtain ⟨t, ht, hle⟩ := hxy.mem_open (ho ε) ⟨ε, hε, le_rfl⟩
    exact ((affineDimensionAt S P d hd).1 x).unique ht hδ ▸ hle
  refine ⟨ho, hsp, ?_⟩
  intro Z x hx δ hδ
  have hmin := (hsp.minimum_iff hd hx δ).mpr hδ
  refine ⟨hmin, ?_⟩
  intro K _ _ p _ U hU hxU
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, ⟨hyZ, hyU, t, ht, hle⟩, hy⟩ := nonempty_inter_closedPoints
    (Z := Z ∩ (U ∩ {s : S | ∃ t : ℕ, HasAffineDimensionAt P s t ∧ t ≤ δ}))
    ⟨x, hx.mem, hxU, δ, hδ, le_rfl⟩
    (hx.isClosed.isLocallyClosed.inter (hU.inter (ho δ)).isLocallyClosed)
  change IsClosed ({y} : Set S) at hy
  refine ⟨pointOfClosedPoint p y hy, pointOfClosedPoint_comp p y hy, ?_⟩
  dsimp only
  have he : pointOfClosedPoint p y hy (closedPoint K) = y :=
    pointOfClosedPoint_apply p y hy (closedPoint K)
  rw [he]
  exact ⟨hy, ⟨hyZ, hyU⟩, le_antisymm hle (hmin.2 y hyZ t ht) ▸ ht⟩

end Langlands.Ngo.Support
