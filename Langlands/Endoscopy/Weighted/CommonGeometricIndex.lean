import Langlands.Endoscopy.Weighted.CommonMatchingFibres
import Langlands.Endoscopy.Weighted.GeometricTwistCentralizerProof
import Langlands.Endoscopy.Weighted.HyperspecialClassSupportProof

/-! # Rational component indices at arbitrary points of the matching locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1200000

local notation "ι₀" => twistRationalMap F D.G
open HyperspecialClassSupport

namespace IntegralMatching

variable (B₀ : IntegralMatching C M j A r gamma u₀)

/-- The index of the rational points of the geometric torus part in the
rational points of the full twisted centralizer. -/
def rationalIndex (x : X) (V : Subgroup (D.G.affinePoints 𝔸)) : ℕ :=
  (V.comap ι₀).relIndex ((B.centralizer x).comap ι₀)

private theorem comap_conjugate {H G : Type*} [Group H] [Group G]
    (f : H →* G) (V : Subgroup G) (a : H) :
    (V.map (MulAut.conj (f a)⁻¹).toMonoidHom).comap f =
      (V.comap f).map (MulAut.conj a⁻¹).toMonoidHom := by
  ext g
  rw [Subgroup.mem_comap, geometricTwist_mem_map_conj_iff,
    geometricTwist_mem_map_conj_iff, Subgroup.mem_comap, inv_inv, inv_inv, map_mul, map_mul,
    map_inv]

private theorem at_label {k : P.Rep j} {x : X}
    (hx : x ∈ twistedCoset B (ι₀).range Q.point.twist.origin)
    (he : B₀.levi.point x = (P.sums j).δ k) :
    ((B.centralizer x).comap ι₀).map B₀.levi.f = P.R.space.centralizer ((P.sums j).δ k) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    change B.conj (ι₀ g) x = x at hg
    change P.R.space.conj (B₀.levi.f g) _ = _
    rw [← he, ← (conj_mem_and_point B₀.levi hx g).2, hg]
  · intro y hy
    have hm := B₀.enumeration.2.1 k hy
    rw [← B₀.levi.image] at hm
    obtain ⟨g, rfl⟩ := hm
    obtain ⟨hg, hp⟩ := conj_mem_and_point B₀.levi hx g
    refine ⟨g, ?_, rfl⟩
    change B.conj (ι₀ g) x = x
    apply B₀.levi.faithful hg hx
    rw [hp, he]
    exact hy

/-- The geometric torus part exists and is unique at every rational
point of the row. Its rational index equals the component divisor of
any representative in the same rational Levi orbit. -/
theorem index_of_conjugate {k : P.Rep j} {x : X}
    (hx : x ∈ twistedCoset B (ι₀).range Q.point.twist.origin)
    (hc : P.R.space.IsConjugate P.M ((P.sums j).δ k) (B₀.levi.point x)) :
    (∃! V, IsGeometricTorusPart B x V) ∧
      ∀ V, IsGeometricTorusPart B x V →
        rationalIndex (D := D) (B := B) x V =
          ((P.sums j).connected k).relIndex (P.R.space.centralizer ((P.sums j).δ k)) := by
  obtain ⟨z, hz, W, he, hW, hconn⟩ := B₀.realization.connected k
  obtain ⟨a, ha, hc⟩ := hc
  rw [← B₀.levi.image] at ha
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨hg, hp⟩ := conj_mem_and_point B₀.levi hz g
  have heq : B.conj (ι₀ g) z = x := B₀.levi.faithful hg hx (by rw [hp, he, hc])
  subst x
  have hpart := hW.conj (ι₀ g)
  refine ⟨⟨_, hpart, fun _ h => h.unique hpart⟩, ?_⟩
  intro V hV
  rw [hV.unique hpart, rationalIndex, geometricTwist_centralizer_conj,
    comap_conjugate, comap_conjugate, Subgroup.relIndex_map_map_of_injective _ _
      (MulAut.conj g⁻¹).injective, hconn, ← B₀.at_label hz he,
    Subgroup.relIndex_map_map_of_injective _ _ B₀.levi.injective]

end IntegralMatching

namespace CommonTwists.Refined

variable {B₀ : IntegralMatching C M j A r gamma u₀} {D₀ : CommonTwists B₀} (J : D₀.Refined)

/-- Recover the geometric lift of any matching point and count the pairs
in its fibre using the rational centralizers of that lift. -/
theorem geometric_multiplicity {δ : P.R.X} (hδ : δ ∈ P.locus j) :
    ∃ x ∈ twistedCoset B (ι₀).range Q.point.twist.origin, B₀.levi.point x = δ ∧
      (∃! V, IsGeometricTorusPart B x V) ∧
      ∀ V, IsGeometricTorusPart B x V →
        let m := IntegralMatching.rationalIndex (D := D) (B := B) x V
        let h := Nat.card (DiagramSurvivors Q.point.twist D₀.t)
        m ≠ 0 ∧
        ((IsEmpty (J.matchingFibre δ) ∧ ∀ g, P.R.space.conj g δ ∉ P.R.coset) ∨
          (Nonempty (J.matchingFibre δ) ∧ Nat.card (J.matchingFibre δ) * m = h ∧
            Nat.card (J.matchingFibre δ) = h / m)) := by
  obtain ⟨k, hk⟩ := (P.sums j).reps.covers δ hδ
  obtain ⟨z, hz, _, he, -⟩ := B₀.realization.connected k
  have hc := hk
  obtain ⟨a, ha, hm⟩ := hk
  rw [← B₀.levi.image] at ha
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨hg, hp⟩ := conj_mem_and_point B₀.levi hz g
  rw [he, hm] at hp
  obtain ⟨hu, hi⟩ := B₀.index_of_conjugate hg (k := k) (by rw [hp]; exact hc)
  refine ⟨_, hg, hp, hu, fun V hV => ?_⟩
  rw [hi V hV]
  refine ⟨(P.sums j).finiteIndex k, ?_⟩
  cases isEmpty_or_nonempty (J.matchingFibre δ) with
  | inl hempty => exact .inl ⟨hempty, J.misses_of_empty hc hempty⟩
  | inr hne => exact .inr ⟨hne, J.multiplicity hc hne⟩

end CommonTwists.Refined
end Langlands.Endoscopy.Weighted.Unramified
