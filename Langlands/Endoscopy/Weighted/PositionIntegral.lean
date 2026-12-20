import Langlands.Analysis.Local.QuotientCompactOpenDescent
import Langlands.Analysis.Local.QuotientProductPushforward

/-! # Integrating over finitely many parahoric positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MeasureTheory.Measure Topology QuotientIntegration

universe u v w

/-- The double coset indexed by a change of position `n`. -/
def positionPiece {G : Type u} {H : Type v} [Group G] [Group H]
    (j : H →* G) (K : Subgroup G) (n : G) : Set G :=
  {g | ∃ h : H, ∃ k ∈ K, g = j h * n * k}

/-- Haar mass in `H` of the inverse image of the conjugated compact open subgroup. -/
def positionMass {G : Type u} {H : Type v} [Group G] [Group H] [MeasurableSpace H]
    (j : H →* G) (K : Subgroup G) (n : G) (dh : Measure H) : ℝ :=
  dh.real {h | n⁻¹ * j h * n ∈ K}

/-- The map `(T h,k) ↦ S (j(h) n k)`. -/
def positionMap {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (j : H →ₜ* G) {S : Subgroup G} {T : Subgroup H} (hj : S = T.map j.toMonoidHom)
    (n : G) : LeftQuotient T × G → LeftQuotient S :=
  quotientProductMap T S j (fun k => n * k) fun t => by
    rw [hj]
    exact ⟨t.val, t.property, rfl⟩

/-- Compact open localization with the compact integral outermost. The weight can
vary across a right `K`-coset. -/
def PositionIntegralStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (j : H →ₜ* G), IsClosedEmbedding j →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] (K : Subgroup G),
      IsOpen (K : Set G) → IsCompact (K : Set G) →
    ∀ {S : Subgroup G} {T : Subgroup H}, IsClosed (T : Set H) →
    ∀ (hj : S = T.map j.toMonoidHom)
      [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
      (ds : Measure S) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
      (dt : Measure T) [dt.IsHaarMeasure] [dt.IsMulRightInvariant],
      ds.map Subtype.val = dt.map (fun t : T => j t.val) →
    ∀ [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
      [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
      (dS : Measure (LeftQuotient S)) (dT : Measure (LeftQuotient T)),
      IsCompatible S dg ds dS → IsCompatible T dh dt dT →
    ∀ {I : Type w} [Fintype I] (n : I → G),
      Pairwise (fun i l => Disjoint (positionPiece j.toMonoidHom K (n i))
        (positionPiece j.toMonoidHom K (n l))) →
    ∀ (Φ : LeftQuotient S → ℂ), Measurable Φ → Integrable Φ dS →
      (∀ g, Φ (leftQuotientMap S g) ≠ 0 → ∃ i, g ∈ positionPiece j.toMonoidHom K (n i)) →
      (∀ i, 0 < positionMass j.toMonoidHom K (n i) dh ∧
        Integrable (Φ ∘ positionMap j hj (n i)) (dT.prod (dg.restrict K))) ∧
      (∫ q, Φ q ∂dS) = ∑ i, (positionMass j.toMonoidHom K (n i) dh)⁻¹ •
        ∫ k in (K : Set G), ∫ q, Φ (positionMap j hj (n i) (q, k)) ∂dT ∂dg

end Langlands.Endoscopy.Weighted
