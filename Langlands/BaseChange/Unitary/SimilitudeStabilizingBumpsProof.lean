import Langlands.BaseChange.Unitary.SimilitudePatchWindow
import Langlands.BaseChange.Unitary.SimilitudeFiniteStableRegularity
import Langlands.BaseChange.Unitary.SimilitudeStabilizerMeasures
import Langlands.BaseChange.Unitary.SimilitudeTwistedRepresentatives

/-! # Stabilizing bumps at a regular elliptic similitude norm -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Values

variable {S X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {t : X →* X} {mu : Measure X}
  {m : SimilitudeLocalOrbitalMeasures t mu} {q : S → X → Prop} {U : Set S} {f : X → ℂ}

private theorem SimilitudePatchValues.at_regular (h : SimilitudePatchValues m q U f)
    (g : S) [Decidable (g ∈ U)] (hr : Nonempty (SimilitudeFibreRepresentatives t (q g))) :
    ∃ r : SimilitudeFibreRepresentatives t (q g),
      (∑ a, m.value f (r.point a)) = (if g ∈ U then 1 else 0) ∧
      ∀ x y, q g x → q g y → m.value f x = m.value f y := by
  by_cases hg : g ∈ U
  · obtain ⟨r, hs, c, _, hc⟩ := h.inside g hg
    exact ⟨r, hs.trans (ite_eq_left hg).symm, fun x y hx hy => (hc x hx).trans (hc y hy).symm⟩
  · obtain ⟨r⟩ := hr
    have hz := h.outside g hg
    refine ⟨r, ?_, fun x y hx hy => (hz x hx).trans (hz y hy).symm⟩
    rw [ite_eq_right hg]
    exact Finset.sum_eq_zero fun a _ => hz _ (r.mem_fibre a)

private theorem SimilitudePatchValues.ne_zero (h : SimilitudePatchValues m q U f)
    {g : S} (hg : g ∈ U) {x : X} (hx : q g x) : m.value f x ≠ 0 := by
  obtain ⟨_, _, c, hc, he⟩ := h.inside g hg
  exact (he x hx).symm ▸ hc

end Values

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "Gsim" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L Gsim
local notation "τ" => unitGaloisAut k L Gsim D.generator
local notation "Gv" => PlaceGroupPoints k Gsim (Sum.inr D.v₁)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr D.v₁)
local notation "P" => placeCompletion k (Sum.inr D.v₁)
set_option quotPrecheck false in
local notation "θ" => GroupScheme.affinePointsTarget H (τ).asIso.hom P

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gsim
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gsim
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gsim
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : IsTopologicalGroup Hv := (H).affinePointsIsTopologicalGroup P
private local instance : LocallyCompactSpace Hv := (H).affinePointsLocallyCompactSpace P
private local instance : T2Space Hv := (H).affinePointsT2Space P
private local instance : SecondCountableTopology P := finiteCompletion_secondCountableTopology k D.v₁
private local instance : SecondCountableTopology Hv := (H).affinePointsSecondCountableTopology P
private local instance : SecondCountableTopology Gv := (Gsim).affinePointsSecondCountableTopology P

private local instance : TotallyDisconnectedSpace Gv :=
  placeGroupPoints_totallyDisconnectedSpace k Gsim D.v₁
private local instance : TotallyDisconnectedSpace Hv :=
  placeGroupPoints_totallyDisconnectedSpace k H D.v₁

local notation "stable" => SimilitudeStablyConjugate (G := Gsim) (F := FiniteCompletion k D.v₁)

/-- The normalized pair on the same regular elliptic region, with compatible
centralizer measures at every regular point. -/
theorem similitudeStabilizingBumps : SimilitudeStabilizingBumps D := by
  classical
  intro g u hg hu
  obtain ⟨m, m', hm, hm', htr⟩ := exists_similitudeStabilizerMeasures D
  have hrefl (x : Gv) : stable x x := IsTwistedConjugate.refl _ _ _
  have hl := largestCompact_of_isSimilitudeRegularAt iG D.v₁ hg
  obtain ⟨A, ho⟩ := exists_similitudePatchWindowAt D.v₁ iG l D.cyclic.pos hg
  obtain ⟨a⟩ := nonempty_similitudeOrdinaryRepresentativesAt hg
  obtain ⟨b⟩ := nonempty_similitudeTwistedRepresentativesAt D.cyclic hg
  obtain ⟨p⟩ := nonempty_similitudeOrdinaryPatchAt D.v₁ iG hg a
  obtain ⟨p'⟩ := nonempty_similitudeTwistedPatchAt D.v₁ iG D.generator l D.cyclic hg b
  have hθ : Continuous θ := (H).continuous_affinePointsTarget P (τ).asIso.hom
  obtain ⟨f, hf, hv⟩ := (A.ordinary (S := Gv) ho).test (S := Gv) (X := Gv) (similitudeOrdinaryFibreRelation (G := Gsim)
    (F := FiniteCompletion k D.v₁)) hm continuous_id hl ⟨g, hrefl g⟩ p
      (similitudeOrdinaryConjugationOpenAt D.v₁ iG)
  obtain ⟨φ, hφ, hw⟩ := A.test (S := Gv) (X := Hv) (similitudeTwistedFibreRelation (G := Gsim)
    (F := FiniteCompletion k D.v₁) D.generator l D.cyclic) hm' hθ hl ⟨u, hu⟩ p'
      (similitudeTwistedConjugationOpenAt D.v₁ iG D.generator l D.cyclic)
  rw [A.region (S := Gv) ho] at hv
  have hmem : g ∈ similitudePatchRegion stable g l A.V := by
    refine ⟨1, A.one, ?_⟩
    rw [Subgroup.coe_one, one_pow, one_mul]
    exact hrefl g
  refine ⟨m, m', f, φ, ?_, ⟨?_, hφ⟩, hv.ne_zero (S := Gv) (X := Gv) hmem (hrefl g), hw.ne_zero (S := Gv) (X := Hv) hmem hu⟩
  · intro x hx
    obtain ⟨h₁, h₂⟩ := htr x hx
    obtain ⟨r, hr, hc⟩ := hv.at_regular (S := Gv) (X := Gv) x (nonempty_similitudeOrdinaryRepresentativesAt hx)
    obtain ⟨r', hr', hc'⟩ := hw.at_regular (S := Gv) (X := Hv) x (nonempty_similitudeTwistedRepresentativesAt D.cyclic hx)
    exact ⟨h₁, h₂, r, r', fun _ => hr.trans hr'.symm,
      fun _ => ⟨fun y hy => hc y x hy (hrefl x), hc'⟩⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hf x hx
    exact hy.of_stablyConjugate
      (Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isCentral
        D.basis D.involution.involution) hyx

end Langlands.BaseChange.Unitary
