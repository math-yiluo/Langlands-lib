import Langlands.Endoscopy.TwistedAubert.PlacementCuts
import Langlands.BaseChange.TwistedCharacter.Filtration
import Langlands.BaseChange.SigmaLiftTransport

/-! # Stable filtrations in the twisted geometric lemma calculation -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open BaseChange MeasureTheory HarmonicAnalysis Aubert Aubert.Twisted Finset
open scoped Classical
universe u v

section
variable {G : Type u} [Group G] {R S : Rep.{v} ℂ G}
  {T : Module.End ℂ R} {U : Module.End ℂ S}

/-- A finite filtration by subrepresentations preserved by the operator. -/
structure StableSeries (R : Rep.{v} ℂ G) (T : Module.End ℂ R) where
  length : ℕ
  series : ObjectRepFiltration R length
  stable : ∀ i v, v ∈ series.subrepresentation i → T v ∈ series.subrepresentation i

namespace StableSeries
variable (F : StableSeries R T)

abbrev piece (i : Fin F.length) := F.series.gradedRepresentation i
abbrev op (i : Fin F.length) := F.series.gradedEndomorphism T F.stable i

/-- A comparison of two filtered operators by an unordered matching of
successive quotients intertwining both the group and the induced operators. -/
structure Matching (H : StableSeries S U) where
  index : Fin F.length ≃ Fin H.length
  iso : ∀ i, (F.piece i).ρ.Equiv (H.piece (index i)).ρ
  compatible : ∀ i, (iso i).toLinearEquiv.conj (F.op i) = H.op (index i)

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem Matching.trace {H : StableSeries S U} (M : F.Matching H)
    (hR : IsAdmissible R.ρ) (hS : IsAdmissible S.ρ) :
    twistedDistribution μ R.ρ hR T = twistedDistribution μ S.ρ hS U := by
  obtain ⟨h,he⟩ := twistedDistributionFiltrationAdditivity μ F.series hR T F.stable
  obtain ⟨k,ke⟩ := twistedDistributionFiltrationAdditivity μ H.series hS U H.stable
  rw [he,ke]
  refine Fintype.sum_equiv M.index _ _ fun i => ?_
  change twistedDistribution μ _ (h i) (F.op i) = twistedDistribution μ _ (k _) (H.op _)
  rw [← M.compatible i, twistedDistribution_eq_of_equivalent μ (h i)]

end StableSeries

/-- A decomposition of a single graded piece. The operator maps each
summand into its partner under an involution. -/
structure GeometricLayer (R : Rep.{v} ℂ G) (T : Module.End ℂ R) where
  J : Type
  finite : Fintype J
  summand : J → Rep.{v} ℂ G
  inc : ∀ j, (summand j).ρ.IntertwiningMap R.ρ
  proj : ∀ j, R.ρ.IntertwiningMap (summand j).ρ
  retract : ∀ j v, proj j (inc j v) = v
  disjoint : ∀ j k, k ≠ j → ∀ v, proj j (inc k v) = 0
  total : ∑ j, (inc j).toLinearMap ∘ₗ (proj j).toLinearMap = LinearMap.id
  partner : J → J
  involutive : Function.Involutive partner
  moves : ∀ j v, ∃ w, T (inc j v) = inc (partner j) w

attribute [instance] GeometricLayer.finite

namespace GeometricLayer
variable (L : GeometricLayer R T)

abbrev Fixed := {j : L.J // L.partner j = j}

def diagonal (j : L.J) : Module.End ℂ (L.summand j) :=
  (L.proj j).toLinearMap ∘ₗ T ∘ₗ (L.inc j).toLinearMap

theorem diagonal_zero (j : L.J) (h : L.partner j ≠ j) : L.diagonal j = 0 := by
  ext v
  obtain ⟨w, hw⟩ := L.moves j v
  change L.proj j (T (L.inc j v)) = 0
  rw [hw,L.disjoint j _ h]

variable [TopologicalSpace G]

theorem admissible (h : IsAdmissible R.ρ) (j : L.J) : IsAdmissible (L.summand j).ρ :=
  isAdmissible_of_injective (L.inc j) (Function.LeftInverse.injective (L.retract j)) h

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem trace (h : IsAdmissible R.ρ) (f : SchwartzBruhat G) :
    twistedDistribution μ R.ρ h T f =
      ∑ j : L.Fixed, twistedDistribution μ _ (L.admissible h j) (L.diagonal j) f := by
  rw [twistedDistribution_eq_sum_diagonal μ R.ρ h (fun j => (L.summand j).ρ)
    (L.admissible h) L.inc L.proj L.total T, LinearMap.sum_apply]
  let F := fun j => twistedDistribution μ _ (L.admissible h j) (L.diagonal j) f
  refine Eq.trans (b := ∑ j ∈ univ.filter (fun j => L.partner j = j), F j) ?_
    (sum_subtype _ (fun x => by simp) F)
  symm
  apply sum_subset (filter_subset _ _)
  intro j _ hj
  have hn : L.partner j ≠ j := by simpa using hj
  change twistedDistribution μ _ (L.admissible h j) (L.diagonal j) f = 0
  rw [L.diagonal_zero j hn]
  have hz := twistedDistribution_smul μ _ (L.admissible h j) 0 0
  simp only [zero_smul] at hz
  rw [hz,LinearMap.zero_apply]

end GeometricLayer

/-- Equality by matching the factors of two stable filtrations. -/
def CommonFactors (R : Rep.{v} ℂ G) (T : Module.End ℂ R)
    (S : Rep.{v} ℂ G) (U : Module.End ℂ S) : Prop :=
  ∃ (F : StableSeries R T) (H : StableSeries S U), Nonempty (F.Matching H)

/-- The pieces of the induced Jacquet module arranged in stable layers.
Only fixed summands have to be compared with the original standard module. -/
structure GeometricFiltration (R : Rep.{v} ℂ G) (T : Module.End ℂ R)
    (S : Rep.{v} ℂ G) (U : Module.End ℂ S) (I : Type) where
  F : StableSeries R T
  layer : ∀ i, GeometricLayer (F.piece i) (F.op i)
  index : (Σ i, (layer i).Fixed) ≃ I
  fixed : ∀ i (j : (layer i).Fixed),
    CommonFactors ((layer i).summand j) ((layer i).diagonal j) S U

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem GeometricFiltration.trace {I : Type} [Fintype I]
    (D : GeometricFiltration R T S U I) (hR : IsAdmissible R.ρ)
    (hS : IsAdmissible S.ρ) (f : SchwartzBruhat G) :
    twistedDistribution μ R.ρ hR T f = ∑ _ : I, twistedDistribution μ S.ρ hS U f := by
  obtain ⟨h,he⟩ := twistedDistributionFiltrationAdditivity μ D.F.series hR T D.F.stable
  rw [he,LinearMap.sum_apply,← Equiv.sum_comp D.index (fun _ => twistedDistribution μ S.ρ hS U f),
    Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [(D.layer i).trace μ (h i) f]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨L,H,⟨M⟩⟩ := D.fixed i j
  exact DFunLike.congr_fun (M.trace L μ ((D.layer i).admissible (h i) j) hS) f

end

namespace PairSizes
variable {r n : ℕ} (P : PairSizes n r) (s : Cuts n)

/-- Fixed placements whose dimensions yield this particular sequence of cuts. -/
abbrev AtCut := {y : Σ k : Fin (r+1), Placement r k.val // P.cuts y.2 = s}

theorem contribution_eq (z : ℂ) : P.contribution s z = ∑ _ : P.AtCut s, z := by
  let J := Σ k : Fin (r+1), Placement r k.val
  have hs := sum_subtype (univ.filter (fun y : J => P.cuts y.2 = s))
    (p := fun y => P.cuts y.2 = s) (F := inferInstanceAs (Fintype (P.AtCut s)))
    (fun x => by simp) (fun _ => z)
  rw [← hs,sum_filter,Fintype.sum_sigma]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => ∑ y : Placement r k, if P.cuts y = s then z else 0) (r+1)).symm

end PairSizes

namespace GLComplex
open GeneralLinear Aubert.ActualCutComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {D : E.TopologicalData} {n r : ℕ} (X : GLComplex.{u,v} D n)

/-- Realization of the fixed summands by placements in each stable cut. -/
def Geometric (P : PairSizes n r) : Prop :=
  ∀ s : Cuts n, reflect s = s → Nonempty (GeometricFiltration
    (Rep.of (X.termRep s)) (X.termOp s) (Rep.of (action D X.A)) X.T.toLinearMap (P.AtCut s))

/-- The twisted sign identity from the filtered geometric terms. -/
theorem geometric_sign (B : BlockShape n) (h : X.Supported B)
    (P : PairSizes n r) (d : X.Geometric P) :
    letI := D.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure]
      (hA : IsAdmissible (action D X.A)) (f : SchwartzBruhat (GeneralLinear n E.Carrier)),
    X.traceDiagram.alternating μ (B.length - 1) f =
      (-1 : ℂ)^r * twistedDistribution μ (action D X.A) hA X.T.toLinearMap f := by
  let := D.topology
  intro _ _ _ _ _ _ μ _ hA f
  apply X.standard_sign B h P μ hA f
  intro s hs
  obtain ⟨L⟩ := d s hs
  rw [P.contribution_eq]
  exact L.trace μ (X.term_admissible s) hA f

end GLComplex
end Langlands.Endoscopy.TwistedAubert
