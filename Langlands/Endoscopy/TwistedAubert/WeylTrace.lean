import Langlands.Endoscopy.TwistedAubert.CutRows
import Langlands.Endoscopy.TwistedAubert.PairedTrace
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient

/-! # The twisted standard module sign from paired geometric quotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric BaseChange MeasureTheory HarmonicAnalysis Finset
open scoped Classical

universe u v
variable {n r : ℕ} {B C : BlockShape n} {u₀ : Equiv.Perm (Fin n)}
  {G : Type u} [Group G] {R S : Rep.{v} ℂ G} {T : Module.End ℂ R} {U : Module.End ℂ S}

def whole (w : MinimalRepresentatives B C) : Prop :=
  blockWeyl B ⊓ (blockWeyl C).comap (MulAut.conj w.val).toMonoidHom = blockWeyl B

/-- An ordinary filtration with grades indexed by all minimal representatives.
The paired comparisons are on the common domains of the quotient maps. -/
structure WeylFlag (R : Rep.{v} ℂ G) (T : Module.End ℂ R)
    (S : Rep.{v} ℂ G) (U : Module.End ℂ S) (B C : BlockShape n)
    (u₀ : Equiv.Perm (Fin n)) where
  length : ℕ
  piece : Fin length → Rep.{v} ℂ G
  flag : PairedFlag T (fun i => ↥(piece i))
  actions : flag.Actions R.ρ (fun i => (piece i).ρ)
  index : Fin length ≃ MinimalRepresentatives B C
  exchange : ∀ i, weylDoubleCoset B C (index (flag.partner i)) =
    DoubleCoset.mk (blockWeyl C) (blockWeyl B) (Fin.revPerm * (index i).val * u₀⁻¹)
  proper : ∀ i, ¬whole (index i) → Subsingleton (piece i)
  fixed : ∀ i : flag.Fixed, whole (index i.val) →
    CommonFactors (piece i.val) (flag.fixedAction i) S U

namespace WeylFlag
variable (L : WeylFlag R T S U B C u₀)

abbrev Surviving := {i : L.flag.Fixed // whole (L.index i.val)}

def cells :
    L.Surviving ≃ {w : WholeCell B C // weylDoubleCoset B C w.val =
      DoubleCoset.mk (blockWeyl C) (blockWeyl B) (Fin.revPerm * w.val.val * u₀⁻¹)} where
  toFun i := ⟨⟨L.index i.val.val,i.property⟩,by
    have he := L.exchange i.val.val
    rw [i.val.property] at he
    exact he⟩
  invFun w := ⟨⟨L.index.symm w.val.val,by
    apply L.index.injective
    apply weylDoubleCoset_injective
    rw [L.exchange,L.index.apply_symm_apply]
    exact w.property.symm⟩,by
      change whole (L.index (L.index.symm w.val.val))
      rw [L.index.apply_symm_apply]
      exact w.val.property⟩
  left_inv i := Subtype.ext (Subtype.ext (L.index.symm_apply_apply _))
  right_inv w := Subtype.ext (Subtype.ext (L.index.apply_symm_apply _))

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]

theorem admissible (hR : IsAdmissible R.ρ) (i : Fin L.length) :
    IsAdmissible (L.piece i).ρ := by
  have hc (H : OpenSubgroup G) : ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ H := by
    obtain ⟨K,hK,hKH⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 (H : Set G) H.mem_nhds_one
    exact ⟨K,hK,hKH⟩
  let M : Subrepresentation R.ρ :=
    { toSubmodule := L.flag.F (i.val+1)
      apply_mem_toSubmodule := L.actions.stable _ }
  have hm : IsAdmissible M.toRepresentation :=
    isAdmissible_of_injective
      { toLinearMap := M.toSubmodule.subtype
        isIntertwining' _ := rfl } Subtype.val_injective hR
  let p : M.toRepresentation.IntertwiningMap (L.piece i).ρ :=
    { toLinearMap := L.flag.p i ∘ₗ M.toSubmodule.subtype
      isIntertwining' g := LinearMap.ext fun x => L.actions.quotient i g x.val x.property }
  apply isAdmissible_of_surjective_coefficients hc p _ hm
  intro w
  obtain ⟨x,hx,hp⟩ := L.flag.onto i w
  exact ⟨⟨x,hx⟩,hp⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem trace (hR : IsAdmissible R.ρ) (hS : IsAdmissible S.ρ) (f : SchwartzBruhat G) :
    twistedDistribution μ R.ρ hR T f =
      ∑ _ : L.Surviving, twistedDistribution μ S.ρ hS U f := by
  let F := fun i : L.flag.Fixed => twistedDistribution μ (L.piece i.val).ρ
    (L.admissible hR i.val) (L.flag.fixedAction i) f
  rw [PairedFlag.trace L.actions μ hR f (fun i => L.admissible hR i.val)]
  calc
    ∑ i, F i = ∑ i ∈ univ.filter (fun i => whole (L.index i.val)), F i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      have hn : ¬whole (L.index i.val) := by simpa using hi
      let := L.proper i.val hn
      unfold F
      rw [twistedDistribution_apply]
      exact (congrArg FiniteRankEnd.trace (Subsingleton.elim _ 0)).trans (map_zero _)
    _ = ∑ i : L.Surviving, F i.val := sum_subtype _ (fun _ => by simp) F
    _ = _ := by
      apply sum_congr rfl
      intro i _
      obtain ⟨P,Q,⟨M⟩⟩ := L.fixed i.val i.property
      exact DFunLike.congr_fun (M.trace P μ (L.admissible hR _) hS) f

end WeylFlag

namespace GLComplex
open Aubert.ActualCutComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {D : E.TopologicalData} (X : GLComplex.{u,v} D n)
  {P : PairSizes n r} {σ : Equiv.Perm (Fin B.length)}

/-- Comparisons of the geometric lemma quotients at each stable standard Levi. -/
def WeylFlags (B : BlockShape n) (u₀ : Equiv.Perm (Fin n)) : Prop :=
  ∀ s : Cuts n, reflect s = s → Nonempty (WeylFlag
    (Rep.of (X.termRep s)) (X.termOp s) (Rep.of (action D X.A)) X.T.toLinearMap B (shape s) u₀)

theorem weyl_sign (h : X.Supported B) (L : ColumnOrbits B σ P)
    (hu : ∀ a, blockIndex B (u₀ a) = σ (blockIndex B a)) (H : X.WeylFlags B u₀) :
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
  obtain ⟨F⟩ := H s hs
  rw [P.contribution_eq,← Equiv.sum_comp (F.cells.trans (L.fixedStandard s hs u₀ hu))
    (fun _ => twistedDistribution μ (action D X.A) hA X.T.toLinearMap f)]
  exact F.trace μ (X.term_admissible s) hA f

end GLComplex
end Langlands.Endoscopy.TwistedAubert
