import Langlands.Endoscopy.Classification.OrderedRegular
import Langlands.Endoscopy.Classification.OrderedMatchingProof
import Langlands.Endoscopy.Classification.OrderedProjectionProof
import Langlands.Endoscopy.Transfer.ConstantTerm
import Langlands.Endoscopy.Classification.OrderedOrbitalProof
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal
import Langlands.Endoscopy.SimultaneousTransfer.StrongDensity
import Langlands.Endoscopy.Transfer.MatchingProof

/-! # Density and the ordered grid span from auxiliary regular evaluations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
open Packet HarmonicAnalysis SimultaneousTransfer
open scoped PointInstances CategoryTheory.MonObj
universe u v w i g r o a b z c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)

/-- The mixed rows may be read on the auxiliary regular set even when
they are not regular for the ambient group. -/
theorem denseRows_of_mixed
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V} (C : Y.GroupChart m)
    (mixed : ∀ i j, ∃ (p : Regular V.φ) (c : ℂ), ∀ t,
      Y.grid (pair t) i j = c * V.tests.orbital p (C.target t)) : Y.DenseRows := by
  intro i j
  obtain ⟨p, c, eq⟩ := mixed i j
  let read : Regular V.φ → (D.E x s).Tests → ℂ := fun z t => c * V.tests.orbital z (C.target t)
  have lc : Transfer.StableLocal V :=
    stableLocal V.H V.J V.θ V.φ V.E V.S V.coherent V.tori V.s
  have cont : Continuous read :=
    continuous_pi fun t => continuous_const.mul (lc (C.target t)).continuous
  have dense := strongDensity X.G V.H V.J X.α V.θ V.φ m.N V.E X.D.reductive X.D.finiteOrder
  rw [show (fun t => Y.grid (pair t) i j) = read p from funext eq]
  refine map_mem_closure cont (dense p) ?_
  intro z hz
  let δ : m.N.rows V.E := ⟨z, hz⟩
  let d := sqrtDiscriminant V.θ (V.E.project z.val)
  refine ⟨C.classes.row δ, c * d / (C.classes.scale δ : ℂ), ?_⟩
  funext t
  -- We need only the target identity, so we may use the supported zero source test.
  have hs : B.S.Support (B.P x) s 0 := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hv := ((LocalGroup.OrderedOrbits.orderedOrbital C.classes
    (C.onSource 0 hs) (C.onTarget t)).1 δ).2
  have eqv := (Transfer.matching X.G V.H V.J X.α V.θ V.φ m.N X.D V.E V.S m.A m.measures).2.2
    X.d V.s (fun δ => NormData.consistent (m.reps δ))
  have hval := (eqv.1 δ (m.reps δ) (V.S.representatives δ.val) (C.source 0) (C.target t)).1
  change c * (V.S.tests V.s).orbital δ.val (C.target t) =
    c * d / (C.classes.scale δ : ℂ) * Y.groupOrbits.target (C.classes.row δ) (pair t)
  rw [hval, hv, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (C.classes.scale δ).ne_zero]

/-- An algebraic span of the supported source tests with a single matching
pair suffices. Each generator can use its own pair. -/
theorem gridSpan_of_source (hr : Y.Realizes) (hd : Y.DenseRows)
    (gen : ∀ f, B.S.Support (B.P x) s f →
      f ∈ Submodule.span ℂ {g : SchwartzBruhat (B.group x).X |
        B.S.Support (B.P x) s g ∧ ∃ t, (D.E x s).Matches g t}) : Y.GridSpan := by
  let S : SchwartzBruhat (B.group x).X →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ) :=
    LinearMap.pi fun δ => (B.group x).orbital (Y.groupOrbits.source δ)
  let T : ProductTest D x s →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ) :=
    LinearMap.pi Y.groupOrbits.target
  let G : ProductTest D x s →ₗ[ℂ] Y.Grid :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      Distribution.tensor ((B.group (D.choice x s).pos.key).orbital (Y.groupOrbits.pos i))
        ((B.group (D.choice x s).neg.key).orbital (Y.groupOrbits.neg j))
  let V := Submodule.span ℂ {M | (∃ h ∈ connectedProducts D x s, Y.grid h = M) ∧
    (Y.Rectangular M ∨ Y.Exchange M)}
  let P := connectedProducts D x s ⊓ V.comap G
  -- Each source generator has the same orbital values as the diagonal of a grid in V.
  have le : Submodule.span ℂ {g : SchwartzBruhat (B.group x).X |
      B.S.Support (B.P x) s g ∧ ∃ t, (D.E x s).Matches g t} ≤ (P.map T).comap S := by
    apply Submodule.span_le.mpr
    rintro f ⟨hf, t, ht⟩
    have hm := (hr f hf t).mp ht
    have hp : pair t ∈ connectedProducts D x s := Submodule.subset_span ⟨t, rfl⟩
    have rect : Y.Rectangular (Y.grid (pair t)) := by
      intro i j
      let z := Y.grid (pair t) i j
      refine ⟨z • f, ?_, ?_⟩
      · intro ho
        constructor
        · intro h u hu
          change z * f u = 0
          rw [(hf ho).1 h u hu, mul_zero]
        · intro h u hu
          change z * f u = 0
          rw [(hf ho).2 h u hu, mul_zero]
      · intro δ
        rw [map_smul, smul_eq_mul, hm δ]
        change Y.grid (pair t) i j * Y.grid (pair t) δ δ = _
        simp only [grid, pair, Distribution.tensor_apply_tensor]
        ring
    exact ⟨pair t, ⟨hp, Submodule.subset_span ⟨⟨_, hp, rfl⟩, Or.inl rect⟩⟩, (funext hm).symm⟩
  rintro k hk ⟨f, hf, hk'⟩
  obtain ⟨w, ⟨hw, hv⟩, he⟩ := le (gen f hf)
  have he' : T w = T k := he.trans (funext hk')
  have hz : G (w - k) = 0 := DenseRows.separates Y hd _ ((connectedProducts D x s).sub_mem hw hk)
    fun δ => congrFun (show T (w - k) = 0 by rw [map_sub, sub_eq_zero, he']) δ
  rw [map_sub, sub_eq_zero] at hz
  change G k ∈ V
  rw [← hz]
  exact hv

end Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
universe u v w i g r o a b z c d

/-- Mixed regular evaluations give density, and generation in any reference
chart for the same matching relation then gives the grid span. -/
theorem orderedRegular : OrderedRegularStatement.{u,v,w,i,g,r,o,a,b,z,c,d} := by
  intro W _ _ K B D x s Y F _ _ _ _ _ X V m C mixed
  have dense := Y.denseRows_of_mixed C mixed
  refine ⟨dense, ?_⟩
  intro R gen
  have real := (orderedMatching.{u,v,w,i,g,r,o,a,b,0} LocalGroup.OrderedOrbits.orderedOrbital
    Transfer.matching (F := F) Y).1 C
  apply Y.gridSpan_of_source real dense
  intro f hf
  refine Submodule.span_mono ?_ (R.generates gen hf)
  rintro g ⟨hg, t, ht, _⟩
  exact ⟨hg, t, ht⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers
