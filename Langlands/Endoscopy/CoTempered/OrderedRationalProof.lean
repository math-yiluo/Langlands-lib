import Langlands.Endoscopy.CoTempered.OrderedRational
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof

/-! # Rational residual slices and cancellation of the common orbital scale -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers HarmonicAnalysis
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedResidual LeviIndex
open MeasureTheory ActionOrbital TraceFormula QuotientIntegration
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u v k i g r o a d b l

namespace OrderedProduct

section Integral
attribute [local instance] Tempered.quotientMeasurable Tempered.quotientBorel

private theorem product_smul {ι : Type l} [Fintype ι] [DecidableEq ι]
    {H : ι → Type g} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (H i)} {θ : ∀ i, H i →* H i}
    (L : Tempered.LeviOrbitFamily.{l,g,d,a} Γ μ θ) (γ : ∀ i, Γ i)
    (c : ℂ) (f : SchwartzBruhat (∀ i, H i)) :
    L.productSum γ (c • f) = c * L.productSum γ f := by
  unfold Tempered.LeviOrbitFamily.productSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let y := fun i => L.point i (γ i) (r i)
  have h : twistedOrbitFunction (piTwist θ) y ⇑(c • f) =
      c • twistedOrbitFunction (piTwist θ) y ⇑f :=
    Tempered.CycleFactorTransfer.twistedOrbitFunction_smul (piTwist θ) y c ⇑f
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, h, mul_left_comm c]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rfl

end Integral

private theorem component_lc (L : LocalGroup.{g}) :
    IsLocallyConstant (fun z : L.X => if z ∈ L.identity then (0 : ZMod 2) else 1) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro z
  by_cases hz : z ∈ L.identity
  · refine ⟨L.identity, L.identity.isOpen, hz, fun y hy => ?_⟩
    simp [hz, show y ∈ L.identity from hy]
  · refine ⟨(L.identity : Set L.X)ᶜ, L.identity.isClosed.isOpen_compl, hz, fun y hy => ?_⟩
    simp [hz, show y ∉ L.identity from hy]

set_option maxHeartbeats 1600000 in
private theorem source_rep {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,r,o} K} {D : B.Transfers.{u,v,k,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    {Y : D.OrderedCuts x s} (C : ProductChart Y m) (f : SchwartzBruhat (B.group x).X) :
    ∃ u : X.tests.Test, C.classes.SourceTest f u := by
  by_cases he : B.C.kind (B.P x).group = .evenO
  · let L := B.group x
    let d := (B.P x).family.det s
    let χ := B.S.component (B.P x).group
    have hc : IsLocallyConstant χ := component_lc L
    let k : SchwartzBruhat L.X := ⟨fun z => if χ z = d then f z else 0,
      hc.comp₂ (SchwartzBruhat.locallyConstant f) (fun c y => if c = d then y else 0),
      (SchwartzBruhat.hasCompactSupport f).mono (by
        intro z hz hzero
        apply hz
        change f.val z = 0 at hzero
        simp [hzero])⟩
    have hk : B.S.Support (B.P x) s k := by
      apply B.S.support_of_component
      intro z hz
      exact ite_eq_right hz
    refine ⟨C.source k, ?_⟩
    intro δ j
    obtain ⟨e, hν, h⟩ := C.onSource k hk δ j
    refine ⟨e, hν, ?_⟩
    let a := (Y.groupOrbits.source (C.classes.row δ)).term j
    have eq : orbitFunction L.identity.toSubgroup a.x f =
        orbitFunction L.identity.toSubgroup a.x k := by
      funext q
      induction q using Quotient.inductionOn with
      | h y =>
        have hy : (y⁻¹ • a.x) ∈ L.identity ↔ a.x ∈ L.identity := by
          change y.val⁻¹ * a.x * (y.val⁻¹)⁻¹ ∈ L.identity ↔ _
          constructor
          · intro ht
            have ht' := L.identity.mul_mem (L.identity.mul_mem y.property ht) (L.identity.inv_mem y.property)
            simpa [mul_assoc] using ht'
          · exact fun ht => L.identity.mul_mem (L.identity.mul_mem (L.identity.inv_mem y.property) ht)
              (L.identity.inv_mem (L.identity.inv_mem y.property))
        have hc' : χ (y⁻¹ • a.x) = d := by
          change B.S.component (B.P x).group _ = (B.P x).family.det s
          rw [← C.points he δ j]
          unfold ECR.Spectrum.component
          exact if_congr hy rfl rfl
        exact (ite_eq_left hc').symm
    intro q
    exact (congrArg (a.weight * ·) (congrFun eq q)).trans (h q)
  · exact ⟨C.source f, C.onSource f (fun h => (he h).elim)⟩

end OrderedProduct

open OrderedProduct

set_option maxHeartbeats 4800000 in
/-- Convert the unshifted Levi matches to rational residual sums in the
cycle coordinates, retaining the original tensor ratio. -/
theorem orderedRational : OrderedRationalStatement.{u,v,k,i,g,r,o,a,d,b} := by
  intro horb W _ _ K B D R x p U w s T F _ _ _ _ _ X V m Y C e φ h hh
  constructor
  · have hs := fun z => source_rep C (SchwartzBruhat.sliceSnd φ (e z))
    have ht (z : ∀ j, (T.Y j).X) : ∃ v : V.tests.Test,
        C.classes.TargetTest (toKeys D p.residual s (SchwartzBruhat.sliceSnd h (T.β.symm z))) v := by
      obtain ⟨v, hv, _⟩ := C.embedding (SchwartzBruhat.sliceSnd h (T.β.symm z))
        (fun q hq => hh (T.β.symm z, q) hq)
      exact ⟨v, hv⟩
    choose u hu using hs
    choose v hv using ht
    exact ⟨u, v, hu, hv⟩
  intro u v huv
  let A := fun δ => Hecke.TestFunction.pullback e
    (Distribution.partialApplySnd (OrderedResidual.source Y δ) φ)
  let E := fun δ => Hecke.TestFunction.pullback T.β.symm.toHomeomorph
    (Distribution.partialApplySnd (OrderedResidual.target Y δ) h)
  let c := fun δ => (C.classes.scale δ : ℂ)
  have hc (δ) : c δ ≠ 0 := (C.classes.scale δ).ne_zero
  have hA (δ) (z : ∀ j, (T.X j).X) : A (C.classes.row δ) z = c δ *
      Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) (u z) :=
    ((horb C.classes (huv.1 z) (huv.2 1)).1 δ).1
  have hE (δ) (z : ∀ j, (T.Y j).X) : E (C.classes.row δ) z = c δ *
      Transfer.stableOrbitalIntegral V.S δ.val (V.S.representatives δ.val) (v z) :=
    ((horb C.classes (huv.1 1) (huv.2 z)).1 δ).2
  have raw (δ) : ∃ f g, RawTests T m δ u v f g := by
    refine ⟨(c δ)⁻¹ • A (C.classes.row δ), (c δ)⁻¹ • E (C.classes.row δ), ?_, ?_⟩
    · intro z
      change (c δ)⁻¹ * A (C.classes.row δ) z = _
      rw [hA, inv_mul_cancel_left₀ (hc δ)]
    · intro z
      change (c δ)⁻¹ * E (C.classes.row δ) z = _
      rw [hE, inv_mul_cancel_left₀ (hc δ)]
  refine ⟨raw, ?_⟩
  have test (δ f g) (hfg : RawTests T m δ u v f g) (γ) :
      ratio D p.residual s * T.O.productSum γ (A (C.classes.row δ)) =
        T.E.productSum γ (E (C.classes.row δ)) ↔
      ratio D p.residual s * T.O.productSum γ f = T.E.productSum γ g := by
    have af : A (C.classes.row δ) = c δ • f := by
      apply Subtype.ext
      funext z
      change A (C.classes.row δ) z = c δ * f z
      rw [hA, hfg.1]
    have eg : E (C.classes.row δ) = c δ • g := by
      apply Subtype.ext
      funext z
      change E (C.classes.row δ) z = c δ * g z
      rw [hE, hfg.2]
    rw [af, eg, product_smul, product_smul, mul_left_comm, mul_right_inj' (hc δ)]
  constructor
  · intro hm δ f g hfg γ
    exact (test δ f g hfg γ).mp (hm γ (C.classes.row δ))
  · intro hm γ y
    obtain ⟨δ, rfl⟩ := C.classes.covers y
    obtain ⟨f, g, hfg⟩ := raw δ
    exact (test δ f g hfg γ).mpr (hm δ f g hfg γ)

end Langlands.Endoscopy.CoTempered
