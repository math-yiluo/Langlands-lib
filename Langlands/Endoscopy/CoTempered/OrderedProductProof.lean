import Langlands.Endoscopy.CoTempered.OrderedProduct
import Langlands.Endoscopy.CoTempered.LeviIndexProof

/-! # Constructing the ordered Levi comparison from a product match -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable.Transfers
open LeviIndex Tempered MeasureTheory QuotientIntegration TraceFormula
universe u v k i g r o a d b m

namespace OrderedProduct

section Integral
attribute [local instance] Tempered.quotientMeasurable Tempered.quotientBorel

private def orbitMap {G : Type m} [Group G] [TopologicalSpace G]
    (θ : G →* G) (δ : G) : SchwartzBruhat G →ₗ[ℂ]
    (LeftQuotient (twistedCentralizer θ δ) → ℂ) where
  toFun f := twistedOrbitFunction θ δ f
  map_add' f h := by
    funext q
    induction q using Quotient.inductionOn with | h x => rfl
  map_smul' c f := by
    funext q
    induction q using Quotient.inductionOn with | h x => rfl

variable {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (H i)}
    [∀ i, (μ i).IsHaarMeasure] {θ : ∀ i, H i →* H i}
    (hθ : ∀ i, Continuous (θ i)) (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ) (γ : ∀ i, Γ i)

omit [DecidableEq ι] in
include hθ in
private theorem orbitIntegrable (r : ∀ i, L.R i (γ i)) (f : SchwartzBruhat (∀ i, H i)) :
    Integrable (orbitMap (piTwist θ) (fun i => L.point i (γ i) (r i)) f)
      (L.atTuple γ r).quotient := by
  have hf : f ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := H))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨t, rfl⟩ := hx
    exact (piTwistedOrbitalIntegral μ θ (piTwist θ) hθ (fun _ _ => rfl)
      (fun i => L.point i (γ i) (r i))
      (fun i => (L.atPoint i (γ i) (r i)).center) (L.atTuple γ r).center
      (fun i => (L.atPoint i (γ i) (r i)).quotient) (L.atTuple γ r).quotient
      (fun i => (L.atPoint i (γ i) (r i)).compatible) (L.atTuple γ r).compatible
      (L.product γ r) (fun i => t i) (fun i => SchwartzBruhat.continuous (t i))
      (fun i => L.integrable i (γ i) (r i) (t i))).1
  | zero => rw [map_zero]; exact integrable_zero _ _ _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul c x _ hx => rw [map_smul]; exact hx.smul c

private def productDistribution (hθ : ∀ i, Continuous (θ i))
    (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ) (γ : ∀ i, Γ i) : Distribution (∀ i, H i) where
  toFun := L.productSum γ
  map_add' f h := by
    unfold LeviOrbitFamily.productSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add]
    congr 1
    let A := orbitMap (piTwist θ) (fun i => L.point i (γ i) (r i))
    change (∫ q, A (f + h) q ∂(L.atTuple γ r).quotient) = _
    rw [map_add]
    exact integral_add' (orbitIntegrable hθ L γ r f) (orbitIntegrable hθ L γ r h)
  map_smul' c f := by
    change L.productSum γ (c • f) = c * L.productSum γ f
    unfold LeviOrbitFamily.productSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm c]
    congr 1
    let A := orbitMap (piTwist θ) (fun i => L.point i (γ i) (r i))
    change (∫ q, A (c • f) q ∂(L.atTuple γ r).quotient) = _
    rw [map_smul]
    simp only [Pi.smul_apply, integral_smul]
    rfl

end Integral

open scoped Classical

private def flatten {J : Type} (I : J → Type) (P : J → Type g) [∀ j, TopologicalSpace (P j)] :
    (∀ j, I j → P j) ≃ₜ (∀ t : Sigma I, P t.1) where
  toFun f t := f t.1 t.2
  invFun f j l := f ⟨j, l⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun t => (continuous_apply t.2).comp (continuous_apply t.1)
  continuous_invFun := continuous_pi fun j => continuous_pi fun l => continuous_apply (⟨j,l⟩ : Sigma I)

private theorem entryChart {B : Type*} {X : B → Type g} [∀ b, TopologicalSpace (X b)]
    (θ : ∀ b, X b → X b) {b c : B} (h : b = c) (e : ZMod 2)
    (hc : Continuous (θ c)) (hi : Function.Involutive (θ c)) :
    ∃ E : X b ≃ₜ X c, ∀ y, E y = SignedTensor.entry θ h e y := by
  subst c
  by_cases he : e = 0
  · exact ⟨Homeomorph.refl _, fun y => by simp [SignedTensor.entry, flipBy, he]⟩
  · let E : X b ≃ₜ X b :=
      { toFun := θ b, invFun := θ b, left_inv := hi, right_inv := hi,
        continuous_toFun := hc, continuous_invFun := hc }
    exact ⟨E, fun y => by change θ b y = _; simp [SignedTensor.entry, flipBy, he]⟩

private theorem entryTest {B : Type*} {X : B → Type g} [∀ b, TopologicalSpace (X b)]
    (θ : ∀ b, X b → X b) (f : ∀ b, SchwartzBruhat (X b)) {b c : B} (h : b = c)
    (e : ZMod 2) (hc : ∀ z, f c (θ c z) = f c z) (y : X b) :
    f c (SignedTensor.entry θ h e y) = f b y := by
  subst c
  by_cases he : e = 0 <;> simp [SignedTensor.entry, flipBy, he, hc]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {D : B.Transfers.{u,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {U : R.linear.Twists p} {w : p.Weyl} {s : A (B.P p.residual).I}
    (T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w)

private theorem continuous_twist (hl : R.SignedLifts p U) (j : Fin p.t) :
    Continuous (U.θ (p.gl j)) := by
  let w : p.Weyl := ⟨fun _ => 1, Equiv.refl _, fun _ => rfl⟩
  let ι : R.linear.points (p.gl j) → R.linear.tuples p :=
    Pi.mulSingle (M := fun i => R.linear.points (p.gl i)) j
  have hι : Continuous ι := continuous_mulSingle (A := fun i => R.linear.points (p.gl i)) j
  have h : (fun y => ((R.lift p w).act (ι y, 1)).1 j) = ⇑(U.θ (p.gl j)) := by
    funext y
    rw [hl]
    change flipBy (U.θ (p.gl j)) 1 (ι y j) = _
    simp [ι, flipBy]
  rw [← h]
  exact (continuous_apply j).comp ((R.lift p w).act.continuous.comp
    (hι.prodMk continuous_const)).fst

private theorem chart (hl : R.SignedLifts p U) (hi : ∀ j, Function.Involutive (U.θ (p.gl j))) :
    ∃ e, Reads (R := R) T e := by
  let P := fun j => R.linear.points (p.gl (T.C.pos ⟨j,0⟩))
  let Q := fun j => R.linear.points (p.gl j)
  let I := fun j => Fin (T.C.m j + 1)
  have hex : ∀ t : Sigma I, ∃ E : P t.1 ≃ₜ Q (T.C.pos t), ∀ y,
      E y = SignedTensor.entry (fun b => ⇑(U.θ b)) (T.label t.1 t.2).symm
        (T.C.change t.1 t.2) y := fun t =>
    entryChart (fun b => ⇑(U.θ b)) (T.label t.1 t.2).symm (T.C.change t.1 t.2)
      (continuous_twist hl (T.C.pos t)) (hi (T.C.pos t))
  choose E hE using hex
  let A := Homeomorph.piCongrRight fun j => (T.α j).toHomeomorph
  let C := ((A.trans (flatten I P)).trans (Homeomorph.piCongrRight E))
  refine ⟨C.trans (Homeomorph.piCongrLeft (Y := Q) T.C.pos), ?_⟩
  intro z j l
  rw [Homeomorph.trans_apply, Homeomorph.piCongrLeft_apply_apply]
  exact hE ⟨j,l⟩ (T.α j (z j) l)

private theorem readTensor {e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p}
    (he : Reads (R := R) T e) (f : SignedGLTest.Tests R.linear)
    (hf : ∀ j y, f (p.gl j) (U.θ (p.gl j) y) = f (p.gl j) y) :
    Hecke.TestFunction.pullback e (SignedGLTest.tensor p f) = SchwartzBruhat.piTensor (T.cycleTest f) := by
  ext z
  change (∏ j, f (p.gl j) (e z j)) =
    ∏ j, ∏ l, f (p.gl (T.C.pos ⟨j,0⟩)) (T.α j (z j) l)
  rw [← Fintype.prod_sigma (fun t : Σ j, Fin (T.C.m j + 1) =>
    f (p.gl (T.C.pos ⟨t.1,0⟩)) (T.α t.1 (z t.1) t.2))]
  symm
  refine Fintype.prod_equiv T.C.pos _ _ ?_
  rintro ⟨j,l⟩
  rw [he]
  exact (entryTest (fun b => ⇑(U.θ b)) f (T.label j l).symm (T.C.change j l)
    (hf (T.C.pos ⟨j,l⟩)) (T.α j (z j) l)).symm

private theorem entryOne {B : Type*} {X : B → Type g} [∀ b, Group (X b)]
    (θ : ∀ b, MulAut (X b)) {b c : B} (h : b = c) (e : ZMod 2) :
    SignedTensor.entry (fun b => ⇑(θ b)) h e 1 = 1 := by
  subst c
  simp [SignedTensor.entry, flipBy]

private theorem original_source (hl : R.SignedLifts p U) (w : p.Weyl) (ε : (B.group p.residual).X)
    (f : SchwartzBruhat (R.linear.tuples p)) (h : SchwartzBruhat (B.group p.residual).X) :
    original R w ε (LeviProduct.source (R := R) (p := p) ε f h) = SchwartzBruhat.tensor f h := by
  have he : (R.lift p w).act.symm (1, ε) = (1, ε) := by
    apply (R.lift p w).act.injective
    rw [(R.lift p w).act.apply_symm_apply, hl]
    refine Prod.ext ?_ rfl
    funext j
    exact (entryOne U.θ (SignedTensor.source w.preserves j) (w.flip j)).symm
  unfold original
  rw [he]
  ext z
  change f ((1 : R.linear.tuples p)⁻¹ * z.1) * h ((ε⁻¹)⁻¹ * (ε⁻¹ * z.2)) = f z.1 * h z.2
  simp

private theorem target_pullback (y : ∀ j, SchwartzBruhat (T.Y j).X) :
    Hecke.TestFunction.pullback T.β.symm.toHomeomorph (T.targetTest y) = SchwartzBruhat.piTensor y := by
  ext z
  change SchwartzBruhat.piTensor y (T.β (T.β.symm z)) = _
  rw [T.β.apply_symm_apply]

end OrderedProduct

open OrderedProduct
open scoped Classical

set_option maxHeartbeats 3500000 in
/-- The unshifted normalization on product matches suffices for the ordered comparison. -/
theorem orderedProduct : OrderedProductStatement.{u,v,k,i,g,r,o,a,d} := by
  intro W _ _ K B hb D R x p F U hl hi w s Y T
  refine ⟨chart T hl hi, ?_⟩
  intro e he law ε
  let Ξ := (∀ j, T.Γ j) × Y.groupOrbits.Regular
  let L (γ : ∀ j, T.Γ j) := productDistribution T.cont T.O γ
  let M (γ : ∀ j, T.Γ j) := productDistribution (fun _ => continuous_id) T.E γ
  let left (ξ : Ξ) : Distribution (R.linear.Levi p) :=
    (L ξ.1).comp ((Hecke.TestFunction.pullback e).toLinearMap.comp
      ((Distribution.partialApplySnd (OrderedResidual.source Y ξ.2)).comp
        (original R w ε).toLinearMap))
  let right (ξ : Ξ) : Distribution (T.H.X × LeviCycles.Pair D p.residual s) :=
    (M ξ.1).comp ((Hecke.TestFunction.pullback T.β.symm.toHomeomorph).toLinearMap.comp
      (Distribution.partialApplySnd (OrderedResidual.target Y ξ.2)))
  refine ⟨{ T := T, Ξ := Ξ, Λ := fun ξ => LinearMap.proj ξ, left := left, right := right,
            source := ?_, target := ?_, normalization := ?_ }, rfl⟩
  · intro ξ f hf h
    change L ξ.1 (Hecke.TestFunction.pullback e
      (Distribution.partialApplySnd (OrderedResidual.source Y ξ.2)
        (original R w ε (LeviProduct.source (R := R) (p := p) ε (SignedGLTest.tensor p f) h)))) =
      L ξ.1 (SchwartzBruhat.piTensor (T.cycleTest f)) * OrderedResidual.source Y ξ.2 h
    rw [original_source hl, Distribution.partialApplySnd_tensor, map_smul, map_smul,
      readTensor T he f hf, smul_eq_mul, mul_comm]
  · intro ξ y t
    change M ξ.1 (Hecke.TestFunction.pullback T.β.symm.toHomeomorph
      (Distribution.partialApplySnd (OrderedResidual.target Y ξ.2)
        (SchwartzBruhat.tensor (T.targetTest y) t))) =
      M ξ.1 (SchwartzBruhat.piTensor y) * OrderedResidual.target Y ξ.2 t
    rw [Distribution.partialApplySnd_tensor, map_smul, map_smul, target_pullback T,
      smul_eq_mul, mul_comm]
  · intro φ g n k hm
    apply (leviIndex hb F w s ε T.H T.stable (Matches (R := R) T Y e)).2.2 law φ g n k
    intro γ δ
    let h := SchwartzBruhat.tensor g (LeviCycles.sumTest D p.residual s k)
    change ratio D p.residual s * left (γ, δ) φ = right (γ, δ) (ratio D p.residual s • h)
    rw [map_smul, smul_eq_mul, hm]

end Langlands.Endoscopy.CoTempered
