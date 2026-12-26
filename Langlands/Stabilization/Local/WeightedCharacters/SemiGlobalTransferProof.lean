import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalTransfer
import Langlands.Stabilization.Local.WeightedCharacters.ArthurTrickProof
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalProof
import Langlands.Stabilization.Local.WeightedCharacters.PlaceTransferProof

/-! # Semi-global transfer by splitting and local comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset SemiGlobal
open scoped TensorProduct _root_.Topology

universe u v w k r i a b c d e y n p q t x

namespace LocalTransferFamily

variable {σ : Type p} {W : Type w} [Group W] [TopologicalSpace W]
    {Y : Type b} {S : Set (σ → ℂ)}
    {B : LocalCharacter.{u,v,w,r,i,max p b} W ((σ → ℂ) × Y)}
    {I : (σ → ℂ) → Y → B.A.Q →ₗ[ℂ] ℂ}
    (F : LocalTransferFamily.{u,v,w,r,i,a,b,c,d,e,y,n,p,q,x} S B I)

private lemma on_span {g : F.R} (hg : g ∈ Submodule.span ℂ F.generators) :
    ∀ᶠ z in 𝓝 0, z ∈ S → ∀ h f, F.trans z h f g = F.orig z h f g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    filter_upwards [F.near g hg] with z hz hr h f
    have he : z ∈ F.domain g ∩ S := ⟨hz, hr⟩
    rw [F.onTrans g hg z he h f, F.onOrig g hg z he h f, ArthurTerm.eq]
  | zero => exact Eventually.of_forall fun z _ h f => by rw [map_zero, map_zero]
  | add g g' _ _ ih ih' =>
    filter_upwards [ih, ih'] with z hz hz' hr h f
    rw [map_add, map_add, hz hr, hz' hr]
  | smul a g _ ih =>
    filter_upwards [ih] with z hz hr h f
    rw [map_smul, map_smul, hz hr]

private lemma uniform (hχ : ∀ t, ‖(F.χ t : ℂ)‖ = 1) :
    ∀ᶠ z in 𝓝 0, z ∈ S → ∀ h f, B.endoscopic f (z, h) = I z h f := by
  filter_upwards [F.on_span (F.decompose hχ)] with z hz hr h f
  rw [← F.endoscopic z hr, ← F.ordinary z hr, hz hr]

end LocalTransferFamily

namespace PlaceCharacter

variable {W : Type k} [Group W] [TopologicalSpace W]
    {ι : Type t} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    {Λ : ι → Type x} {Y : ι → Type b} {δ : (∀ v, Λ v) → ℝ}
    (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y δ)
    {H : Type y} [MeasurableSpace H] (μ : Measure H) (height : H → ∀ v, Y v)

omit [MeasurableSpace H] in
private lemma tensor (l : {l // δ l ≠ 0}) (h : H)
    (I : ∀ v, (D.localAt v (l.val v)).A.Q →ₗ[ℂ] ℂ)
    (he : ∀ v f, (D.localAt v (l.val v)).endoscopic f (height h v) = I v f)
    (q : ⨂[ℂ] v, (D.localAt v (l.val v)).A.Q) :
    (D.slice l).Q.sum (fun s => (D.slice l).X.e (δ l.val) s *
      evaluate (fun v => (D.localAt v (l.val v)).stable (height h v)
        ((D.slice l).X.project s v))
        (PiTensorProduct.map (fun v => (D.localAt v (l.val v)).transfer
          ((D.slice l).X.project s v)) q)) = (δ l.val : ℂ) * evaluate I q := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    let F := fun v => (D.localAt v (l.val v)).value (f v) (height h v)
    have hv := (placeTransfer.{k,t,w,y} (D.slice l).X).2.2.1 (δ l.val) F
    change _ = (δ l.val : ℂ) * ∏ v, (D.localAt v (l.val v)).endoscopic (f v) (height h v) at hv
    simp_rw [he] at hv
    simp only [CentreTranslates.sum, map_smul, smul_eq_mul, PiTensorProduct.map_tprod,
      evaluate, PiTensorProduct.lift.tprod, mul_left_comm _ a, ← mul_sum]
    exact congrArg (a * ·) hv
  | add q r hq hr =>
    simp only [CentreTranslates.sum, map_add, mul_add, sum_add_distrib] at *
    rw [hq, hr]

private lemma integrate_slice (l : {l // δ l ≠ 0}) (f : D.A.Q)
    (I : H → ∀ v, (D.localAt v (l.val v)).A.Q →ₗ[ℂ] ℂ)
    (he : ∀ h v x, (D.localAt v (l.val v)).endoscopic x (height h v) = I h v x)
    (ht : D.Compatible f) (hc : D.Converges μ height f) :
    (D.slice l).Q.sum (fun s => (D.slice l).X.e (δ l.val) s *
      ∫ h, D.term height l s (fun j => D.transfer j f) h ∂μ) =
    (δ l.val : ℂ) * ∫ h, evaluate (I h) (D.constant l f) ∂μ := by
  have hi (s : ↥(D.slice l).Q.S) := ((hc l s).const_mul ((D.slice l).X.e (δ l.val) s)).const_mul
    (((D.slice l).Q.G s).weight (D.slice l).Q.M)
  unfold CentreTranslates.sum
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum univ (fun s _ => hi s)]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => by
    simp only [term, ht l]
    exact D.tensor height l h (I h) (he h) (D.constant l f)

private lemma reindex [∀ v, Fintype (Λ v)] (f : D.A.Q) :
    D.endoscopic μ height f = ∑ l : {l // δ l ≠ 0}, (D.slice l).Q.sum (fun s =>
      (D.slice l).X.e (δ l.val) s * ∫ h, D.term height l s (fun j => D.transfer j f) h ∂μ) := by
  unfold endoscopic CentreTranslates.sum transferred stable
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [← sum_fiberwise univ (D.slice l).parent]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s hs => ?_
  have he := (mem_filter.mp hs).2
  subst j
  rw [(D.slice l).bottom, (D.slice l).upper]

end PlaceCharacter

namespace PlaceComparison

variable {σ : Type p} {A : Tests.{u,v}} {S : Set (σ → ℂ)}
    (Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A S)

private lemma local_eq (hχ : Q.UnitaryCentre) :
    ∀ᶠ z in 𝓝 0, z ∈ S → Q.LocalEquality z := by
  have h : ∀ᶠ z in 𝓝 0, ∀ v l, z ∈ S → ∀ h f,
      (Q.D.localAt v l).endoscopic f (z, h) = Q.I z v h l f :=
    eventually_all.mpr fun v => eventually_all.mpr fun l => (Q.family v l).uniform (hχ v l)
  filter_upwards [h] with z hz hr v l
  exact hz v l hr

private lemma compare (z : σ → ℂ) (hz : z ∈ S) (he : Q.LocalEquality z) :
    Q.endoscopic z = Q.ordinary z := by
  funext f
  have hI := ((semiGlobal Q.P Q.T Q.C Q.L Q.split).2.2 Q.μ
    (fun h v => Q.J z v (Q.height h v)) (fun h v => Q.I z v (Q.height h v)) (Q.J₀ z) (Q.I₀ z)
    (fun h v => Q.recLocal z hz v (Q.height h v)) (Q.recGlobal z hz) (Q.integrable z hz)
    (Q.formula z hz) Q.g (Q.src f)).1
  rw [ordinary, hI, endoscopic, Q.D.reindex,
    ← Fintype.sum_subtype_add_sum_subtype (fun l => Q.P.d Q.g l ≠ 0)]
  rw [sum_eq_zero (s := univ (α := {l // ¬ Q.P.d Q.g l ≠ 0})) (fun l _ => by
    rw [not_not.mp l.property, Complex.ofReal_zero, zero_mul]), add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [← Q.constant l f]
  exact Q.D.integrate_slice Q.μ (fun h v => (z, Q.height h v)) l (Q.tgt f)
    (fun h v => Q.I z v (Q.height h v) (l.val v))
    (fun h v => he v (l.val v) (Q.height h v)) (Q.compatible f) (Q.converges z hz f)

end PlaceComparison

open PlaceComparison

theorem semiGlobalTransfer : SemiGlobalTransferStatement.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} := by
  intro σ _ A S
  refine ⟨fun Q => ⟨Q.compare, Q.local_eq⟩, ?_⟩
  intro κ _ Q c hχ E I
  have h : ∀ᶠ z in 𝓝 0, ∀ j, z ∈ S → (Q j).LocalEquality z :=
    eventually_all.mpr fun j => (Q j).local_eq (hχ j)
  have he : ∀ᶠ z in 𝓝 0, z ∈ S → E z = I z := by
    filter_upwards [h] with z hz hr
    funext f
    exact sum_congr rfl fun j _ => congrArg (c j * ·)
      (congrFun ((Q j).compare z hr (hz j hr)) f)
  have ht (τ : A.Q →ₗ[ℂ] ℂ) : Extends S E τ ↔ Extends S I τ := by
    apply forall_congr'
    intro f
    apply tendsto_congr'
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [he] with z hz hr
    exact congrFun (hz hr) f
  refine ⟨?_, ht, ?_⟩
  · obtain ⟨U, hu, ho, h0⟩ := mem_nhds_iff.mp he
    exact ⟨U, ho.mem_nhds h0, ho, fun z hz => hu hz.1 hz.2⟩
  · intro hs τ ρ hτ hρ
    have := mem_closure_iff_nhdsWithin_neBot.mp hs
    exact LinearMap.ext fun f => tendsto_nhds_unique ((ht τ).mp hτ f) (hρ f)

end Langlands.Stabilization.Local.WeightedCharacters
