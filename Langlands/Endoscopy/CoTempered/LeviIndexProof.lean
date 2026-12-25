import Langlands.Endoscopy.CoTempered.LeviIndex
import Langlands.Endoscopy.Classification.LocalIndexProof
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Comparing paired extension identities before and after translation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis MeasureTheory BaseChange
open scoped Classical
universe u v w i g r o a

namespace LeviIndex

private theorem move {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (A : Module.End ℂ V)
    (m l : G) (h : A ∘ₗ π m = π l ∘ₗ A) (f : SchwartzBruhat G) :
    twistedDistribution μ π hπ A (Hecke.TestFunction.leftTranslate m f) =
      twistedDistribution μ π hπ (π l ∘ₗ A) f := by
  let T := Character.finiteRankIntegratedAction μ π hπ f
  have e := FiniteRankEnd.trace_comp_of_hasNoetherianRange (T.val ∘ₗ A)
    (T.property.comp_right _) (π m)
  rw [twistedDistribution_apply, twistedDistribution_apply]
  refine Eq.trans ?_ (e.trans ?_)
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    exact LinearMap.ext fun v => Hecke.integratedAction_leftTranslate μ π hπ.1 m f (A v)
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    change T.val ∘ₗ (A ∘ₗ π m) = T.val ∘ₗ (π l ∘ₗ A)
    rw [h]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

private theorem nz (B : PacketTable.{u,v,w,i,g,r,o} K) (G : B.C.G) :
    B.correction G ≠ 0 := by
  unfold PacketTable.correction
  split <;> norm_num

private theorem coeff (h : B.TrivialEndpoint) (G : B.C.G) :
    (↑(B.pointIndex G) : ℂ)⁻¹ = B.correction G * (↑(B.C.kind G).index : ℂ)⁻¹ := by
  rw [(localIndex.{u,v,w,i,g,r,o,0} h).1 G, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (nz B G), one_mul]

set_option maxHeartbeats 1200000 in
theorem pointTrace_original (h : B.TrivialEndpoint) (F : R.LeviFactors p) (w : p.Weyl)
    (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)
    (φ : SchwartzBruhat (R.linear.Levi p)) :
    pointTrace F w s (original R w ε φ) =
      B.correction (B.P p.residual).group * LeviProduct.pairedTrace F w s ε φ := by
  let := F.countGL
  let := F.countRes
  unfold pointTrace LeviProduct.pairedTrace
  rw [coeff h, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  refine congrArg (_ * ·) ?_
  let c := (B.packet p.residual).toSupport j
  let A := R.extension p w ((B.P p.residual).family.centralRelations.mkQ s) c
  exact move ((R.linear.glGroup p).haar.prod (B.group p.residual).haar) (R.linear.inducing p c)
    (R.inducing_admissible p c) A.toLinearMap ((R.lift p w).act.symm (1,ε)) (1,ε)
    (A.toIntertwiningMap.isIntertwining' (1,ε)) φ

private theorem stable (h : B.TrivialEndpoint) (P : ECR.Parameter.{u,v,w,i} B.C)
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) :
    pointStable B P L = B.correction P.group • Generic.tableStable B P L := by
  unfold pointStable Generic.tableStable
  rw [coeff h, mul_smul]

variable (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (s : A (B.P y).I)
    (H : LocalGroup.{g}) (S : Distribution H.X)

private theorem ratio_ne : ratio D y s ≠ 0 :=
  div_ne_zero (nz B _) (mul_ne_zero (nz B _) (nz B _))

set_option maxHeartbeats 1200000 in
theorem pointTarget_ratio (h : B.TrivialEndpoint) (k : SchwartzBruhat (H.X × LeviCycles.Pair D y s)) :
    pointTarget D y s H S (ratio D y s • k) =
      B.correction (B.P y).group * rowTarget D y s H S k := by
  unfold pointTarget rowTarget
  rw [stable h, stable h, Distribution.tensor_smul_left, Distribution.tensor_smul_right,
    Distribution.tensor_smul_right, Distribution.tensor_smul_right, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc]
  congr 1
  unfold ratio PacketTable.tensorRatio
  rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (nz B _) (nz B _))]

private theorem supported_scale {k : SchwartzBruhat (H.X × LeviCycles.Pair D y s)}
    (h : Supported D y s H k) (c : ℂ) : Supported D y s H (c • k) := by
  intro z hz
  apply h z
  change c * k z ≠ 0 at hz
  exact right_ne_zero_of_mul hz

private theorem stable_value (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) (f : B.S.ConnectedTest P.group) :
    Generic.tableStable B P L f.val = B.S.connectedValue P L f := by
  simp only [Generic.tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

set_option maxHeartbeats 1200000 in
private theorem test_sum (g : SchwartzBruhat H.X) {n : ℕ} (k : Fin n → (D.E y s).Tests) :
    Supported D y s H (SchwartzBruhat.tensor g (LeviCycles.sumTest D y s k)) ∧
    rowTarget D y s H S (SchwartzBruhat.tensor g (LeviCycles.sumTest D y s k)) =
      S g * ∑ j, (D.E y s).value (k j) := by
  constructor
  · rintro ⟨z,p,q⟩ hz
    change g z * LeviCycles.sumTest D y s k (p,q) ≠ 0 at hz
    have hn := right_ne_zero_of_mul hz
    unfold LeviCycles.sumTest at hn
    simp only [Submodule.coe_sum, Finset.sum_apply, SchwartzBruhat.tensor_apply] at hn
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨by_contra fun hp => hj (mul_eq_zero_of_left ((k j).1.property p hp) _),
      by_contra fun hq => hj (mul_eq_zero_of_right _ ((k j).2.property q hq))⟩
  · unfold rowTarget LeviCycles.sumTest
    rw [Distribution.tensor_apply_tensor, map_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Distribution.tensor_apply_tensor, stable_value, stable_value]
    rfl

end LeviIndex

open LeviIndex

set_option maxHeartbeats 2400000 in
theorem leviIndex : LeviIndexStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B h D R x p F w s ε H S M N law
  have left := pointTrace_original h F w s ε
  have right := pointTarget_ratio D p.residual s H S h
  have forward : law → ∀ φ k, Supported D p.residual s H k → N φ k →
      LeviProduct.pairedTrace F w s ε φ = rowTarget D p.residual s H S k := by
    intro L φ k hk hm
    have e := L _ _ (supported_scale D p.residual s H hk (ratio D p.residual s)) hm
    rw [left, right] at e
    exact mul_left_cancel₀ (nz B _) e
  refine ⟨left, ⟨forward,?_⟩,?_⟩
  · intro L φ k hk hm
    obtain ⟨f,rfl⟩ := (original R w ε).surjective φ
    let a := ratio D p.residual s
    have he : a • a⁻¹ • k = k := smul_inv_smul₀ (ratio_ne D p.residual s) k
    have hN : N f (a⁻¹ • k) := by
      change M _ (a • a⁻¹ • k)
      rwa [he]
    have e := L f _ (supported_scale D p.residual s H hk a⁻¹) hN
    rw [left, e, ← right, he]
  · intro L φ g n k hm
    obtain ⟨hs,eq⟩ := test_sum D p.residual s H S g k
    exact (forward L φ _ hs hm).trans eq

end Langlands.Endoscopy.CoTempered
