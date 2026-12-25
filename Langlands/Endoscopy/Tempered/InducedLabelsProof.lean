import Langlands.Endoscopy.Tempered.InducedLabelsStatement
import Langlands.Endoscopy.Tempered.NormalizerCharacterProof
import Langlands.Endoscopy.Classification.TraceScalarProof

/-! # Eigencharacters for the paired self-intertwiners -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet
open PacketTable.Transfers.Operators TraceScalarProof
open scoped Classical

universe u v w i g r o a

namespace InducedLabels

private theorem eigencharacter {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (T : G →* Module.End ℂ V) {v : V} (hv : v ≠ 0)
    (z : G → ℂ) (hz : ∀ n, T n v = z n • v) :
    ∃ χ : G →* ℂ, (∀ n, χ n = z n) ∧ ∀ m n, T m = T n → χ m = χ n := by
  let χ : G →* ℂ :=
    { toFun := z
      map_one' := by
        apply smul_left_injective ℂ hv
        change z 1 • v = (1 : ℂ) • v
        rw [← hz 1, map_one, one_smul]
        rfl
      map_mul' := by
        intro m n
        apply smul_left_injective ℂ hv
        change z (m * n) • v = (z m * z n) • v
        rw [← hz (m * n), map_mul, Module.End.mul_apply, hz n, map_smul, hz m,
          smul_smul, mul_comm] }
  refine ⟨χ, fun _ => rfl, ?_⟩
  intro m n he
  apply smul_left_injective ℂ hv
  change z m • v = z n • v
  rw [← hz, he, hz]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}

private theorem residual_action (H : Laws R p) (d : (B.packet p.residual).Occ)
    (b : (B.P p.residual).family.Full) (f : R.Space p ((B.packet p.residual).toSupport d)) :
    R.pairedOp p ((B.packet p.residual).toSupport d) (p.residualGen (Multiplicative.ofAdd b)) f =
      (B.packet p.residual).pairing d b • f := by
  refine space_ext fun g => ?_
  change (R.extension p 1 b ((B.packet p.residual).toSupport d)).toLinearEquiv
    ((R.normalized p 1 _ f).1.1 g) = (B.packet p.residual).pairing d b • f.1.1 g
  rw [H.unit _ f g, H.residual]

set_option maxHeartbeats 2200000 in
private theorem label (h : N.MultiplicityFree) (S : R.Splitting p N) (H : Laws R p) (j : N.Occ) :
    let c := (B.packet p.residual).toSupport j.1
    ∃! θ : AddChar (B.P x).family.Full ℂ,
      (∀ b, θ (p.blockInclusion.inclusion b) = (B.packet p.residual).pairing j.1 b) ∧
      ∀ n : p.Normalizer,
        ∀ ι : ((B.group x).model (N.label c.val j.2)).representation.IntertwiningMap (R.ind p c),
          ∀ y, R.pairedOp p c n (ι y) = θ (p.componentHom n).toAdd • ι y := by
  intro c
  let L := B.group x
  let τ := (L.model (N.label c.val j.2)).representation
  have : τ.IsIrreducible := model_isIrreducible _ _
  have : Nontrivial (L.model (N.label c.val j.2)) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) τ.asModule
  obtain ⟨y, hy⟩ := exists_ne (0 : L.model (N.label c.val j.2))
  let ι₀ := (S c).inc j.2
  have hy' : ι₀ y ≠ 0 := fun hz => hy (by rw [← (S c).retract j.2 y, show (S c).inc j.2 y = 0 from hz, map_zero])
  have scalar (n : p.Normalizer) : ∃ z : ℂ, ∀ (ι : τ.IntertwiningMap (R.ind p c)) t,
      R.pairedOp p c n (ι t) = z • ι t := by
    obtain ⟨u, rfl⟩ := p.word_surjective n
    refine exists_scalar (S c) (fun k => (N.label c.val k).property)
      (fun _ => model_isIrreducible _ _) ?_ (R.selfMap p u c) j.2
    intro k l hkl he
    exact hkl (h c.val c.property (eq_of_equiv _ _ _ he))
  choose z hz using scalar
  obtain ⟨T, hN, hC⟩ := H.translates c
  let A := action (H.unit c) hN hC (H.multiply c)
  obtain ⟨χ, hχz, hdesc⟩ := eigencharacter A hy' z (fun n => hz n ι₀ y)
  have h₁ (n : p.Normalizer) (hn : R.pairedOp p c n = 1) : χ n = 1 :=
    (hdesc n 1 (hn.trans (map_one A).symm)).trans (map_one χ)
  have hχ (n : p.Normalizer) (ι : τ.IntertwiningMap (R.ind p c)) t :
      R.pairedOp p c n (ι t) = χ n • ι t :=
    (hz n ι t).trans (congrArg (· • ι t) (hχz n).symm)
  obtain ⟨θ, hθ, uniq⟩ := normalizerCharacter p χ (fun σ => h₁ _ (H.permutation c σ))
    (fun k hk => h₁ _ (H.bad c k hk)) (fun k hk l hkl => hdesc _ _ (H.repeated c k hk l hkl))
  have hval (n : p.Normalizer) : θ (p.componentHom n).toAdd = χ n := DFunLike.congr_fun hθ n
  refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
  · intro b
    have hb := hval (p.residualGen (Multiplicative.ofAdd b))
    rw [p.componentHom_residual, toAdd_ofAdd, toAdd_ofAdd] at hb
    rw [hb]
    exact smul_left_injective ℂ hy'
      ((hχ (p.residualGen (Multiplicative.ofAdd b)) ι₀ y).symm.trans
        (residual_action H j.1 b (ι₀ y)))
  · intro n ι t
    exact (hχ n ι t).trans (congrArg (· • ι t) (hval n).symm)
  · rintro ψ ⟨_, hψ⟩
    apply uniq
    apply MonoidHom.ext
    intro n
    exact smul_left_injective ℂ hy' ((hψ n ι₀ y).symm.trans (hχ n ι₀ y))

private theorem assemble {I J T : Type*} (e : I ≃ J) {P : I → T → Prop}
    (key : ∀ j, ∃! t, P j t) : ∃! ℓ : J → T, ∀ j, P j (ℓ (e j)) := by
  let ℓ := fun k => Exists.choose (key (e.symm k))
  refine ⟨ℓ, ?_, ?_⟩
  · intro j
    simp only [ℓ, Equiv.symm_apply_apply]
    exact (Exists.choose_spec (key j)).1
  · intro μ hμ
    funext k
    obtain ⟨j,rfl⟩ := e.surjective k
    simp only [ℓ, Equiv.symm_apply_apply]
    exact (Exists.choose_spec (key j)).2 _ (hμ j)

end InducedLabels

theorem inducedLabels : InducedLabelsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p N h S H
  exact InducedLabels.assemble N.matchOcc (InducedLabels.label h S H)

end Langlands.Endoscopy.Tempered
