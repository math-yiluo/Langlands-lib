import Langlands.Endoscopy.CoTempered.GoodPartMarked
import Langlands.Endoscopy.CoTempered.GoodPartStarProof

/-! # Reusing the ordinary segment parameters on the smaller summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil StandardParameter Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l

private theorem ordinary_at {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {q : B.Presentation y}
    {X : StarData.{u,g,r,i,o}} (U : StarKeyData X B q) {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ} {ρ : Λ} (H : HNTRealization X S ρ)
    {F : StarFactors.{u}} {base : V ≃ₜ* localWeilGroup F.F} {K₁ : LocalGroup.{g}}
    {τ : K₁.Irr.{g,r}} (L : TemperedLabel B q.residual F base τ)
    (hf : X.factors = F) (hb : HEq U.base base) (hk : H.K₀ = K₁) (ht : HEq H.τ₀ τ)
    (weil : ∀ b : Λ, weilSubgroup F.F F.E →* ComplexGL (S.deg b))
    (simple : ∀ b, (matrixObject (weil b)).IsIrreducible)
    (cont : ∀ b, (matrixObject (weil b)).IsContinuous)
    (marked : matrixConstituents (weil ρ) = matrixConstituents F.ρ)
    (seg : ∀ s : HalfSegment Λ,
      LRep nonarchimedean (weilSubgroup F.F F.E) ((S.deg s.ρ).val * s.len.val))
    (formula : ∀ s ∈ H.m₀, ∀ w z j k r t,
      ((seg s).val (w,z)).val (finProdFinEquiv (j,r)) (finProdFinEquiv (k,t)) =
        ((artinNorm F.F F.E).half w : ℂ) ^ s.mid *
          (weil s.ρ w).val j k * GlobalGL.arthurEntry s.len z r t)
    (h : Realizes F.φπ₀ (⟨_, L.φ⟩ ::ₘ paired F.lift (H.m₀.map fun s => ⟨_, seg s⟩))) :
    ∃ O : StarOrdinary U H, O.key = L.key ∧ HEq O.φ L.φ ∧ HEq O.weil weil ∧ HEq O.segment seg := by
  subst F K₁
  have hbase := eq_of_heq hb
  have htau := eq_of_heq ht
  subst base τ
  exact ⟨⟨L.key,L.same,L.temp,L.occ,L.group,L.label,L.coord,L.φ,L.parameter,
    weil,simple,cont,marked,seg,formula,h⟩,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

set_option maxHeartbeats 1800000 in
theorem goodPartMarked : GoodPartMarkedStatement.{u,g,r,i,o,t,v,k,a,l} := by
  intro V _ _ K B x y z p q D T J R Λ S N j Q cat h hsame ht C φ M hq s c ha hr
    m P K₁ τ₁ L hm h₁ htem hs hφ he
  rw [← Q.ambient] at ha
  obtain ⟨X,U,hf,hamb,hind,hz,hc,_,_,hb,models,hval,hres,heq⟩ :=
    goodPartStar T cat h z hsame ht C φ R hq.1.some s c ha (fun _ => hr) S _ hs
  have aeq : X.factors.a = D.factors.a := by rw [hf]; rfl
  have beq : X.factors.b = D.factors.b := by rw [hf]; rfl
  obtain ⟨H,hH,hK,hτ⟩ := models.hnt Q.ρ m τ₁ (by rw [aeq,beq])
    (by rwa [hind]) (by rwa [aeq,beq])
  let L' : TemperedLabel B q.residual (C.factors φ) T.base τ₁ :=
    ⟨L.key,L.same,L.temp,L.occ,L.group,L.label,⟨L.coord.move,L.coord.agrees⟩,L.φ,L.parameter⟩
  obtain ⟨O,hkey,hord,hw,hseg⟩ := ordinary_at U H L' hf hb hK hτ Q.ordinary.weil
    Q.ordinary.simple Q.ordinary.continuous Q.ordinary.marked Q.ordinary.segment
    (by
      intro t hmem
      apply Q.ordinary.formula
      rw [hm, ← hH]
      exact Multiset.mem_add.mpr (Or.inl hmem)) (by rw [hH]; exact hφ)
  have valid : StarInductionModels U R U.residualOcc S (H.m₀.hnt Q.ρ X.factors.a X.factors.b) := by
    rw [hH,aeq,beq]
    subst z
    rwa [eq_of_heq hc]
  let Y : StarMarked R S U M s := ⟨hq,hamb,hind,Q.ρ,H,O,valid⟩
  exact ⟨X,U,Y,hf,hb,hz,hc,rfl,hH,hK,hτ,hkey,hord,hw,hseg,hval,hres,heq he⟩

end Langlands.Endoscopy.CoTempered
