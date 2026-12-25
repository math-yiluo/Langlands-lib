import Langlands.Endoscopy.CoTempered.StarOrdinaryGood
import Langlands.Endoscopy.CoTempered.StandardBlockSum

/-! # Parity from the common infinitesimal parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s
set_option maxHeartbeats 3000000
open Langlands.VirtualRepresentation Weil ExactCoefficients
open Langlands.FiniteRepresentation InitialSupport

namespace StarOrdinaryGood
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A continuous matrix representation of positive dimension has a nonzero
multiset of constituents: its trace at the identity is its dimension. -/
private theorem nonempty {n : ℕ} (hn : 0 < n) (ρ : G →* ComplexGL n)
    (h : (matrixObject ρ).IsContinuous) : matrixConstituents ρ ≠ 0 := by
  rw [matrixConstituents,dite_eq_left h]
  intro he
  have h0 : coefficients (⟨_,h⟩ : ContinuousObjects.{u,0} G) = 0 := by
    ext b
    have hc := weilConstituents_count (⟨_,h⟩ : ContinuousObjects.{u,0} G) b
    rw [he] at hc
    simpa using hc.symm
  have ht := weilExactTrace_coefficients 1 (⟨_,h⟩ : ContinuousObjects.{u,0} G)
  rw [h0,map_zero,map_zero] at ht
  have hm : Matrix.trace (ρ 1).val = 0 := by
    rw [← Matrix.trace_toLin'_eq]
    exact ht.symm
  simp [hn.ne'] at hm

end StarOrdinaryGood

/-- The ordinary residual key of the marked standard module has no bad blocks,
and its diagonal weights lie in those of the original tempered key. -/
theorem starOrdinaryGood : StarOrdinaryGoodStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro support parity V _ _ L G Λ S A W _ c U Z M tensor coords closed tr
  let B := L.table G.extension
  have act : JacquetHead.Action U.J M.perm := M.dual ▸ M.action
  have wt := (support S A.M U.J M.perm A.E.segment act tr (L.presents _)
    (fun x => by
      rw [← c.inRange.2.1.1]
      obtain ⟨e⟩ := Z.coordinates x
      exact ⟨e.move,e.agrees⟩)).1
  have he : M.perm.symm M.D.occ.code = initialInducingCode c :=
    JacquetHead.preimage M.action M.D.assigned c.T.inducingOcc
  let y : TableIrr B := ⟨((B).P c.mark.ordinary.key).group,
    ((B).packet c.mark.ordinary.key).label c.mark.ordinary.occ⟩
  have move {H K K' : LocalGroup.{g}} (π : H.Irr.{g,max g r}) (m : HalfMultisegment Λ)
      {τ : K.Irr.{g,max g r}} {τ' : K'.Irr.{g,max g r}} (e : K = K') (h : HEq τ τ')
      (hs : S.IsStandardModule π m τ) : S.IsStandardModule π m τ' := by
    subst K'
    exact eq_of_heq h ▸ hs
  have h₀ := c.mark.hnt.standard₀
  rw [c.T.inducing] at h₀
  have hy : InitialLanglands.Standard S (initialInducingCode c) c.mark.hnt.m₀ y :=
    move _ _ c.mark.ordinary.group c.mark.ordinary.label h₀
  have hw := wt M.D.occ _ c.mark.ordinary.temp c.mark.ordinary.occ c.mark.hnt.m₀ (by rw [he]; exact hy)
  refine ⟨?_,hw⟩
  have hd : M.D.occ.key.G.degree % 2 = c.mark.ordinary.key.G.degree % 2 := by
    change c.pres.residual.G.degree % 2 = _
    rw [c.T.degree₀,c.mark.ordinary.decomposes.degree_eq, Multiset.map_cons,
      Multiset.sum_cons, degree_paired]
    simp only [Nat.add_mul_mod_self_left]
  have same := (tensor.catalogConditions coords).good M.D.occ.key c.mark.ordinary.key
    c.mark.ordinary.same hd
  have transfer := parity A.M closed
  by_contra bad
  obtain ⟨d,h⟩ := Multiset.exists_mem_of_ne_zero bad
  have hd' : d ∈ (B.P c.mark.ordinary.key).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))
  have hn : infinitesimalClasses (aClassOf (A.M.rep d)) ≠ 0 :=
    StarOrdinaryGood.nonempty (Nat.mul_pos (B.C.lPos d) (B.C.arthurPos d)) _
      (diagonalWeil_continuous (artinNorm A.P.F A.P.E) (A.M.rep d))
  obtain ⟨ρ,hρ⟩ := Multiset.exists_mem_of_ne_zero hn
  have hmem : ρ ∈ weights A.M c.mark.ordinary.key := Multiset.mem_bind.mpr ⟨d,hd',hρ⟩
  obtain ⟨b,hb,hbρ⟩ := Multiset.mem_bind.mp (Multiset.mem_of_le hw hmem)
  have hg : B.C.goodType (B.P M.D.occ.key).group b := by
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,M.D.occ.good,Multiset.map_zero,zero_add,add_zero] at hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact (B.P M.D.occ.key).good j
  apply ((B.P c.mark.ordinary.key).other d h).1
  apply (same d).mp
  apply (A.M.good _ _).mpr
  exact transfer b d ((L.presents _ _).2.mp M.D.occ.tempered b hb)
    ((L.presents _ _).2.mp c.mark.ordinary.temp d hd') ρ hbρ hρ _ ((A.M.good _ _).mp hg)

end Langlands.Endoscopy.CoTempered
