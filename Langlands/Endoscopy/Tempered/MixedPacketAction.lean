import Langlands.Endoscopy.Tempered.MixedPacketActionStatement
import Langlands.Endoscopy.Tempered.MixedTransferAction
import Langlands.Endoscopy.Tempered.SignedResidualPacketProof
import Langlands.Endoscopy.Tempered.ExteriorRestriction
import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Endoscopy.Classification.LocalAubertReference
import Langlands.Endoscopy.Classification.ProperTempered
import Langlands.Endoscopy.Outer.PacketDetectionProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open Induction.BinaryTensor
open scoped Classical TensorProduct
universe u v w i g r o a e b d q h j l k s t j₀ t₀ q₀

namespace MixedPacket
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {y : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {s : A (B.P y).I} {ε : (B.group y).X} {N : Subgroup (B.group y).X} {ξ : N →* ℂˣ}

private theorem detect (hsq : ε ^ 2 = 1)
    (dim : ∀ j, Outer.AtMostOne N ξ (packetRep B y j))
    (tests : OuterTests B y D s ε N ξ) : DetectsOuterGeneric B y D s ε N ξ := by
  obtain ⟨h,f,z,hp,hn,ap,an,hs,hm,he,pos,neg⟩ := tests
  exact (Outer.packetDetection B y D s h (B.packet y).label _ _ f z hsq dim hp hn ap an
    pos neg hs hm he (fun _ => rfl) (fun _ => rfl)).2.2 (fun j => ⟨j,rfl⟩)

private theorem component (I : OrderedSwap.Reflections B)
    (data : ResidualData.{u,v,w,i,g,r,o,a,j₀,t₀,q₀} B y D s (OrderedSwap.shift I y s) N ξ)
    (hy : y.G ≠ Index.splitEven 0) : ResidualComponent B y s (OrderedSwap.shift I y s) := by
  by_cases ho : OrderedSwap.Outer B y
  · obtain ⟨_,_,hw⟩ := data.2 hy
    obtain ⟨χ,d,hχ,_,hd⟩ := (hw ho.1).1 ho.1
    let e := I y ho
    exact .inr ⟨ho.1,localIndependence.2 B y,splitComponentTests B y,⟨d,hd⟩,
      χ,e.ε,hχ,e.not_mem,(pow_two _).trans e.mul_self,dite_eq_left ho⟩
  · exact .inl ⟨fun hk => ho ⟨hk,hy⟩,dite_eq_right ho⟩

private theorem positive (ho : OrderedSwap.Outer B y) : 0 < y.G.degree := by
  obtain ⟨he, hn⟩ := ho
  rw [B.kind, B.group_eq] at he
  generalize y.G = G at he hn ⊢
  cases G with
  | evenO n disc v =>
    cases n with
    | zero => obtain rfl := v rfl; exact False.elim (hn rfl)
    | succ n => simp [Index.degree]
  | _ => contradiction

private theorem zero (hy : y.G = Index.splitEven 0) (s : A (B.P y).I) : s = 0 := by
  have hd := B.degree y
  rw [hy, ECR.Catalog.dimension] at hd
  change _ = 0 at hd
  rw [Multiset.sum_eq_zero_iff] at hd
  funext j
  have hj : (B.P y).block j ∈ (B.P y).blocks := by
    unfold ECR.Parameter.blocks ECR.Catalog.expand
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))))
  exact ((B.P y).family.pos j).ne' (hd _ (Multiset.mem_map_of_mem _ hj)) |>.elim

private theorem occ {hN : N ≤ residualGroup B y}
    (sel : ResidualSelection.{u,v,w,i,g,max g r,o,j₀,t₀,q₀} B y N ξ hN) :
    Nonempty (B.packet y).Occ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cover, _, _, _, pick, _, hg⟩ := sel
  obtain ⟨a, _⟩ := hg
  obtain ⟨b, _⟩ := cover (pick a)
  exact ⟨b⟩

set_option maxHeartbeats 2600000 in
private theorem residual {x : Key K} (p : B.ProperInduction x)
    (hx : B.Presents x) (temp : x.G.Tempered x.ψ) (hB : B.TrivialEndpoint)
    (hp : B.Paired p.residual) (hf : (B.packet p.residual).MultiplicityFree)
    (lower : ∀ z : Key K, z.G = p.residual.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z)
    (I : OrderedSwap.Reflections B) (s : A (B.P p.residual).I)
    (N : Subgroup (B.group p.residual).X) (ξ : N →* ℂˣ) :
    let y := p.residual
    let Q := B.packet y
    let ε := OrderedSwap.shift I y s
    ResidualData.{u,v,w,i,g,r,o,a,j₀,t₀,q₀} B y D s ε N ξ →
    Nonempty Q.Occ ∧
    (∀ j (ℓ : functionals N ξ (packetRep B y j)),
      ℓ.val.comp (B.sign y j s • packetRep B y j ε) = ℓ.val) ∧
    (OrderedSwap.Outer B y →
      (∀ j, FiniteDimensional ℂ (functionals N ξ (packetRep B y j))) ∧
      (∑ j : Q.Occ, Module.finrank ℂ (functionals N ξ (packetRep B y j))) = 2 ∧
      (s ∉ (B.P y).family.plus → DetectsOuterGeneric B y D s ε N ξ ∧
        ∃ a b : Q.Occ, a ≠ b ∧ ∀ j, Nontrivial (functionals N ξ (packetRep B y j)) ↔
          j = a ∨ j = b)) := by
  intro y Q ε data
  by_cases he : y.G = Index.splitEven 0
  · refine ⟨data.1 he,?_,fun ho => False.elim (ho.2 he)⟩
    let : Subsingleton (B.group y).X := hB _ ((B.group_eq y).trans he)
    intro j ℓ
    rw [zero he s, Subsingleton.elim ε 1, PacketTable.sign, map_zero, AddChar.map_zero_eq_one,
      one_smul, map_one]
    rfl
  obtain ⟨hN,sel,even⟩ := data.2 he
  have rc := component I data he
  have outside (hε : ε ≠ 1) : 0 < y.G.degree ∧ Function.Injective Q.pairing ∧
      DetectsOuterGeneric B y D s ε N ξ := by
    have ho : OrderedSwap.Outer B y := by
      by_contra hn
      exact hε (dite_eq_right hn)
    have heq : ε = if s ∈ (B.P y).family.plus then 1 else (I y ho).ε := dite_eq_left ho
    have hs : s ∉ (B.P y).family.plus := fun h => hε (heq.trans (ite_eq_left h))
    obtain ⟨_,line,ext⟩ := even ho.1
    obtain ⟨hi,tests⟩ := ext hs
    have hsq : ε ^ 2 = 1 := by rw [heq,ite_eq_right hs,pow_two,(I y ho).mul_self]
    have dim := (exteriorRestriction B y hp hf s ε rc hε).2 N ξ hN line
    exact ⟨positive ho,hi,detect hsq dim tests⟩
  obtain ⟨_,_,_,_,_,gen,fix⟩ := signedResidualPacket B D x p hx temp hp hf lower s ε rc N ξ hN sel outside
  refine ⟨occ sel,fix,?_⟩
  intro ho
  obtain ⟨fd,count⟩ := ResidualCount.packetCount B y (positive ho) ho.1 hp hf s ε rc N ξ hN sel
    (fun _ _ V _ _ ρ ha hi _ _ => (even ho.1).2.1 V ρ ha hi)
  refine ⟨fd,count,?_⟩
  intro hs
  rcases gen (.inl ho.1) with ⟨_,h,_⟩ | ⟨_,_,_,_,_,det,two⟩
  · exact False.elim (hs h)
  · exact ⟨det,two⟩

private theorem axes {G H : Type*} [Group G] [Group H] {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ G V) (ρ : Representation ℂ H Z)
    (U : Module.End ℂ V) (q : ℂ) (ε : H) (A : Module.End ℂ (V ⊗[ℂ] Z))
    (ha : A = q • TensorProduct.map U (ρ ε)) (hq : q = 1 ∨ q = -1)
    (N : Subgroup G) (ψ : N →* ℂˣ) (N₀ : Subgroup H) (ξ : N₀ →* ℂˣ)
    (hl : ∀ ℓ : functionals N ψ π, ℓ.val.comp U = ℓ.val)
    (hr : ∀ ℓ : functionals N₀ ξ ρ, ℓ.val.comp (q • ρ ε) = ℓ.val)
    (M : Subgroup (G × H)) (χ : M →* ℂˣ)
    (hN : ∀ n : N, ∃ m : M, m.val = (n.val,1) ∧ χ m = ψ n)
    (hN₀ : ∀ n : N₀, ∃ m : M, m.val = (1,n.val) ∧ χ m = ξ n)
    (Ω : functionals M χ (external π ρ)) :
    Ω.val.comp A = Ω.val ∧ Ω.val.comp (TensorProduct.map U (ρ ε)) = q • Ω.val := by
  have left (y : Z) : Ω.val.comp ((TensorProduct.mk ℂ V Z).flip y) ∈ functionals N ψ π := by
    intro n v
    obtain ⟨m,hm,hχ⟩ := hN n
    have e := Ω.property m (v ⊗ₜ[ℂ] y)
    rw [hm, hχ, external_tmul, map_one, Module.End.one_apply] at e
    exact e
  have right (v : V) : Ω.val.comp (TensorProduct.mk ℂ V Z v) ∈ functionals N₀ ξ ρ := by
    intro n y
    obtain ⟨m,hm,hχ⟩ := hN₀ n
    have e := Ω.property m (v ⊗ₜ[ℂ] y)
    rw [hm, hχ, external_tmul, map_one, Module.End.one_apply] at e
    exact e
  have e : Ω.val.comp A = Ω.val := by
    apply TensorProduct.ext'
    intro v y
    have e₁ : Ω.val (U v ⊗ₜ[ℂ] ρ ε y) = Ω.val (v ⊗ₜ[ℂ] ρ ε y) :=
      LinearMap.congr_fun (hl ⟨_,left (ρ ε y)⟩) v
    have e₂ : Ω.val (v ⊗ₜ[ℂ] (q • ρ ε y)) = Ω.val (v ⊗ₜ[ℂ] y) :=
      LinearMap.congr_fun (hr ⟨_,right v⟩) y
    rw [TensorProduct.tmul_smul, map_smul] at e₂
    rw [ha, LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul, map_smul, e₁, e₂]
  refine ⟨e, ?_⟩
  rw [ha, LinearMap.comp_smul] at e
  exact (show q • (q • Ω.val.comp (TensorProduct.map U (ρ ε))) = Ω.val.comp
    (TensorProduct.map U (ρ ε)) by rw [smul_smul, show q * q = 1 by rcases hq with rfl | rfl <;> simp,
      one_smul]).symm.trans (congrArg (q • ·) e)

end MixedPacket

set_option maxHeartbeats 6600000 in
/-- The proper packet calculation with all component labels on connected groups. -/
theorem mixedPacketAction :
    MixedPacketActionStatement.{u,v,w,i,g,r,o,a,e,b,d,q,h,j,l,k,s,t,j₀,t₀,q₀} := by
  intro image lifting W _ _ K B D hB x p hx temp hy y Q lower I s ε N₀ ξ data
  obtain ⟨ty,hd⟩ := p.tempered_factors hx hy temp
  obtain ⟨hp,hf,_⟩ := lower y rfl p.smaller ty
  have ha := PacketTable.sArthur_eq_zero hy ty
  have ecr := fun z hz sm tz => (lower z hz sm tz).2.2
  obtain ⟨ne,hres,count⟩ := MixedPacket.residual p hx temp hB hp hf ecr I s N₀ ξ data
  refine ⟨p.smaller,ty,ha,fun j => ⟨p.gl_smaller j,hd j⟩,ne,hres,count,?_⟩
  intro L _ _ P₀ w T θ hl per U Y geo Φ cmp
  have rc := MixedPacket.component I data
  have same (j k : Q.Occ) (h : Q.label j = Q.label k) : Q.pairing j = Q.pairing k :=
    congrArg Q.pairing (hf h)
  obtain ⟨hc,hn,tr,ops,_⟩ := mixedTransferAction.{u,v,w,i,g,r,o,a,e,b,d,q,h,j,l,k,s,t}
    image lifting D hB p L P₀ w T θ ε hl per U s ty ha ecr rc same Y geo cmp
  refine ⟨hc,hn,tr,ops,?_⟩
  intro N ψ hgl
  have both (j : Q.Occ) := MixedPacket.axes (p.glModel L)
    ((B.group y).model (Q.toSupport j).val).representation U.toLinearMap (B.sign y j s) ε
    (T (Q.toSupport j)).extension.toLinearMap (ops j).1 (hp.2 j s) N ψ N₀ ξ hgl (hres j)
  refine ⟨both,?_⟩
  intro μ H hH G _ _ _ _ _ _ _ P d _ _ _ _ ν _ α U₀ χ₀
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  exact mixedGenericActionFromOperators.{u,v,w,i,g,r,o,h,j,l,k,s,t} p L P₀ w T θ ε U s hn
    (fun j => (ops j).1) N ψ N₀ ξ (fun j M χ hN hN₀ Ω => (both j M χ hN hN₀ Ω).1)
    P d ν α U₀ χ₀

end Langlands.Endoscopy.Tempered
