import Langlands.Endoscopy.CoTempered.MixedAbsent

/-! # A missing upper endpoint kills the symmetric derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR ECR.SymmetricBlocks ECR.DerivativeRank
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension DirectSum
open OrdinarySelection PadicField.TopologicalData SmoothRep.FiniteLengthGrothendieckGroup
open Aubert Aubert.SegmentEndDerivation Aubert.LanglandsHeadDuality EndpointProduct
open scoped Classical
universe t v k i g r o w u e z

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

namespace MixedAbsent
variable {d m n p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hd : 0 < d)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "ι" => gradedInclusion E 𝒟
variable (b : TemperedBlock.{e,max e z} ({} : E.TopologicalData)) (high : CuspidalRealization b.segment.last τ)
    (a : Multiset (TemperedBlock.{e,max e z} ({} : E.TopologicalData))) (miss : b ∉ a)
    (Y : Simple.{e,max e z} (GeneralLinear n E.Carrier))
    (head : Multisegment.IsLanglandsHead (a.map TemperedBlock.segment) Y.obj)

set_option maxHeartbeats 1400000 in
include head miss in
private theorem deletion (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier)
    (hx : BinaryProductExactnessStatement.{e,z} E 𝒟) (hl : GradedInductionRingLawsStatement E 𝒟 hx) :
    dualDeletion E 𝒟 ψ hx hl b.segment.last (ι n (simpleClass Y)) = 0 := by
  obtain ⟨B,hB,h⟩ := head
  have cent := TemperedBlock.common a
  have hmiss : b.segment ∉ a.map TemperedBlock.segment := by
    intro hmem
    obtain ⟨c,hc,he⟩ := Multiset.mem_map.mp hmem
    exact miss (TemperedBlock.segment_injective he ▸ hc)
  rw [← hB] at cent hmiss
  have zero := (variablesOf_miss B.multisegment b.segment (fun Γ hg =>
    cent.avoid b.center Γ (Multiset.mem_filter.mpr ⟨hg,fun e => hmiss (e ▸ hg)⟩))).1
  rw [simpleClass_of_unlinked_head B h cent.unlinked, simpleHeadProduct_class]
  have eval := evaluation_induced E 𝒟 hx hl B h.2.1 (headProduct_length B h.2.1)
  change _ = ι n (headProductClass B h.2.1) at eval
  rw [← eval,
    dualDeletion_special,zero,map_zero]

set_option maxHeartbeats 1800000 in
include hσ hc ha hi high miss head in
private theorem ordinary (low : n = d+d → ∃ c : (𝒟).CuspidalDatum.{max e z,e},
    Nonempty (CuspidalRealization c (conjugateDual σ τ))) (hn : n = d+m+d) :
    ordinaryPower (E := E) σ τ hd 1 m n (simpleClass Y) = 0 := by
  subst n
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter E.Carrier
  let hx := binaryProductExactness.{e,z} E 𝒟
  let hl := gradedInductionRingLaws E 𝒟 hx
  have h := deletion b a miss Y head ψ hx hl
  rw [ordinaryPower_succ,ordinaryPower_self,LinearMap.id_comp,ordinaryDerivative_eq]
  cases m with
  | zero =>
    obtain ⟨c,⟨cτ⟩⟩ := low rfl
    rw [outerProjection_zero σ hσ hc τ ha hi hd ψ hx hl cτ,LinearMap.comp_apply]
    have h₀ := (dualDeletion_jacquet hd hd τ ha hi high ψ hx hl (simpleClass Y)).symm.trans h
    have z := congrArg (component ℤ ℕ (Classes.{e,max e z} E) d) h₀
    rw [gradedInclusion,component.lof_self,map_zero] at z
    exact (congrArg (lossAt 𝒟 ψ hx hl c d 0) z).trans (map_zero _)
  | succ k =>
    rw [← moveRank_inclusion 𝒟 (Nat.add_assoc d (k+1) d) (simpleClass Y),
      dualDeletion_jacquet hd (Nat.add_pos_left (Nat.succ_pos k) d) τ ha hi high ψ hx hl] at h
    have z := congrArg (component ℤ ℕ (Classes.{e,max e z} E) (k+1+d)) h
    rw [gradedInclusion,component.lof_self,map_zero,leftJacquet,LinearMap.comp_apply] at z
    rw [outerProjection,LinearMap.comp_apply,nestedJacquet_eq (m := k + 1) hd k _,
      project_nested hd (Nat.succ_pos k) σ hσ hc τ ha hi,z,map_zero,map_zero]

end MixedAbsent

set_option maxHeartbeats 2600000 in
theorem mixedAbsent : MixedAbsentStatement.{t,v,k,i,g,r,o,w,u,e,z} := by
  intro V gv tv K B W p hp E top val loc ve mt F fld alg σ hσ hc ms bl μ haar ms' bl'
    D L jac idx unit ξ row ρ d hd hmissing
  let b : TemperedBlock.{e,max e z} ({} : E.TopologicalData) := ⟨idx ρ,unit ρ,d,by omega⟩
  have miss : b ∉ row.blocks := by
    intro hb
    have lab := Multiset.mem_map_of_mem (fun c => (c.ρ,c.l)) hb
    rw [row.labels] at lab
    obtain ⟨⟨x,n⟩,hx,h⟩ := Multiset.mem_map.mp lab
    have ex : x = ρ := idx.injective (congrArg Prod.fst h)
    have en : n = d := congrArg Prod.snd h
    exact hmissing (ex ▸ en ▸ hx)
  obtain ⟨S,hs,M,hp',inj,comm,matchGL⟩ := row.transfer ρ d hd
  let τ := (D.seg ρ d).representation
  let A := ofCharacterTransfer σ hσ hc τ (row.adm ρ d) (row.simple ρ d) (row.positive ρ) μ hs M inj comm
  refine ⟨A,hp',?_⟩
  change totalDerivative σ hσ hc τ (row.adm ρ d) (row.simple ρ d) (row.positive ρ) μ (M ⟨_,hp'⟩) = 0
  rw [matchGL]
  suffices h : divided (totalDerivative σ hσ hc τ (row.adm ρ d) (row.simple ρ d) (row.positive ρ) μ) 1
      (simpleCharacter σ hσ μ row.Y row.twist) = 0 by simpa only [divided_one] using h
  apply totalCharacter_vanish
  intro j hj
  obtain ⟨high⟩ := row.last ρ d hd
  have hz := MixedAbsent.ordinary σ hσ hc τ (row.adm ρ d) (row.simple ρ d) (row.positive ρ)
    b high row.blocks miss row.Y row.head (row.lower ρ d hd)
    (show ξ.key.G.degree = D.rank ρ + j + D.rank ρ by omega)
  rw [show ofRepresentation row.Y.obj (SmoothRep.hasFiniteLength_of_isIrreducible row.Y.property.1) =
    simpleClass row.Y from rfl,hz,map_zero]

end Langlands.Endoscopy.CoTempered
