import Langlands.Endoscopy.CoTempered.MixedAuxiliaryFamily
import Langlands.Endoscopy.CoTempered.MixedMemberProof
import Langlands.Endoscopy.CoTempered.MixedExpansionProof
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof
import Langlands.Endoscopy.CoTempered.JacquetBlockProof
import Langlands.Endoscopy.CoTempered.SegmentZetaProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Langlands.Endoscopy.CoTempered.MixedPrepared

/-! # Constructing the smaller member and identifying its mixed factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁

private theorem auxiliaryTrivial {W : Type w} {F : StarFactors.{u}} {m n : W → ℕ}
    {σ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (m b)}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (n b)}
    (hm : m = n) (hρ : HEq σ ρ) (h : ∀ b (x : SL₂), (σ b).val (1,x) = 1) :
    ∀ b (x : SL₂), (ρ b).val (1,x) = 1 := by
  subst n
  obtain rfl := eq_of_heq hρ
  exact h

set_option maxHeartbeats 5500000 in
/-- The marked member over a selected source with its predicate, and the mixed factor
expansion whose hatted block is a tensor model of `ρ₁ ⊠ S_(d-1) ⊠ S₂`. -/
theorem mixedAuxiliaryFamilyOfSource : MixedAuxiliary.FamilyOfSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} := by
  intro inducing models cancel shape tensor V grp top L K Λ S W inst ok c C hc names dual hρ hg P N
    fixed b ρ H hm hr traces catalog z d I Q supply
  have trivial := auxiliaryTrivial (F := c.X.D.factors) hm hr H.second
  -- Recover the inducing parameter and the hatted mixed block in one catalog.
  have makeParam := inducing c C hc names dual hρ hg P (L.presents K P.p.residual)
  have applyParam := makeParam ρ trivial
  have result := applyParam catalog
  obtain ⟨ψ,param,blocks,n,A,conj⟩ := result
  have selected := supply ψ param
  obtain ⟨sel,marked⟩ := selected
  obtain ⟨J,hJ⟩ := marked
  obtain ⟨dim,rep,par,extra⟩ := hJ
  refine ⟨sel,J,?_⟩
  have member := mixedMember c C hc P.p N sel.occ J dual hρ hg fixed
  obtain ⟨s,witness⟩ := member.2.2
  obtain ⟨X,more⟩ := witness
  obtain ⟨T,rest⟩ := more
  obtain ⟨mark,lift⟩ := rest
  obtain ⟨paired,properties⟩ := lift
  obtain ⟨factors,_,res,gen,line,kept,key,label,op,maps⟩ := properties
  refine ⟨s,X,T,mark,paired,?_⟩
  suffices built : ∃ E : MixedGamma.Expansion c.X C X,
      SimConj (fun t => (E.A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) by
    obtain ⟨E,he⟩ := built
    exact ⟨E,extra,factors,kept,op,res,gen,key,label,line,he,maps⟩
  clear extra kept op res gen key label line maps
  -- The dimensions, Weil representatives and parameter agree by the source theorem.
  have makeModel := models cancel directSumL shape mixedStandard c C hc P.p N sel.occ J X factors
  have make := makeModel (L.presents K c.pres.residual) dim
  rcases J with ⟨_,_,_,_,_,_,_,_,_,ψ',_,_,_,_,_,_,_,m,σ,_,_,_,_⟩
  change m = c.X.dim at dim
  change HEq σ ρ at rep
  change ψ' = ψ at par
  subst m ψ'
  have es := eq_of_heq rep
  subst σ
  have family := make trivial traces H.infinitesimal H.τ H.first H.gl
  have model := family (fun G ht hG hσ => JacquetBasisA.toLine H G ht (hG.trans hm.symm) (hσ.trans hr.symm))
    blocks A conj
  obtain ⟨M,modelData⟩ := model
  obtain ⟨_,mk,ma⟩ := modelData
  have expanded :=
    mixedExpansion tensor WeilSpectrumProof.weilSpectrumStatement_holds jacquetBlock segmentZeta
      c.X C X hc M
  obtain ⟨E,prop⟩ := expanded
  obtain ⟨ek,ea⟩ := prop
  refine ⟨E,?_⟩
  have he : E.k = n := ek.trans mk
  clear mk
  subst n
  have ha := eq_of_heq (ea.trans ma)
  rw [ha]
  exact conj


end Langlands.Endoscopy.CoTempered
