import Langlands.Endoscopy.CoTempered.InitialTableParity
import Langlands.Endoscopy.CoTempered.InitialSupportProof
import Langlands.Endoscopy.CoTempered.InitialParityProof
import Langlands.Endoscopy.CoTempered.StarInducingFieldProof
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Classification.SwapLabels

/-! # Length parity on the common field labels -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k l

namespace InitialTableParity
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} {W : Type w}
    (M : StarFieldModels P B) (A : PacketCoordinates B) (s : Equiv.Perm B.C.Block)
    (name : P.Label → W) (other : W)

include A in
private theorem lengths (inj : Function.Injective name) (pres : ∀ x, B.Presents x)
    (hex : ∀ x, ExchangesAt B x s) (x : Key K) (ht : x.G.Tempered x.ψ)
    (j k : (B.P x).I) (b : W) (n m : ℕ)
    (hj : (M.temperedLabels s name other).label x j = (b,n))
    (hk : (M.temperedLabels s name other).label x k = (b,m)) : n % 2 = m % 2 := by
  obtain ⟨ρ,hρ,hf⟩ := x.ψ.property
  let φ : x.G.Param := ⟨swapClass x.ψ.val, swapRep ρ, congrArg swapClass hρ,
    x.G.fits_swap ρ hf⟩
  let y : Key K := ⟨x.G,x.field_eq,φ⟩
  have co : y.G.CoTempered y.ψ := ⟨x.ψ,ht,rfl⟩
  obtain ⟨e,he,_,_⟩ := (swapLabels x φ s (swapClass_swapClass x.ψ.val)
    (pres x) (pres y) (hex x) ((starCatalog A _ M.compatible).2 x)).2.2.2
  have trivial : M.TrivialDeligne y := M.first_trivial y (pres y) co
  let c := fun i : (B.P x).I => s ((B.P x).block i)
  have mem (i) : c i ∈ (B.P y).blocks := by
    rw [show c i = (B.P y).block (e i) from (he i).symm]
    exact PacketTable.AubertFamily.good_mem y (e i)
  have good (i) : B.C.goodType (B.P y).group (c i) := by
    rw [show c i = (B.P y).block (e i) from (he i).symm]
    exact (B.P y).good (e i)
  let X := fun i => StarFieldModels.weilBlock trivial (mem i)
  have lab (i : (B.P x).I) : (M.temperedLabels s name other).label x i =
      (name (X i).base, B.C.arthurDim (c i)) := by
    change (if h : (X i).weil.val.IsIrreducible then name (basisOf (X i).weil h)
      else other, B.C.arthurDim (c i)) = _
    have hs : (X i).weil.val.IsIrreducible := (X i).simple
    exact congrArg (fun z => (z,B.C.arthurDim (c i))) (dite_eq_left hs)
  rw [lab j,Prod.mk.injEq] at hj
  rw [lab k,Prod.mk.injEq] at hk
  have parity := StarFieldModels.even_iff trivial (mem j) (mem k)
    (good j) (good k) (inj (hj.1.trans hk.1.symm))
  rw [hj.2,hk.2,Nat.even_iff,Nat.even_iff] at parity
  omega

end InitialTableParity

theorem initialTableParity : InitialTableParityStatement.{u,g,r,i,o,w,t,v,k,l} := by
  intro V hV tV K B P W M A s name other inj pres hex
  constructor
  · intro σ b n m hn hm
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hn
    obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp hm
    exact InitialTableParity.lengths M A s name other inj pres hex σ.key σ.tempered j k b n m hj hk
  intro closed Λ S D seg C
  have parity := initialParity M closed
  have coord : ∀ z : Key K, ∃ e : z.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E),
      ∀ w, (e w).val = P.base (ground z.G w) := fun x => ⟨M.move x,M.agrees x⟩
  refine ⟨InitialSupport.good_of_code M C pres parity coord,?_⟩
  intro U act
  exact (initialSupport S M D U seg act C pres coord).2 parity

end Langlands.Endoscopy.CoTempered
