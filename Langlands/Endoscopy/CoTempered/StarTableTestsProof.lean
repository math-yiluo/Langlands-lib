import Langlands.Endoscopy.CoTempered.StarTableTests

/-! # Proof of the ordinary test criterion on a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank Packet StarOrdinaryTransfer
open scoped Classical
universe t v k i g r o a
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

namespace StarTableTests
open HarmonicAnalysis

/-- Under linear independence of the characters of each table group, the full
tests separate formal characters on the disjoint union of the local spectra. -/
private theorem separates (h : LocalIndependenceStatement.{t,v,k,i,g,r,o})
    (w : TableIrr B →₀ ℂ) (hw : ∀ j : Full B, eval j w = 0) : w = 0 := by
  ext ⟨H,π⟩
  let L := B.Y.group H
  let E : Distribution L.X →ₗ[ℂ] (SchwartzBruhat L.X → ℂ) :=
    { toFun := fun D => D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : Function.Injective E := fun _ _ h => LinearMap.ext fun f => congrFun h f
  have hi : LinearIndependent ℂ (B.S.theta H) := (h.1 L).map' E (LinearMap.ker_eq_bot.mpr he)
  have z : Finsupp.lcomapDomain (R := ℂ) (tableFiber B H) (tableFiber B H).injective w = 0 := by
    apply B.S.realize_injective hi
    rw [map_zero]
    exact funext fun f => hw ⟨H,f⟩
  exact DFunLike.congr_fun z π

/-- A test on one group vanishes on characters included from another group. -/
private theorem off_group {H G : B.C.G} (hne : H ≠ G)
    (f : B.S.Test H) (v : B.S.Irr G →₀ ℂ) :
    eval (B := B) ⟨H,f⟩ (includeRank (tableFiber B G) v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single p c =>
    rw [includeRank,Finsupp.linearCombination_single,map_smul]
    have z : Finsupp.lcomapDomain (R := ℂ) (tableFiber B H) (tableFiber B H).injective
        (Finsupp.single (tableFiber B G p) (1 : ℂ)) = 0 := by
      ext q
      exact Finsupp.single_eq_of_ne (fun e => hne (congrArg Sigma.fst e))
    change c • B.S.realize H (Finsupp.lcomapDomain (R := ℂ) (tableFiber B H)
      (tableFiber B H).injective (Finsupp.single (tableFiber B G p) 1)) f = 0
    rw [z,map_zero,Pi.zero_apply,smul_zero]

/-- The packet sum at a key is concentrated on the group of its parameter. -/
private theorem homogeneous {x : Key K} {P : ECR.Parameter.{t,v,k,i} B.C}
    (e : B.P x = P) : AtGroup (B := B) P.group (vec B x) := by
  subst P
  intro p hp
  rw [vec,packet,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (fun h => hp (congrArg Sigma.fst h))

/-- At a key with vanishing Arthur element, the normalized connected evaluation of
the packet sum is the connected value of the table packet, transported along an
equality of parameters. -/
private theorem connected {x : Key K} {P : ECR.Parameter.{t,v,k,i} B.C}
    (e : B.P x = P) (ha : (B.P x).sArthur = 0) (f : B.S.ConnectedTest P.group) :
    MixedStable.ordinary B P.group f (vec B x) =
      B.S.connectedValue P (e ▸ B.packet x) f := by
  subst P
  change _ * B.S.realize _ (Finsupp.lcomapDomain _ _ (packet _ _)) f.val = _
  rw [project_packet,Spectrum.connectedValue,Spectrum.distribution,ha]
  simp only [PairedPacket.packetVector,map_sum,Finset.sum_apply,zero_add,map_zero,
    AddChar.map_zero_eq_one,one_smul,one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (B.S.realize_single ((B.packet x).label j) 1 f.val).trans (one_mul _)

variable {X Y : Submodule ℂ (TableIrr B →₀ ℂ)}
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℕ (TableIrr B →₀ ℕ)}

/-- The full tests of a packet table, with the pairing, interpolation and
descent of the given data. Descent on finite sets of irreducibles extends to
finite sets of vectors through the union of their supports. -/
private def fullTests (h : LocalIndependenceStatement.{t,v,k,i,g,r,o}) (A₀ : Data F G J) :
    StarTransferTests.{max (r+1) g v,max (r+1) g v,max (r+1) g v,max g v}
      (X := ↥X) (Y := ↥Y) F G (complexEnd J) where
  R := Full B
  eval := eval
  pair := A₀.pair
  separates := separates h
  interpolate := A₀.interpolate
  descent := by
    intro j s t
    obtain ⟨n,q,c,hu,hv⟩ := A₀.descent j (s.biUnion Finsupp.support) t
    refine ⟨n,q,c,?_,hv⟩
    intro w hw
    have expand : w = ∑ p ∈ w.support, w p • Finsupp.single p 1 := by
      simp only [Finsupp.smul_single_one]
      exact (Finsupp.sum_single w).symm
    rw [expand]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hu p (Finset.mem_biUnion.mpr ⟨w,hw,hp⟩),Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end StarTableTests

open StarTableTests

set_option maxHeartbeats 2000000 in
/-- The full tests of a packet table satisfy the ordinary transfer criterion. -/
theorem starTableTests : StarTableTestsStatement.{t,v,k,i,g,r,o,a} := by
  intro hi V _ _ K B X Y F G J A₀
  refine ⟨fullTests hi A₀, ?_⟩
  intro D x s u v h
  obtain ⟨hu,hv,hn,hp⟩ := h
  have h₁ : AtGroup (B := B) (side D x s).split.neg.param.group u.val := by
    rw [hu]
    exact homogeneous (choice D x s).neg.eq
  have h₂ : AtGroup (B := B) (side D x s).split.pos.param.group v.val := by
    rw [hv]
    exact homogeneous (choice D x s).pos.eq
  constructor
  · intro hc
    obtain ⟨off,other⟩ := hc u v h₁ h₂
    constructor
    · rintro ⟨H,f⟩
      by_cases e : H = (B.P x).group
      · subst H
        exact Or.inl ⟨f,rfl⟩
      · exact Or.inr ⟨off_group e f,off ⟨H,f⟩ e⟩
    · intro he f hf
      refine ⟨1,fun _ => 1,fun _ => ⟨(B.P x).group,f⟩,?_,fun _ => other he f hf⟩
      intro w
      rw [Fin.sum_univ_one,one_mul]
      rfl
  · intro ht f hf
    obtain ⟨n,c,k,l,add,tensor⟩ := ht f hf
    refine ⟨n,c,fun j => ⟨(B.P x).group,k j⟩,k,l,add,?_⟩
    intro j
    obtain ⟨supp,matching,pair⟩ := tensor j
    refine ⟨supp,matching,rfl,?_⟩
    refine (pair u v h₁ h₂).trans ?_
    rw [hu,hv]
    exact congrArg (_ * ·) (congrArg₂ (· * ·)
      (connected (choice D x s).pos.eq hp (l j).1) (connected (choice D x s).neg.eq hn (l j).2))

end Langlands.Endoscopy.CoTempered
