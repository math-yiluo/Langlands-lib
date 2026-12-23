import Langlands.Endoscopy.CoTempered.MixedPlaneLine
import Langlands.Endoscopy.Classification.BinaryTable

/-! # The torus weight in the exceptional mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Langlands.Aubert.Twisted BinaryPairing
open scoped Classical
universe t v k i g r o a
set_option maxHeartbeats 2100000

private theorem smoothLine {H : LocalGroup.{g}} {j : H.Irr.{g,r}}
    {μ : H.identity.toSubgroup →* ℂˣ} (line : H.ContainsLine j μ) :
    IsOpen (μ.ker : Set H.identity.toSubgroup) := by
  obtain ⟨v,hv,h⟩ := line
  obtain ⟨K,fixed⟩ := j.property.1 v
  apply μ.ker.isOpen_of_mem_nhds (g := 1)
  apply Filter.mem_of_superset ((K.isOpen.preimage continuous_subtype_val).mem_nhds K.one_mem)
  intro t ht
  apply Units.ext
  apply smul_left_injective ℂ hv
  change (μ t : ℂ) • v = ((1 : ℂˣ) : ℂ) • v
  rw [Units.val_one, one_smul, ← h]
  exact fixed ⟨t.val,ht⟩

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{t} p) (e : ReciprocityCandidate F)
    (L : LocalSystem.{t,v,k,i,g,r,o,a} (localWeilGroup F))

/-- Geometric and transfer hypotheses needed only at doubled split parameters. -/
def BinaryInput : Prop :=
  ∀ ψ : (binaryIndex F).Param,
    let x := (binaryIndex F).key ψ
    let B := L.table none
    DoubleBlock (B.P x).family → B.EvenAction x ∧ L.BinaryTransfer F e ψ ∧
      ∃ D : IndexTwo (B.group x).identity.toSubgroup, ∀ t, D.conjugation t = t⁻¹

variable {F e L}

private theorem atPlane (binary : BinaryInput F e L) (parameter : BinaryParameterStatement.{t})
    (table : BinaryTableStatement.{t,v,k,i,g,r,o,a}) (x : Key (none : Option (Quadratic (localWeilGroup F))))
    (hx : x.G = binaryIndex F) (ecr : (L.transfer none).ECR1 x)
    (b : (L.table none).C.Block) (dim : (L.table none).C.dim b = 1)
    (dbl : ((L.table none).P x).blocks = {b} + {b})
    (family : DoubleBlock ((L.table none).P x).family) :
    let B := L.table none
    let H := B.group x
    ∃ (D : IndexTwo H.identity.toSubgroup) (μ : H.identity.toSubgroup →* ℂˣ),
      IsOpen (μ.ker : Set H.identity.toSubgroup) ∧ (∀ t, μ (D.conjugation t) = μ t) ∧
      B.PairingBijection x ∧ ∀ j, H.ContainsLine ((B.packet x).label j) μ := by
  obtain ⟨G,h,ψ⟩ := x
  change G = _ at hx
  subst G
  let x := (binaryIndex F).key ψ
  let B := L.table none
  let H := B.group x
  obtain ⟨χ,wt⟩ := (parameter F e ψ).2.2.1
  have inv := selfInverse F e ψ χ wt (L.presents none x) b dim dbl
  obtain ⟨action,transfer,D,conj⟩ := binary ψ family
  obtain ⟨card,_,bij,_,R,k,signed,_⟩ := table F e ψ χ wt inv L family action ecr transfer D conj
  let μ := R.weight F χ
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp ((show 0 < 2 by decide).trans_eq family.1.symm)
  have line (j : (B.packet x).Occ) : H.ContainsLine ((B.packet x).label j) μ := by
    obtain ⟨⟨f⟩,hμ,_⟩ := (signed c).1 j
    exact ⟨f.symm 1, fun eq => one_ne_zero (f.symm.injective (eq.trans (map_zero f.symm).symm)), fun t => hμ t _⟩
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp ((show 0 < 2 by decide).trans_eq card.symm)
  refine ⟨D,μ,smoothLine (line j),?_,bij,line⟩
  intro t
  refine (congrArg μ (conj t)).trans ((map_inv μ t).trans ?_)
  exact congrArg (fun η : QuasiCharacter F => η ((R.chart.trans R.identify).symm t)) inv.symm

/-- The exceptional intermediate packet is controlled by the binary table
at its own key. The smaller character relation comes from the tempered input. -/
theorem InnerKeys.weight {K : Option (Quadratic (localWeilGroup F))} {y : Key K}
    {q : (L.table K).Presentation y} {j : Fin q.t} (D : InnerKeys q j)
    (binary : BinaryInput F e L) (parameter : BinaryParameterStatement.{t})
    (table : BinaryTableStatement.{t,v,k,i,g,r,o,a}) {G : Index (Quadratic (localWeilGroup F))}
    (temp : L.ComponentTemperedInput G) (le : 2 ≤ G.degree) (base : D.base.G = Index.splitEven 0)
    (hd : (L.table K).C.dim (q.gl j) = 1) (good : (L.table K).C.goodType ((L.table K).P D.z).group (q.gl j)) :
    Nonempty D.Weight := by
  have plane : D.z.G = binaryIndex F := by rw [D.restore.index,base,hd]; rfl
  have eq : K = none := by rw [← D.z.field_eq,plane]; rfl
  subst K
  have ecr : (L.transfer none).ECR1 D.z := by
    have atKey (x : Key (none : Option (Quadratic (localWeilGroup F)))) (hx : x.G = binaryIndex F) :
        (L.transfer none).ECR1 x := by
      obtain ⟨H,h,ψ⟩ := x
      change H = _ at hx
      subst H
      exact (temp (binaryIndex F) le ψ (parameter F e ψ).1).1.2.1
    exact atKey D.z plane
  obtain ⟨E,μ,ho,hi,hp,hl⟩ := atPlane binary parameter table D.z plane ecr (q.gl j) hd D.blocks
    (D.doubleBlock hd good)
  exact ⟨⟨E,μ,ho,hi,hp,hl⟩⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
