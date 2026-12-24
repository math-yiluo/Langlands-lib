import Langlands.Endoscopy.Tempered.GeneratorWords
import Langlands.Endoscopy.Tempered.InducedDeterminantStatement
import Langlands.Endoscopy.Classification.TraceScalarProof
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BaseChange.PseudoCoefficient

/-! # Cancellation of the induced traces at a determinant generator -/

noncomputable section
namespace Langlands.Endoscopy.Tempered.InducedLabels
open Langlands.Endoscopy.Classification Packet TraceScalarProof HarmonicAnalysis BaseChange
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a

private theorem cancel {ι : Type*} [Fintype ι] (z : ι → ℂ) (p : ι → ι)
    (flip : ∀ i, z (p i) = -z i) (inj : ∀ i j, p i = p j → z i ≠ 0 → i = j) :
    ∑ i, z i = 0 := by
  let q := fun i => if z i = 0 then i else p i
  have hq (i) : z (q i) = -z i := by
    unfold q
    split
    · rename_i h
      simp [h]
    · exact flip i
  have hi : Function.Injective q := by
    intro i j e
    have he : z i = z j := neg_injective ((hq i).symm.trans ((congrArg z e).trans (hq j)))
    by_cases h : z i = 0
    · simpa only [q, h, he.symm.trans h, ite_true] using e
    · exact inj i j (by simpa only [q, ← he, ite_eq_right h] using e) h
  let σ := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hi)
  have h : (∑ i, z i) = -∑ i, z i := by
    calc
      _ = ∑ i, z (q i) := (σ.sum_comp z).symm
      _ = _ := by simp only [hq, Finset.sum_neg_distrib]
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∑ i, z i) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (χ : (B.group x).X →* ℂˣ)

/-- At one word, the determinant twist intertwines the two normalized
self-maps up to the parity of the component. No permutation is specified. -/
def CovariantWord (w : p.Word) : Prop :=
  ∀ c : p.Class, ∃ (d : p.Class) (E : (twist χ (R.ind p c)).Equiv (R.ind p d)),
    ∀ v, R.selfMap p w d (E v) =
      parityCharacter ((B.P x).family.det (p.component w)) • E (R.selfMap p w c v)

variable {R p χ}

private theorem off_diagonal {N : p.Counts} (S : R.Splitting p N)
    (free : (B.packet x).MultiplicityFree) {j k : (B.packet p.residual).Occ} (hne : j ≠ k)
    (T : (R.ind p ((B.packet p.residual).toSupport j)).IntertwiningMap
      (R.ind p ((B.packet p.residual).toSupport k))) (v) : T v = 0 := by
  let c := (B.packet p.residual).toSupport j
  let d := (B.packet p.residual).toSupport k
  rw [← (S c).total v, map_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [← (S d).total (T _)]
  apply Finset.sum_eq_zero
  intro b' _
  let L := B.group x
  let σ := N.label c.val b
  let τ := N.label d.val b'
  have inequivalent : ¬ Nonempty ((L.model σ).representation.Equiv (L.model τ).representation) := by
    intro e
    have eq : (⟨j,b⟩ : N.Occ) = ⟨k,b'⟩ := label_injective N free (eq_of_equiv L σ τ e)
    exact hne (Sigma.mk.inj_iff.mp eq).1
  have hzero := ((admissibleSchur (G := L.X)) _ σ.property (model_isIrreducible L σ)).2.1 _
    τ.property (model_isIrreducible L τ) |>.2 inequivalent
      (((S d).proj b').comp (T.comp ((S c).inc b)))
  have hv := congrArg (fun A : (L.model σ).representation.IntertwiningMap
    (L.model τ).representation => A ((S c).proj b v)) hzero
  simp only [Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply] at hv
  rw [hv, map_zero]

private theorem same_target {N : p.Counts} (S : R.Splitting p N)
    (free : (B.packet x).MultiplicityFree) {j k : (B.packet p.residual).Occ}
    {d : p.Class} (E : (twist χ (R.ind p ((B.packet p.residual).toSupport j))).Equiv (R.ind p d))
    (F : (twist χ (R.ind p ((B.packet p.residual).toSupport k))).Equiv (R.ind p d))
    (hne : j ≠ k) : Subsingleton (R.Space p ((B.packet p.residual).toSupport j)) := by
  let T := untwistIntertwining χ (F.symm.toIntertwiningMap.comp E.toIntertwiningMap)
  have hi : Function.Injective T := F.symm.toLinearEquiv.injective.comp E.toLinearEquiv.injective
  exact ⟨fun v z => hi ((off_diagonal S free hne T v).trans (off_diagonal S free hne T z).symm)⟩

set_option maxHeartbeats 4200000 in
private theorem term_flip (hχ : ∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1)
    {w : p.Word} {c d : p.Class} (E : (twist χ (R.ind p c)).Equiv (R.ind p d))
    (cov : ∀ v, R.selfMap p w d (E v) =
      parityCharacter ((B.P x).family.det (p.component w)) • E (R.selfMap p w c v))
    {f : B.S.Test (B.P x).group} (hf : B.S.OnComponent ((B.P x).family.det (p.component w) + 1) f) :
    twistedDistribution (B.group x).haar (R.ind p d) (R.adm p d) (R.selfMap p w d).toLinearMap f =
      -twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c) (R.selfMap p w c).toLinearMap f := by
  let L := B.group x
  let s := (B.P x).family.det (p.component w)
  have hopen : IsOpen (χ.ker : Set L.X) := by
    apply χ.ker.isOpen_of_openSubgroup (U := L.identity)
    intro z hz
    exact Units.ext ((hχ z).trans (ite_eq_left hz))
  have weight : characterMultiplyTest χ hopen f = parityCharacter (s + 1) • (f : SchwartzBruhat L.X) := by
    apply Subtype.ext
    funext z
    change (χ z : ℂ) * f.val z = parityCharacter (s + 1) * f.val z
    by_cases hz : B.S.component (B.P x).group z = s + 1
    · rw [← hz, hχ]
      change (if z ∈ L.identity then (1 : ℂ) else -1) * _ =
        parityCharacter (if z ∈ L.identity then 0 else 1) * _
      by_cases h : z ∈ L.identity <;> simp [h,parityCharacter]
    · rw [hf z hz, mul_zero, mul_zero]
  have sign : parityCharacter s * parityCharacter (s + 1) = -1 := by
    rw [← AddChar.map_add_eq_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp [parityCharacter]
  have ht := isAdmissible_of_equiv E.symm (R.adm p d)
  have eq := twistedDistribution_eq_of_equivariant L.haar _ ht _ (R.adm p d)
    (parityCharacter s • (R.selfMap p w c).toLinearMap) (R.selfMap p w d).toLinearMap
    E.toLinearEquiv (fun z v => DFunLike.congr_fun (E.isIntertwining' z) v) (by
      intro v
      rw [LinearMap.smul_apply, map_smul]
      exact (cov v).symm)
  rw [← eq, twistedDistribution_smul, twistedDistribution_twist_eq_comp L.haar _ (R.adm p c) _ χ hopen ht,
    LinearMap.smul_apply, LinearMap.comp_apply, weight, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, sign, neg_one_mul]

/-- Only the nonzero contributions must be permuted. The target packet
separates them even if some induced representations are zero. -/
theorem CovariantWord.vanish {w : p.Word} (cov : CovariantWord R p χ w)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1)
    {N : p.Counts} (S : R.Splitting p N) (free : (B.packet x).MultiplicityFree)
    {f : B.S.Test (B.P x).group} (hf : B.S.OnComponent ((B.P x).family.det (p.component w) + 1) f) :
    R.value p w f = 0 := by
  let c := (B.packet p.residual).toSupport
  let z (j : (B.packet p.residual).Occ) := twistedDistribution (B.group x).haar
    (R.ind p (c j)) (R.adm p (c j)) (R.selfMap p w (c j)).toLinearMap f
  have pair (j : (B.packet p.residual).Occ) : ∃ k, z k = -z j ∧
      Nonempty ((twist χ (R.ind p (c j))).Equiv (R.ind p (c k))) := by
    obtain ⟨d,E,e⟩ := cov (c j)
    obtain ⟨k,hk⟩ := d.property
    have hd : d = c k := Subtype.ext hk.symm
    subst d
    exact ⟨k,term_flip hχ E e hf,⟨E⟩⟩
  choose τ flip equiv using pair
  unfold PacketTable.Transfers.Operators.value
  apply mul_eq_zero_of_right
  refine cancel z τ flip ?_
  intro j k he nz
  by_contra hne
  have hk := equiv k
  rw [← he] at hk
  have := same_target S free (equiv j).some hk.some hne
  apply nz
  have h0 : (R.selfMap p w (c j)).toLinearMap = (0 : Module.End ℂ (R.Space p (c j))) :=
    LinearMap.ext fun _ => Subsingleton.elim _ _
  unfold z
  rw [h0, show (0 : Module.End ℂ (R.Space p (c j))) = (0 : ℂ) • 0 by simp,
    twistedDistribution_smul, zero_smul, LinearMap.zero_apply]

theorem DeterminantTransport.covariant {hz : (B.P x).family.det (z _) = 0}
    (transport : DeterminantTransport R p χ hz) (unit : ∀ c, R.pairedOp p c 1 = 1)
    {w : p.Word} (hw : p.TestLetter w) : CovariantWord R p χ w := by
  intro c
  obtain ⟨d,E,res,refl⟩ := transport c
  refine ⟨d,E,?_⟩
  have h : DetCovariant R p χ hz E (p.word w) := by
    rcases hw with rfl | ⟨k,rfl⟩ | ⟨j,rfl⟩
    · have e : p.word (p.residualLetter 0) = 1 := by
        apply Prod.ext
        · exact congrArg Multiplicative.ofAdd (map_zero _)
        · rfl
      rw [e]
      intro v
      simp [unit]
    · exact res k
    · have e : p.word (p.reflectionLetter j) = p.reflGen j.val := by
        apply Prod.ext
        · exact congrArg Multiplicative.ofAdd (map_zero _)
        · rfl
      rw [e]
      exact refl j.val j.property
  unfold DetCovariant at h
  rw [p.componentHom_word] at h
  exact h

theorem DeterminantTransport.generatorTests {hz : (B.P x).family.det (z _) = 0}
    (transport : DeterminantTransport R p χ hz)
    (hχ : ∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1)
    (unit : ∀ c, R.pairedOp p c 1 = 1) {N : p.Counts} (S : R.Splitting p N)
    (free : (B.packet x).MultiplicityFree) : R.GeneratorTests p :=
  fun _ hw _ hf => (transport.covariant unit hw).vanish hχ S free hf

end Langlands.Endoscopy.Tempered.InducedLabels
