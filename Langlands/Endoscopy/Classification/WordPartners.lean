import Langlands.Endoscopy.Classification.WordReflection
import Langlands.Endoscopy.CoTempered.MixedAllDeterminant

/-! # Recovering residual determinant partners by degree induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Tempered.InducedLabels BaseChange Presentation CoTempered.MixedAllDeterminant
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- Compatibility on classes for a residual twist acting on the packet. -/
def ClassReflection (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ τ : B.S.DetTwist (B.P p.residual).group, B.Action p.residual τ → Reflection R p τ

theorem ClassReflection.signedPairs (h : R.ClassReflection p) (ht : 0 < p.t)
    (he : B.C.kind (B.P x).group = .evenO) (hz : (B.P x).family.det (z _) = 0)
    (act : B.HasDetAction p.residual) : R.SignedPairs p := by
  obtain ⟨τ,⟨a⟩⟩ := act ((p.proper ht).residual_kind.trans he)
  obtain ⟨χ,hχ,cov⟩ := h τ a
  refine ⟨χ,hz,hχ,τ,a,?_⟩
  intro j
  let c := (B.packet p.residual).toSupport
  obtain ⟨E,hE⟩ := cov (c j) (c (a.perm j)) (a.label j)
  refine ⟨E,fun k hk => ?_⟩
  unfold DetCovariant
  rw [p.componentHom_refl_good k hk]
  exact hE k hk

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

private theorem scalar_total {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {J : Type*} [Fintype J] {U : J → Type*}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] {τ : ∀ j, Representation ℂ G (U j)}
    (S : Summands ρ τ) (T : ρ.IntertwiningMap ρ) (z : ℂ)
    (h : ∀ j y, T (S.inc j y) = z • S.inc j y) (v : V) : T v = z • v := by
  rw [← S.total v,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => h j _

/-- The residual letter acts by one scalar on the entire induced space.
The pairing restriction gives the same scalar on each marked summand. -/
theorem Scalar.residualLetter (h : R.Scalar x) (p : B.Presentation x)
    (j : (B.packet p.residual).Occ) (s : A (B.P p.residual).I) :
    ∀ v, (R.selfMap p (p.residualLetter s) ((B.packet p.residual).toSupport j)).toLinearMap v =
      B.sign p.residual j s • v := by
  obtain ⟨N,⟨⟨S⟩,rest⟩,acts⟩ := h p
  let c := (B.packet p.residual).toSupport j
  refine scalar_total (S c) (R.selfMap p (p.residualLetter s) c) (B.sign p.residual j s) ?_
  intro b y
  have sing : B.sign x (N.matchOcc ⟨j,b⟩) (p.component (p.residualLetter s)) =
      B.sign p.residual j s := by
    rw [p.residualLetter_component]
    exact rest ⟨j,b⟩ s
  exact (acts (p.residualLetter s) ⟨j,b⟩ ((S c).inc b) y).trans
    (congrArg (fun z : ℂ => z • (S c).inc b y) sing)

open private Descent.scalar_sign from Langlands.Endoscopy.Classification.WordDeterminant

private theorem scalar_letter_covariant (h : R.Scalar x)
    {χ : (B.group x).X →* ℂˣ} {τ : B.S.DetTwist (B.P p.residual).group}
    (a : τ.PacketAction (B.packet p.residual)) (j : (B.packet p.residual).Occ)
    (E : (twist χ (R.ind p ((B.packet p.residual).toSupport j))).Equiv
      (R.ind p ((B.packet p.residual).toSupport (a.perm j))))
    (hz : (B.P x).family.det (z _) = 0) (s : A (B.P p.residual).I) :
    DetCovariant R p χ hz E (p.word (p.residualLetter s)) := by
  unfold DetCovariant
  rw [p.componentHom_word]
  have sign : B.sign p.residual (a.perm j) s =
      parityCharacter ((B.P x).family.det (p.component (p.residualLetter s))) *
        B.sign p.residual j s := by
    rw [p.residualLetter_component, BlockInclusion.det_pad (G := (B.P p.residual).family)
      (fun k => congrArg B.C.dim (p.keeps k))]
    exact a.weight j s
  have A := Scalar.residualLetter (R := R) h p j s
  have H := Scalar.residualLetter (R := R) h p (a.perm j) s
  exact Descent.scalar_sign E.toLinearEquiv A H sign

private theorem letter_covariant (h : R.Scalar x)
    {χ : (B.group x).X →* ℂˣ} {τ : B.S.DetTwist (B.P p.residual).group}
    {hz : (B.P x).family.det (z _) = 0}
    (a : τ.PacketAction (B.packet p.residual)) (j : (B.packet p.residual).Occ)
    (E : (twist χ (R.ind p ((B.packet p.residual).toSupport j))).Equiv
      (R.ind p ((B.packet p.residual).toSupport (a.perm j))))
    (good : ∀ k, B.C.goodType (B.P x).group (p.gl k) → DetCovariant R p χ hz E (p.reflGen k))
    {w : p.Word} (hw : p.TestLetter w) : DetCovariant R p χ hz E (p.word w) := by
  have res := scalar_letter_covariant (R := R) (p := p) (χ := χ) h a j E hz
  rcases hw with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩
  · exact res 0
  · exact res (e l)
  have ew : p.word (p.reflectionLetter l) = p.reflGen l.val := by
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd (map_zero _)
    · rfl
  rw [ew]
  exact good l.val l.property

open private term_flip cancel from Langlands.Endoscopy.Tempered.GeneratorTrace

/-- After the scalar relation has been established, cancellation at the
letters needs no separate composition law for the normalized operators. -/
theorem ReflectionPairs.generatorTests {χ : (B.group x).X →* ℂˣ} {hz : (B.P x).family.det (z _) = 0}
    (pairs : R.ReflectionPairs p χ hz) (h : R.Scalar x)
    (hχ : ∀ y, (χ y : ℂ) = if y ∈ (B.group x).identity then 1 else -1) :
    R.GeneratorTests p := by
  obtain ⟨τ,a,eq⟩ := pairs
  intro w hw f hf
  let c := (B.packet p.residual).toSupport
  let Z (j : (B.packet p.residual).Occ) := twistedDistribution (B.group x).haar
    (R.ind p (c j)) (R.adm p (c j)) (R.selfMap p w (c j)).toLinearMap f
  unfold value
  apply mul_eq_zero_of_right
  refine cancel Z a.perm ?_ (fun _ _ e _ => a.perm.injective e)
  intro j
  obtain ⟨E,good⟩ := eq j
  have cov := letter_covariant (R := R) (p := p) (χ := χ) h a j E good hw
  unfold DetCovariant at cov
  rw [p.componentHom_word] at cov
  exact term_flip hχ E cov hf

end

/-- At a smaller key either test generators directly or choose one positive
presentation with a comparison for the determinant partners. -/
def ReflectionStep (R : D.Operators) (x : Key K) : Prop :=
  R.GeneratorTests (whole B x) ∨ ∃ p : B.Presentation x, 0 < p.t ∧ R.ClassReflection p

/-- The residual keys below a bound already have their scalar and distributional
relations. Only these keys enter this induction. -/
theorem evenAction_below {G : Index (Quadratic W)} (ep : B.TrivialEndpoint)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (smaller : ∀ y : Key K, y.G.Smaller G → R.ALIR y ∧ R.Scalar y ∧ (B.packet y).ConstantOnFibers)
    (tests : ∀ y : Key K, y.G.Smaller G → B.C.kind (B.P y).group = .evenO → 0 < y.G.degree →
      (B.group y).haar.Regular ∧ R.ReflectionStep y)
    (x : Key K) (lt : x.G.Smaller G) : B.EvenAction x := by
  induction x using (measure (fun y : Key K => y.G.degree)).wf.induction with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x.G.degree with h0 | hp
    · exact evenAction_of_degree_zero ep h0
    obtain ⟨ha,hs,hf⟩ := smaller x lt
    apply (evenAction_iff_generators_of_constant hf hp (fun he => (tests x lt he hp).1) hd).mpr
    intro he
    rcases (tests x lt he hp).2 with direct | ⟨p,ht,refl⟩
    · exact (R.generatorTests_iff _ ha).mp direct
    have hlt := (p.proper ht).smaller
    have act := ih p.residual hlt (Nat.lt_trans hlt lt)
    obtain ⟨χ,hz,hχ,pairs⟩ := refl.signedPairs ht he (central_det_evenO hd he) act.hasDetAction
    exact (R.generatorTests_iff p ha).mp (pairs.generatorTests hs hχ)

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
