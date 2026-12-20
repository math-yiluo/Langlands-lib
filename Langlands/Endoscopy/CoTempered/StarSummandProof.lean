import Langlands.Endoscopy.CoTempered.StarSummand
import Langlands.Endoscopy.CoTempered.OneBlockProof
import Langlands.Endoscopy.CoTempered.StarScalarProof
import Langlands.Endoscopy.Classification.ActsOfALIRProof

/-! # The reflection on the selected summand in a packet splitting -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u g r i o t v k a

private theorem value_congr {m n : StarMember.{g,r,i,o}} (h : m = n)
    {j : Option m.J} {l : Option n.J} (hj : HEq j l) : m.value j = n.value l := by
  subst n
  rw [eq_of_heq hj]

/-- Identify the marked member before comparing the section models and their operators. -/
private theorem move_inclusion {m n : StarMember.{g,r,i,o}} (h : m = n)
    {I : Inducing.{g,r} m.group.X} {J : Inducing.{g,r} n.group.X} (hI : HEq I J)
    {A : I.act.IntertwiningMap I.act} {C : J.act.IntertwiningMap J.act} (hA : HEq A C)
    (f : m.rep.representation.IntertwiningMap I.act) (hf : Function.Injective f)
    (z : ℂ) (ha : ∀ v, A (f v) = z • f v) :
    ∃ l : n.rep.representation.IntertwiningMap J.act,
      Function.Injective l ∧ ∀ v, C (l v) = z • l v := by
  subst n
  cases eq_of_heq hI
  cases eq_of_heq hA
  exact ⟨f, hf, ha⟩

/-- Pull a scalar action back along an equivalence intertwining two self-maps. -/
private theorem pull_inclusion {G U V W : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G U} {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (F : ρ.Equiv σ) (A : ρ.IntertwiningMap ρ) (C : σ.IntertwiningMap σ)
    (h : ∀ v, C (F v) = F (A v)) (z : ℂ)
    (hl : ∃ l : π.IntertwiningMap σ, Function.Injective l ∧ ∀ v, C (l v) = z • l v) :
    ∃ f : π.IntertwiningMap ρ, Function.Injective f ∧ ∀ v, A (f v) = z • f v := by
  obtain ⟨l, hi, he⟩ := hl
  refine ⟨F.symm.toIntertwiningMap.comp l, F.symm.injective.comp hi, fun v => ?_⟩
  change A (F.symm (l v)) = z • F.symm (l v)
  apply EquivLike.injective F
  rw [← h, map_smul, Representation.Equiv.apply_symm_apply, he]

/-- Multiplicity one makes the scalar independent of the chosen embedding. -/
private theorem action_on_inclusion {L : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] {q : J → LocalGroup.Irr.{g,r} L}
    (S : Summands ρ (fun j => (L.model (q j)).representation)) (hq : Function.Injective q)
    (b : J) (A : ρ.IntertwiningMap ρ) (z : ℂ)
    (hl : ∃ f : (L.model (q b)).representation.IntertwiningMap ρ,
      Function.Injective f ∧ ∀ v, A (f v) = z • f v) :
    ∀ v, A (S.inc b v) = z • S.inc b v := by
  obtain ⟨f, hf, ha⟩ := hl
  obtain ⟨d, hd⟩ := S.eq_smul_inc hq b f
  have hd0 : d ≠ 0 := by
    have : (L.model (q b)).representation.IsIrreducible := (q b).val.exists_eq.choose_spec.choose
    have : Nontrivial (L.model (q b)) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (L.model (q b)).representation.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : L.model (q b))
    intro h
    exact hv (hf (by rw [hd, h, zero_smul, map_zero]))
  intro v
  apply smul_right_injective V hd0
  change d • A (S.inc b v) = d • z • S.inc b v
  rw [← map_smul A, smul_comm d z, ← hd, ha]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    {X : StarData.{u,g,r,i,o}}

/-- Evaluation of the unshifted reflection at the marked occurrence. -/
theorem starAmbientValue (T : StarKeyData X B p) :
    X.ambientValue = B.sign x T.ambientOcc (p.component p.flipAll) := by
  refine (value_congr T.ambient T.su).trans ?_
  have : Subsingleton (Fin p.t) := by rw [T.one]; infer_instance
  by_cases h : B.C.goodType (B.P x).group (p.gl T.j)
  · let : Unique {j // B.C.goodType (B.P x).group (p.gl j)} :=
      uniqueOfSubsingleton ⟨T.j, h⟩
    simp only [starGenerator, dite_eq_left h, PacketTable.Presentation.component,
      PacketTable.Presentation.flipAll, map_zero, zero_add, Fintype.sum_unique, one_smul]
    rfl
  · let : IsEmpty {j // B.C.goodType (B.P x).group (p.gl j)} :=
      ⟨fun j => h ((Subsingleton.elim j.val T.j) ▸ j.property)⟩
    simp only [starGenerator, dite_eq_right h, PacketTable.Presentation.component,
      PacketTable.Presentation.flipAll, map_zero, Fintype.sum_empty, add_zero, PacketTable.sign]
    rfl

set_option maxHeartbeats 800000 in
private theorem starOnSummand (S : R.Splitting p N) (hm : (B.packet x).MultiplicityFree)
    (y : N.Occ) (T : StarKeyData X B p) (M : StarMaps X) (hy : StarAt R p N y T M)
    (ha : M.Acts) : R.OnSummand p N S p.flipAll y := by
  let c := (B.packet p.residual).toSupport y.1
  let J := PairedExtension.ind (R.blockModel p T.one T.j) (R.blockRep p T.j c) hy.smooth
  let C := (R.blockOp p T.one T.j p.flipAll c).selfMap
  have hl := move_inclusion (J := J) (C := C) T.ambient hy.induction hy.paired
    X.incl X.injective X.ambientValue ha
  change ∃ l : ((B.group x).model ((B.packet x).label T.ambientOcc)).representation.IntertwiningMap
      J.act, Function.Injective l ∧ ∀ v, C (l v) = X.ambientValue • l v at hl
  rw [starAmbientValue p T, hy.ambient, N.preserves y] at hl
  have hq : Function.Injective (N.label c.val) := by
    intro b b' he
    have e : N.matchOcc ⟨y.1,b⟩ = N.matchOcc ⟨y.1,b'⟩ := hm
      ((N.preserves ⟨y.1,b⟩).trans (he.trans (N.preserves ⟨y.1,b'⟩).symm))
    exact eq_of_heq (Sigma.mk.inj (N.matchOcc.injective e)).2
  apply action_on_inclusion (L := B.group x) (ρ := R.ind p c) (q := N.label c.val)
    (S c) hq y.2 (R.selfMap p p.flipAll c) (B.sign x (N.matchOcc y) (p.component p.flipAll))
  exact pull_inclusion (R.blockInd p T.one T.j c) _ C
    (oneBlock R p T.one T.j p.flipAll c).2.2 _ hl

/-- The marked scalar action gives the reflection test in any packet splitting. -/
theorem starSummand : StarSummandStatement.{u,g,r,i,o,t,v,k,a} := by
  intro V _ _ K B D R x p
  refine ⟨fun T => starAmbientValue p T, fun N S hm => ⟨fun y {_} T M =>
    starOnSummand R p N S hm y T M, ?_⟩⟩
  intro tests d
  obtain ⟨b, X, T, M, hy, hs, he, c, hc, hp⟩ := tests d
  exact ⟨b, starOnSummand R p N S hm ⟨d,b⟩ T M hy ((starScalar M hs c hc hp).mpr he)⟩

end Langlands.Endoscopy.CoTempered
