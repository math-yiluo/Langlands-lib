import Langlands.Endoscopy.CoTempered.FlagPiece
import Langlands.Endoscopy.CoTempered.SelectedReflectionProof
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # The length and selected multiplicity of a central packet induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Central
open Langlands.Endoscopy.Classification Packet Parameter
open scoped Classical
universe t v k i g r o a y
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {R : D.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
  (d : (B.packet p.residual).Occ)

/-- The sign of the new component records one bit. If the block contributes no
component, all constituents receive the same bit. -/
def bit (p : B.Presentation x) (l : (B.packet x).Occ) : Bool :=
  if h : ∃ j, B.C.goodType (B.P x).group (p.gl j) then
    decide (B.sign x l (e (p.places (.inr (⟨h.choose,h.choose_spec⟩,false)))) = 1)
  else false

/-- Restriction fixes every old coordinate and the two copies of a good
block give the same generator in the quotient. -/
theorem distinguish (one : p.t ≤ 1) (S : R.Realizes p N)
    (sep : Function.Injective (B.packet x).pairing) :
    Function.Injective (fun s : N.Summand ((B.packet p.residual).label d) =>
      bit p (N.matchOcc ⟨d,s⟩)) := by
  intro s t h
  have he : (⟨d,s⟩ : N.Occ) = ⟨d,t⟩ := by
    apply N.matchOcc.injective
    apply sep
    apply GoodFamily.addChar_ext
    intro j
    obtain ⟨j,rfl⟩ := p.places.surjective j
    rcases j with j | ⟨j,b⟩
    · have hs := S.2 ⟨d,s⟩ (e j)
      have ht := S.2 ⟨d,t⟩ (e j)
      rw [BlockProjection.pad_e] at hs ht
      exact hs.trans ht.symm
    · have good : ∃ j, B.C.goodType (B.P x).group (p.gl j) := ⟨_,j.property⟩
      have hj : j.val = good.choose := Fin.ext (by omega)
      have eq := GoodFamily.gen_eq (B.P x).family
        ((p.inserts j b).trans ((congrArg p.gl hj).trans
          (p.inserts ⟨good.choose,good.choose_spec⟩ false).symm))
      rw [eq]
      simp only [bit, dite_eq_left good, decide_eq_decide, PacketTable.sign] at h
      let a := (B.P x).family.gen (p.places (.inr (⟨good.choose,good.choose_spec⟩,false)))
      rcases GoodFamily.addChar_sign ((B.packet x).pairing (N.matchOcc ⟨d,s⟩)) a with hs | hs <;>
        rcases GoodFamily.addChar_sign ((B.packet x).pairing (N.matchOcc ⟨d,t⟩)) a with ht | ht
      · exact hs.trans ht.symm
      · exact hs.trans (h.mp hs).symm
      · exact (h.mpr ht).trans ht.symm
      · exact hs.trans ht.symm
  exact eq_of_heq (Sigma.mk.inj he).2

/-- Embed the entire fibre over the fixed inducing occurrence in the two signs. -/
def signEmbedding (one : p.t ≤ 1) (S : R.Realizes p N)
    (sep : Function.Injective (B.packet x).pairing) :
    N.Summand ((B.packet p.residual).label d) ↪ Bool :=
  ⟨_, distinguish d one S sep⟩

end

section
variable {L : LocalGroup.{g}} {W : Type y} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ L.X W} {J : Type o} [Fintype J] {q : J → L.Irr.{g,r}}
    (S : Summands ρ (fun j => (L.model (q j)).representation))
    {τ : L.Irr.{g,r}} (ι : (L.model τ).representation.IntertwiningMap ρ)

include S in
private theorem appears (hi : Function.Injective ι) : ∃ j, q j = τ := by
  by_contra! h
  have ht := TraceScalarProof.model_isIrreducible L τ
  have : Nontrivial (L.model τ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (L.model τ).representation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : L.model τ)
  apply hv
  apply hi
  rw [map_zero, ← S.total (ι v)]
  apply Finset.sum_eq_zero
  intro j _
  have := TraceScalarProof.model_isIrreducible L (q j)
  have hz := (Representation.IsIrreducible.bijective_or_eq_zero ((S.proj j).comp ι)).resolve_left
    (fun hf => h j (TraceScalarProof.eq_of_equiv _ _ _
      ⟨(((S.proj j).comp ι).ofBijective hf).symm⟩))
  have he : S.proj j (ι v) = 0 := congrArg (fun f => f v) hz
  rw [he, map_zero]

include S in
/-- A multiplicity-free splitting indexed by at most two elements furnishes
both numerical inputs for the identity piece of the geometric lemma. -/
theorem small (hi : Function.Injective ι) (hq : Function.Injective q) (size : Fintype.card J ≤ 2) :
    repLength ρ ≤ 2 ∧ HasJordanHolderMultiplicity (Rep.of ρ) (L.model τ).obj 1 := by
  obtain ⟨j,rfl⟩ := appears S ι hi
  have ht := TraceScalarProof.model_isIrreducible L (q j)
  have h1 := (irreducibleMultiplicity.2 ℂ _ (L.model (q j)).obj (L.model (q j)).obj ht 1).mpr
    (.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩)
  have inj : Function.Injective (S.inc j) := Function.LeftInverse.injective (S.retract j)
  by_cases hk : ∃ k, j ≠ k
  · obtain ⟨k,hk⟩ := hk
    have cover : Finset.univ = ({j,k} : Finset J) := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simpa [hk] using size
    have hs : Function.Surjective (S.proj k) := Function.RightInverse.surjective (S.retract k)
    have exactness : LinearMap.range (S.inc j).toLinearMap = LinearMap.ker (S.proj k).toLinearMap := by
      ext w
      constructor
      · rintro ⟨x,rfl⟩
        exact S.orthogonal k j hk.symm x
      · intro hw
        change S.proj k w = 0 at hw
        have e := S.total w
        rw [cover, Finset.sum_pair hk, hw, map_zero, add_zero] at e
        exact ⟨_,e⟩
    have hu := TraceScalarProof.model_isIrreducible L (q k)
    have h0 := (irreducibleMultiplicity.2 ℂ _ (L.model (q k)).obj (L.model (q j)).obj hu 0).mpr
      (.inr ⟨fun he => hk.symm (hq (TraceScalarProof.eq_of_equiv _ _ _ he)), rfl⟩)
    refine ⟨?_, jordanHolderShortExactAdditivity ℂ _ (L.model (q j)).obj (Rep.of ρ)
      (L.model (q k)).obj (L.model (q j)).obj (S.inc j) (S.proj k) inj hs exactness 1 0 h1 h0⟩
    rw [repLength_eq_add_of_exact _ _ inj hs exactness, repLength_eq_one_iff.mpr ht,
      repLength_eq_one_iff.mpr hu, one_add_one_eq_two]
  · push Not at hk
    have hs : Function.Surjective (S.inc j) := by
      intro w
      have e := S.total w
      rw [Fintype.sum_eq_single j (fun k h => (h (hk k).symm).elim)] at e
      exact ⟨_,e⟩
    let e := (S.inc j).ofBijective ⟨inj,hs⟩
    refine ⟨?_, (equivJordanHolderMultiplicityTransport ℂ _ (L.model (q j)).obj (Rep.of ρ)
      _ _ e (Representation.Equiv.refl _) 1).mp h1⟩
    rw [← repLength_congr e, repLength_eq_one_iff.mpr ht]
    exact one_le_two

end

section
open SelectedReflection MeasureTheory
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  (R : D.Operators) {x : Key K}

/-- An actual realization of the central operator by reflection of a single block. -/
def Reflection {m : StarMember.{g,r,i,o}} (e : Option m.J)
    {Y : SmoothRep.{0,g,y} ℂ m.group.X} (A : Y.representation.IntertwiningMap Y.representation)
    (h : m.group = B.group x) : Prop :=
  ∃ (p : B.Presentation x) (j : Fin p.t) (z : p.Word) (d : (B.packet p.residual).Occ),
    p.t = 1 ∧ p.word z = p.reflGen j ∧ Marks (m := m) e p j ∧
    let c := (B.packet p.residual).toSupport d
    ∃ E : Y.representation.Equiv ((R.ind p c).comp (transport h)),
      ∀ f, E (A f) = R.selfMap p z c (E f)

theorem induction_data (ha : R.ALIR x)
    (hm : (B.packet x).MultiplicityFree) (sep : Function.Injective (B.packet x).pairing)
    (p : B.Presentation x) (one : p.t = 1) (d : (B.packet p.residual).Occ)
    (τ : (B.group x).Irr.{g,r})
    (ι : ((B.group x).model τ).representation.IntertwiningMap
      (R.ind p ((B.packet p.residual).toSupport d))) (hi : Function.Injective ι) :
    let I := R.ind p ((B.packet p.residual).toSupport d)
    repLength I ≤ 2 ∧ HasJordanHolderMultiplicity (Rep.of I) ((B.group x).model τ).obj 1 := by
  obtain ⟨N,hN⟩ := ha.1 p
  let c := (B.packet p.residual).toSupport d
  have hq : Function.Injective (N.label c.val) := by
    intro j k he
    have eq : (⟨d,j⟩ : N.Occ) = ⟨d,k⟩ :=
      TraceScalarProof.label_injective N hm he
    exact eq_of_heq (Sigma.mk.inj eq).2
  have hb := Fintype.card_le_of_embedding (signEmbedding d one.le hN sep)
  rw [Fintype.card_bool] at hb
  exact small (L := B.group x) (q := N.label c.val) (τ := τ) (hN.1.some c) ι hi hq hb

/-- Use the very same central reflection to determine the numerical Jacquet inputs
and the scalar on the selected copy. -/
theorem reflection_data (hreg : (B.group x).haar.Regular) (hecr : D.ECR2 x) (ha : R.ALIR x)
    (hm : (B.packet x).MultiplicityFree) (sep : Function.Injective (B.packet x).pairing)
    (m : StarMember.{g,r,i,o}) (l : (B.packet x).Occ) (h : m = StarMember.ofKey B x l)
    (e : Option m.J) (Y : SmoothRep.{0,g,y} ℂ m.group.X)
    (A : Y.representation.IntertwiningMap Y.representation)
    (F : Reflection R (x := x) (m := m) (Y := Y) e A (congrArg StarMember.group h))
    (ι : m.rep.representation.IntertwiningMap Y.representation) (hi : Function.Injective ι) :
    (repLength Y.representation ≤ 2 ∧ HasJordanHolderMultiplicity Y.obj m.rep.obj 1) ∧
      ∀ v, A (ι v) = m.value e • ι v := by
  obtain ⟨p,j,z,d,one,word,marks,chart,action⟩ := F
  refine ⟨?_, in_coordinates R hreg hecr ha hm m l h e Y A
    ⟨p,j,z,d,word,marks,chart,action⟩ ι⟩
  subst m
  let c := (B.packet p.residual).toSupport d
  let E : Y.representation.Equiv (R.ind p c) := chart
  obtain ⟨hlen,hmu⟩ := induction_data R ha hm sep p one d ((B.packet x).label l)
    (E.toIntertwiningMap.comp ι) (E.injective.comp hi)
  exact ⟨(repLength_congr E).le.trans hlen,
    (equivJordanHolderMultiplicityTransport ℂ _ Y.obj (Rep.of (R.ind p c))
      _ _ E (Representation.Equiv.refl _) 1).mpr hmu⟩

end
end Langlands.Endoscopy.CoTempered.MainDiagram.Central
