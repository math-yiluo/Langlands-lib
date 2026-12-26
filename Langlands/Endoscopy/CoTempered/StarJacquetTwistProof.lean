import Langlands.Endoscopy.CoTempered.StarJacquetTwist
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof
import Langlands.Representation.Aubert.General.CharacterTwistEquivalences
import Langlands.Representation.Filtration.MultiplicityTransportProof
import Langlands.Representation.Filtration.MultiplicityIndependenceProof

/-! # Twisting the Jacquet series and its divided powers

`starJacquetTwist` proves `StarJacquetTwistStatement`. The sign characters of
`TableJacquetData.Signs` give a permutation of every group fiber of the packet
table. Twisting by them preserves the actual Jordan–Hölder multiplicities
counted by the Jacquet operators, so the operators and all their powers
commute with the relabeling. At a key with regular Haar measure every
determinant twist of the spectrum agrees with this relabeling.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank Aubert.General
open scoped Classical TensorProduct
universe t v k i g r o w u

namespace StarJacquetTwist

/-- Twisting both the ambient representation and the constituent by one
character preserves a Jordan–Hölder multiplicity. -/
private theorem twisted {G : Type*} [Group G] (χ : G →* ℂˣ) (A T : Rep ℂ G) {m : ℕ}
    (h : HasJordanHolderMultiplicity A T m) :
    HasJordanHolderMultiplicity (Rep.of (twist χ A.ρ)) (Rep.of (twist χ T.ρ)) m := by
  obtain ⟨n,s,hs,he⟩ := h
  let f := twistSubrepresentationOrderIso χ A.ρ
  let q : ObjectRepFiltration (Rep.of (twist χ A.ρ)) n :=
    ObjectRepFiltration.ofSubrepresentations (fun i => f (s.subrepresentation i))
      (f.monotone.comp s.monotone_subrepresentation)
      (by rw [s.subrepresentation_zero, f.map_bot])
      (by rw [s.subrepresentation_last, f.map_top])
  refine ⟨n,q,?_,Eq.trans ?_ he⟩
  · rw [LengthCriterionProof.hasSimpleFactors_iff_covBy] at hs ⊢
    exact fun i => (apply_covBy_apply_iff f).mpr (hs i)
  unfold ObjectRepFiltration.factorMultiplicity
  apply Nat.card_congr
  refine (Equiv.refl (Fin n)).subtypeEquiv ?_
  intro i
  let e : (q.gradedRepresentation i).ρ.Equiv (twist χ (s.gradedRepresentation i).ρ) :=
    { toLinearEquiv := LinearEquiv.refl ℂ _
      isIntertwining' := by
        intro g
        ext v
        obtain ⟨v,rfl⟩ := q.gradedProjection_surjective i v
        rfl }
  constructor
  · rintro ⟨a⟩
    let b := e.symm.trans a
    exact ⟨{ toLinearEquiv := b.toLinearEquiv
             isIntertwining' := (untwistIntertwining χ (rho := (s.gradedRepresentation i).ρ)
               (sigma := T.ρ) b.toIntertwiningMap).isIntertwining' }⟩
  · rintro ⟨a⟩
    exact ⟨e.trans (twistEquiv χ a)⟩

section Tensor
variable {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    {A R S : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup S] [Module ℂ S]

/-- The external tensor product `σ ⊠ π`, pulled back along `e : X → Y × Z`. -/
private abbrev outer (e : X →* Y × Z) (σ : Representation ℂ Y A) (π : Representation ℂ Z R) :
    Representation ℂ X (A ⊗[ℂ] R) :=
  (Representation.tprod (σ.comp (MonoidHom.fst Y Z)) (π.comp (MonoidHom.snd Y Z))).comp e

/-- If `χ` is the pullback of `η` through the second coordinate, an equivalence
`τ ≃ η ⊗ π` gives `σ ⊠ τ ≃ χ ⊗ (σ ⊠ π)`. -/
private def right (e : X →* Y × Z) (σ : Representation ℂ Y A) {π : Representation ℂ Z R}
    {τ : Representation ℂ Z S} (χ : X →* ℂˣ) (η : Z →* ℂˣ) (hχ : ∀ g, χ g = η (e g).2)
    (F : τ.Equiv (twist η π)) : (outer e σ τ).Equiv (twist χ (outer e σ π)) where
  toLinearEquiv := TensorProduct.congr (LinearEquiv.refl ℂ A) F.toLinearEquiv
  isIntertwining' := by
    intro g
    ext a v
    have hv := F.toIntertwiningMap.isIntertwining _ _ (e g).2 v
    change F (τ (e g).2 v) = (η (e g).2 : ℂ) • π (e g).2 (F v) at hv
    change (TensorProduct.congr (LinearEquiv.refl ℂ A) F.toLinearEquiv)
        (TensorProduct.map (σ (e g).1) (τ (e g).2) (a ⊗ₜ[ℂ] v)) =
      (χ g : ℂ) • TensorProduct.map (σ (e g).1) (π (e g).2)
        ((TensorProduct.congr (LinearEquiv.refl ℂ A) F.toLinearEquiv) (a ⊗ₜ[ℂ] v))
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hχ]
    change _ ⊗ₜ[ℂ] F (τ (e g).2 v) = _
    rw [hv, TensorProduct.tmul_smul]
    rfl

end Tensor

/-- Two classes with equivalent chosen models are equal. -/
private theorem model_eq {L : LocalGroup.{g}} {a b : L.Irr.{g,r}}
    (e : (L.model a).representation.Equiv (L.model b).representation) : a = b := by
  obtain ⟨ha,ea⟩ := a.val.exists_eq.choose_spec
  obtain ⟨hb,eb⟩ := b.val.exists_eq.choose_spec
  exact Subtype.ext (ea.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv ha hb).mpr ⟨e⟩).trans eb))

/-- A character equal to `1` on the identity subgroup and `-1` elsewhere
permutes the admissible irreducible classes by twisting. -/
private theorem perm (L : LocalGroup.{g}) (χ : L.X →* ℂˣ) (ho : IsOpen (χ.ker : Set L.X))
    (sign : ∀ z, (χ z : ℂ) = if z ∈ L.identity then 1 else -1) :
    ∃ p : Equiv.Perm L.Irr.{g,r}, ∀ a, Nonempty ((L.model (p a)).representation.Equiv
      (twist χ (L.model a).representation)) := by
  have step (a : L.Irr.{g,r}) : ∃ b : L.Irr.{g,r}, Nonempty ((L.model b).representation.Equiv
      (twist χ (L.model a).representation)) := by
    let A := (L.model a).twist χ ho
    have hi : A.IsIrreducible := (SmoothRep.isIrreducible_twist_iff χ ho _).mpr
      a.val.exists_eq.choose_spec.choose
    let c := SmoothRep.irreducibleIsoClass A hi
    obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
      c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec
    exact ⟨⟨c,isAdmissible_of_equiv e.symm
      ((isAdmissible_twist_iff χ (L.model a).representation ho).mpr a.property)⟩,⟨e⟩⟩
  choose p hp using step
  have inv : Function.Involutive p := by
    intro a
    obtain ⟨e⟩ := hp a
    obtain ⟨f⟩ := hp (p a)
    apply model_eq (L := L)
    refine (f.trans (twistEquiv χ e)).trans
      { toLinearEquiv := LinearEquiv.refl ℂ _
        isIntertwining' := ?_ }
    intro z
    ext v
    change (χ z : ℂ) • (χ z : ℂ) • (L.model a).representation z v = _
    rw [sign]
    split <;> simp
  exact ⟨inv.toPerm,hp⟩

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} {D : TableJacquetData B E W} (S : D.Signs)

/-- The sign character of each group has open kernel. -/
private theorem ker (H : B.C.G) : IsOpen ((S.χ H).ker : Set (B.Y.group H).X) := by
  apply (S.χ H).ker.isOpen_of_openSubgroup (U := (B.Y.group H).identity)
  intro z hz
  exact Units.ext ((S.component H z).trans (ite_eq_left hz))

variable (p : ∀ H, Equiv.Perm (B.S.Irr H))
    (hp : ∀ H a, Nonempty (((B.Y.group H).model (p H a)).representation.Equiv
      (twist (S.χ H) ((B.Y.group H).model a).representation)))

include hp in
set_option maxHeartbeats 800000 in
/-- On a selected Levi, relabeling both representations by the twist
permutations preserves the multiplicity of `Y ⊠ τ` in the Jacquet module. -/
private theorem one {H H' : B.C.G} {m : ℕ} (P : TableLevi B E H H' m)
    (hP : D.levi H m H' = some P) (π : B.S.Irr H) (τ : B.S.Irr H')
    (Y : SmoothRep.{0,u,r} ℂ (GeneralLinear m E)) {n : ℕ}
    (h : P.Multiplicity ((B.Y.group H).model π) Y ((B.Y.group H').model τ) n) :
    P.Multiplicity ((B.Y.group H).model (p H π)) Y ((B.Y.group H').model (p H' τ)) n := by
  let _ := LocalGroup.isNonarchimedean (B.Y.group H)
  let χ : Induction.SmoothCharacter ℂ (B.Y.group H).X := ⟨S.χ H,ker S H⟩
  let J := normalizedJacquetFunctor P.U P.M P.closed P.decomp.levi_le_normalizer
  let η := (subgroupSmoothCharacter χ P.M).toMonoidHom
  obtain ⟨e⟩ := hp H π
  obtain ⟨f⟩ := hp H' τ
  let iso := SmoothRep.mkIso (A := (B.Y.group H).model (p H π))
    (B := ((B.Y.group H).model π).twist χ.toMonoidHom χ.isOpen_ker) e
  let e₁ := (SmoothRep.equivOfIso (J.mapIso iso)).trans
    (normalizedJacquetCharacterTwistEquiv P.U P.M P.closed P.decomp.levi_le_normalizer
      χ (S.radical _ _ _ _ hP) ((B.Y.group H).model π))
  let e₂ := right P.equiv.toMonoidHom Y.representation η (S.χ H')
    (S.residual _ _ _ _ hP) f
  unfold TableLevi.Multiplicity at h ⊢
  exact (equivJordanHolderMultiplicityTransport ℂ P.M _ _ _ _ e₁ e₂ n).mpr (twisted η _ _ h)

/-- The fiberwise twist permutations, assembled on the whole table. -/
private abbrev act : Equiv.Perm (TableIrr B) := Equiv.sigmaCongrRight p

include hp in
/-- Each actual Jacquet operator has matrix entries invariant under the
relabeling. -/
private theorem entry {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)} (hj : D.Actual jac)
    (ρ : W) (d : ℕ) (x y : TableIrr B) :
    jac ρ d (Finsupp.single (act p x) 1) (act p y) = jac ρ d (Finsupp.single x 1) y := by
  obtain ⟨H,π⟩ := x
  obtain ⟨H',τ⟩ := y
  have a := hj ρ d ⟨H,π⟩ ⟨H',τ⟩
  have b := hj ρ d ⟨H,p H π⟩ ⟨H',p H' τ⟩
  cases eq : D.levi H (D.rank ρ) H' with
  | none =>
    simp only [TableJacquetData.Count,eq] at a b
    exact b.trans a.symm
  | some P =>
    simp only [TableJacquetData.Count,eq] at a b
    exact HasJordanHolderMultiplicity.unique b (one S p hp P eq π τ _ a)

/-- Invariance of the matrix entries under a permutation passes to every
power of the operator. -/
private theorem iterate {I : Type*} (e : Equiv.Perm I) (F : Module.End ℕ (I →₀ ℕ))
    (h : ∀ x y, F (Finsupp.single (e x) 1) (e y) = F (Finsupp.single x 1) y)
    (n : ℕ) (x y : I) :
    (F ^ n) (Finsupp.single (e x) 1) (e y) = (F ^ n) (Finsupp.single x 1) y := by
  have comm (a : I →₀ ℕ) : F (a.mapDomain e) = (F a).mapDomain e := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.mapDomain_add,map_add,ha,hb]
    | single x c =>
      have one : F ((Finsupp.single x 1).mapDomain e) = (F (Finsupp.single x 1)).mapDomain e := by
        ext z
        obtain ⟨y,rfl⟩ := e.surjective z
        rw [Finsupp.mapDomain_single,Finsupp.mapDomain_apply_of_injective e.injective]
        exact h x y
      induction c with
      | zero => simp
      | succ c ih =>
        simp only [Finsupp.single_add,Finsupp.mapDomain_add,map_add,ih,one]
  have power (m : ℕ) (a : I →₀ ℕ) : (F ^ m) (a.mapDomain e) = ((F ^ m) a).mapDomain e := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,comm]
  rw [← Finsupp.mapDomain_single, power,Finsupp.mapDomain_apply_of_injective e.injective]

include hp in
/-- At a key with regular Haar measure, every determinant twist of the
spectrum is the twist permutation of its group fiber. -/
private theorem agree (x : Key K) (reg : (B.group x).haar.Regular)
    (s : B.S.DetTwist (B.P x).group) (π : B.S.Irr (B.P x).group) :
    s.twist π = p _ π := by
  obtain ⟨hi,ht,he⟩ := Tempered.residualSpectrum B x reg
  obtain ⟨a,ha⟩ := he _ (S.component _)
  have e : s.twist π = a.twist π := by
    apply hi.injective
    funext f
    obtain ⟨_,_,h₀,h₁,add⟩ := ht.split 0 f
    rw [add, add (a.twist _),s.trace _ _ _ h₀,s.trace _ _ _ h₁,
      a.trace _ _ _ h₀,a.trace _ _ _ h₁]
  obtain ⟨u⟩ := ha π
  obtain ⟨v⟩ := hp (B.P x).group π
  exact e.trans (model_eq (L := B.group x) (u.trans v.symm))

end StarJacquetTwist

open StarJacquetTwist

/-- The divided Jacquet coefficient matrices commute with determinant twists at
keys with regular Haar measure, and admit a `TwistComparison` when the twists
lift to the two packets. -/
theorem starJacquetTwist : StarJacquetTwistStatement.{t,v,k,i,g,r,o,w,u} := by
  intro V _ _ K B E _ _ W D S jac hj x y rx ry s t' ρ d n A
  choose p hp using fun H => perm.{g,r} (B.Y.group H) (S.χ H) (ker S H) (S.component H)
  have h : s.Commutes t' A := by
    intro π
    ext τ
    obtain ⟨τ,rfl⟩ := t'.twist.surjective τ
    rw [Finsupp.mapDomain_apply_of_injective t'.twist.injective]
    unfold A
    rw [coeff_apply,coeff_apply,agree S p hp x rx s,agree S p hp y ry t']
    exact congrArg (fun z : ℕ => (n.factorial : ℂ)⁻¹ * (z : ℂ))
      (iterate (act p) (jac ρ d) (entry S p hp hj ρ d) n
        (tableFiber B (B.P x).group π) (tableFiber B (B.P y).group τ))
  exact ⟨h,fun a b => ⟨⟨(Tempered.residualSpectrum B y ry).2.1,s,t',a,b,h⟩⟩⟩

end Langlands.Endoscopy.CoTempered
