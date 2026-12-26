import Langlands.Endoscopy.CoTempered.StarJacquetAction
import Langlands.Endoscopy.Classification.TraceScalarProof

/-! # Finite support of Jacquet multiplicities -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical TensorProduct
universe t v k i g r o w u

#check StarJacquetActionStatement

namespace StarJacquetAction

section Tensor
variable {A : Type*} [AddCommGroup A] [Module ℂ A] {L : LocalGroup.{g}}
    {X Y : Type*} [Group X] [Group Y] (e : X →* Y × L.X) (ρ : Representation ℂ Y A)

private abbrev product (σ : L.Irr.{g,r}) : Representation ℂ X (A ⊗[ℂ] (L.model σ)) :=
  (Representation.tprod (ρ.comp (MonoidHom.fst Y L.X))
    ((L.model σ).representation.comp (MonoidHom.snd Y L.X))).comp e

private theorem cancel (onto : Function.Surjective e) [Nontrivial A]
    (σ τ : L.Irr.{g,r}) (F : (product e ρ σ).Equiv (product e ρ τ)) : σ = τ := by
  let U := (L.model σ).representation
  let V := (L.model τ).representation
  have hirr : U.IsIrreducible := TraceScalarProof.model_isIrreducible L σ
  have hjrr : V.IsIrreducible := TraceScalarProof.model_isIrreducible L τ
  let _ : Nontrivial (L.model τ) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) V.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let pr : A ⊗[ℂ] (L.model τ) →ₗ[ℂ] L.model τ :=
    (TensorProduct.lid ℂ _).toLinearMap.comp (TensorProduct.map p LinearMap.id)
  have value (a : A) (v : L.model τ) : pr (a ⊗ₜ[ℂ] v) = p a • v := by simp [pr]
  have act (g : L.X) (z : A ⊗[ℂ] (L.model τ)) :
      pr (TensorProduct.map (1 : Module.End ℂ A) (V g) z) = V g (pr z) := by
    induction z using TensorProduct.inductionOn
    · rename_i a v
      simp only [TensorProduct.map_tmul,Module.End.one_apply,value,map_smul]
    · rename_i z w hz hw
      rw [map_add,map_add,hz,hw,map_add,map_add]
  let f (a : A) : U.IntertwiningMap V := {
    toLinearMap := pr.comp (F.toLinearMap.comp (TensorProduct.mk ℂ _ _ a))
    isIntertwining' := by
      intro g
      ext v
      obtain ⟨h,hh⟩ := onto (1,g)
      have hv := F.toIntertwiningMap.isIntertwining _ _ h (a ⊗ₜ[ℂ] v)
      change F (TensorProduct.map (ρ (e h).1) (U (e h).2) (a ⊗ₜ[ℂ] v)) =
        TensorProduct.map (ρ (e h).1) (V (e h).2) (F (a ⊗ₜ[ℂ] v)) at hv
      rw [hh, TensorProduct.map_tmul] at hv
      change F ((ρ 1 a) ⊗ₜ[ℂ] U g v) = _ at hv
      rw [map_one,Module.End.one_apply] at hv
      change pr (F (a ⊗ₜ[ℂ] U g v)) = V g (pr (F (a ⊗ₜ[ℂ] v)))
      rw [hv]
      exact act g _ }
  by_contra hne
  have zero (a) : f a = 0 := by
    refine (Representation.IsIrreducible.bijective_or_eq_zero (f a)).resolve_left fun h => hne ?_
    exact TraceScalarProof.eq_of_equiv L σ τ ⟨(f a).ofBijective h⟩
  have vanish (z : A ⊗[ℂ] (L.model σ)) : pr (F z) = 0 := by
    induction z using TensorProduct.inductionOn
    · rename_i a v
      exact DFunLike.congr_fun (zero a) v
    · rename_i z w hz hw
      rw [map_add,map_add,hz,hw,add_zero]
  obtain ⟨v,hv⟩ := exists_ne (0 : L.model τ)
  obtain ⟨z,hz⟩ := F.toLinearEquiv.surjective (x ⊗ₜ[ℂ] v)
  change F z = _ at hz
  exact hv (by simpa only [hz,value,hp,one_smul] using vanish z)

end Tensor

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w}

set_option maxHeartbeats 800000 in
private theorem fiber {H H' : B.C.G} {m : ℕ} (P : TableLevi B E H H' m)
    (finite : P.FiniteSeries) (π : B.S.Irr H)
    (Y : SmoothRep.{0,u,r} ℂ (GeneralLinear m E)) [Nontrivial Y] :
    ∃ f : B.S.Irr H' →₀ ℕ, ∀ τ, P.Multiplicity ((B.Y.group H).model π) Y
      ((B.Y.group H').model τ) (f τ) := by
  let _ := LocalGroup.isNonarchimedean (B.Y.group H)
  obtain ⟨n,s,hs⟩ := finite π
  let T := fun τ : B.S.Irr H' => Rep.of (product (L := B.Y.group H')
    P.equiv.toMonoidHom Y.representation τ)
  let S (j : Fin n) : Set (B.S.Irr H') :=
    {τ | Nonempty ((s.gradedRepresentation j).ρ.Equiv (T τ).ρ)}
  have small (j : Fin n) : (S j).Subsingleton := by
    intro σ hσ τ hτ
    obtain ⟨e⟩ := hσ
    obtain ⟨f⟩ := hτ
    exact cancel (L := B.Y.group H') P.equiv.toMonoidHom Y.representation
      P.equiv.surjective σ τ (e.symm.trans f)
  have fin : (⋃ j, S j).Finite := Set.finite_iUnion fun j => (small j).finite
  let count (τ) := s.factorMultiplicity (T τ)
  have supported : ∀ τ, count τ ≠ 0 → τ ∈ fin.toFinset := by
    intro τ ht
    obtain ⟨⟨j,hj⟩,_⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ht :
      0 < Nat.card {j : Fin n // Nonempty ((s.gradedRepresentation j).ρ.Equiv (T τ).ρ)})
    exact fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j,hj⟩)
  exact ⟨Finsupp.onFinset fin.toFinset count supported,fun τ => ⟨n,s,hs,rfl⟩⟩

set_option maxHeartbeats 800000 in
private theorem row (D : TableJacquetData B E W) (tower : D.Tower)
    (finite : ∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries)
    (pos : ∀ ρ d, Nontrivial (D.seg ρ d)) (ρ : W) (d : ℕ) (u : TableIrr B) :
    ∃ f : TableIrr B →₀ ℕ, ∀ v, D.Count ρ d u v (f v) := by
  obtain ⟨H,π⟩ := u
  by_cases ok : ∃ H', D.levi H (D.rank ρ) H' ≠ none
  · obtain ⟨H',hH'⟩ := ok
    obtain ⟨P,hP⟩ := Option.ne_none_iff_exists'.mp hH'
    let _ := pos ρ d
    obtain ⟨f,hf⟩ := fiber P (finite _ _ _ _ hP) π (D.seg ρ d)
    refine ⟨f.embDomain (tableFiber B H'),?_⟩
    rintro ⟨M,τ⟩
    by_cases h : M = H'
    · subst M
      change D.Count ρ d ⟨H,π⟩ ⟨H',τ⟩ ((f.embDomain (tableFiber B H')) (tableFiber B H' τ))
      rw [Finsupp.embDomain_apply_self]
      simp only [TableJacquetData.Count,hP]
      exact hf τ
    · have hn : D.levi H (D.rank ρ) M = none :=
        Classical.byContradiction fun ne => h (tower.unique _ _ _ _ ne hH')
      simp only [TableJacquetData.Count,hn]
      apply Finsupp.embDomain_of_notMem_range
      rintro ⟨b,hb⟩
      exact h (congrArg Sigma.fst hb).symm
  · push Not at ok
    refine ⟨0,?_⟩
    rintro ⟨M,τ⟩
    simp [TableJacquetData.Count,ok M]

end StarJacquetAction

set_option maxHeartbeats 800000 in
theorem starJacquetAction : StarJacquetActionStatement.{t,v,k,i,g,r,o,w,u} := by
  intro V _ _ K B E _ _ W D tower finite pos
  refine ⟨?_,?_,?_⟩
  · choose f hf using StarJacquetAction.row D tower finite pos
    refine ⟨fun ρ d => Finsupp.linearCombination ℕ (f ρ d),?_⟩
    intro ρ d a b
    rw [Finsupp.linearCombination_single,one_smul]
    exact hf ρ d a b
  · intro H m H' h
    refine ⟨tower.family _ _ _ h,?_⟩
    have := tower.degree _ _ _ h
    omega
  intro ρ H n
  induction n with
  | zero =>
    intro H' h
    change H = H' at h
    subst H'
    exact ⟨by simp,fun M h => Eq.symm h⟩
  | succ n ih =>
    intro H' h
    obtain ⟨M,hm,he⟩ := h
    obtain ⟨hd,hu⟩ := ih M hm
    constructor
    · have := tower.degree _ _ _ he
      rw [Nat.succ_mul]
      omega
    · rintro N ⟨M',hm',he'⟩
      have := hu M' hm'
      subst M'
      exact tower.unique _ _ _ _ he' he

end Langlands.Endoscopy.CoTempered
