import Langlands.Representation.Aubert.TerminalSectionProduct
import Langlands.Representation.Aubert.EquivariantTerminalPresentation
import Langlands.Representation.Aubert.TerminalReindex
import Langlands.Representation.Aubert.TerminalTensor

/-! # Comparing equivariant terminal quotients via their sections -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Aubert.CutComplex.Diagram
open Induction Induction.BinaryTensor

universe uI uJ uK uA uB uD uG uH uL uV uW uR uX uY uZ uC

variable {ι : Type uI} {κ : Type uJ} {η : Type uK}
    [LinearOrder ι] [LinearOrder κ] [LinearOrder η]
    {G : Type uG} {H : Type uH} {L : Type uL} [Group G] [Group H] [Group L]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {R : Type uR} [AddCommGroup R] [Module ℂ R]
    {X : Type uX} [AddCommGroup X] [Module ℂ X]
    {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type uZ} [AddCommGroup Z] [Module ℂ Z]

/-- Models of all terms in which transitions retain representatives pointwise. -/
structure SectionFamily [IsTopologicalGroup G] (A : Diagram.{uI,uA} ι)
    (ρ : Representation ℂ G V) (τ : ∀ s, Representation ℂ G (A.Obj s)) where
  term : ∀ s, SectionModel.{uG,uV,uA,uC} ρ (τ s)
  transition : ∀ {s t : Finset ι} (h : s ⊆ t) x g v,
    (term s).eval x g = (term s).proj v → (term t).eval (A.map h x) g = (term t).proj v

namespace SectionFamily

variable {A : Diagram.{uI,uA} ι} {B : Diagram.{uJ,uB} κ} {D : Diagram.{uK,uD} η}
    {ρ : Representation ℂ G V} {σ : Representation ℂ H W} {δ : Representation ℂ L R}
    {τ : ∀ s, Representation ℂ G (A.Obj s)} {υ : ∀ t, Representation ℂ H (B.Obj t)}
    {ω : ∀ u, Representation ℂ L (D.Obj u)}
    {ξ : Representation ℂ G X} {ψ : Representation ℂ H Y} {ζ : Representation ℂ L Z}
    {i j : ℕ} [IsTopologicalGroup L]

section Reindex
variable [IsTopologicalGroup G] (S : A.SectionFamily ρ τ) (T : D.SectionFamily δ ω)
    (e : ι ≃o η) (θ : L ≃ₜ* G) (b : R ≃ₗ[ℂ] V)
    (hb : ∀ l w, b (δ l w) = ρ (θ l) (b w))
    (h : ∀ s l, (l ∈ (T.term (s.map e.toEquiv.toEmbedding)).P ↔ θ l ∈ (S.term s).P) ∧
      (l ∈ (T.term (s.map e.toEquiv.toEmbedding)).U ↔ θ l ∈ (S.term s).U))

/-- The term comparison identifies the diagrams over the given order isomorphism. -/
def reindex : A.ReindexComparison D e where
  equiv s := ((S.term s).compare (T.term _) θ b hb
    (fun l => (h s l).1) (fun l => (h s l).2)).toLinearEquiv
  natural {s t} hst x := by
    apply (T.term _).ext
    intro l
    obtain ⟨v,hv⟩ := (S.term s).proj_surjective ((S.term s).eval x (θ l))
    obtain ⟨w,rfl⟩ := b.surjective v
    exact (T.transition _ _ _ w ((S.term s).compare_eval_proj (T.term _) θ b hb
      (fun l => (h s l).1) (fun l => (h s l).2) hv.symm)).trans
        ((S.term t).compare_eval_proj (T.term _) θ b hb
          (fun l => (h t l).1) (fun l => (h t l).2) (S.transition hst x _ _ hv.symm)).symm

include h hb in
/-- The identifications on terms induce an equivariant equivalence on the quotients. -/
theorem terminalEquiv [Fintype ι] [Fintype η]
    (P : A.EquivariantPresentation i τ ξ) (Q : D.EquivariantPresentation i ω ζ) :
    Nonempty (Representation.Equiv (ξ.comp θ.toMonoidHom) ζ) := by
  let E := S.reindex T e θ b hb h
  obtain ⟨f,hf⟩ := E.exists_equiv P.toPresentation Q.toPresentation
  refine ⟨{ toLinearEquiv := f, isIntertwining' := ?_ }⟩
  intro l
  apply P.hom_ext
  intro s x
  change f (ξ (θ l) (P.gen s x)) = ζ l (f (P.gen s x))
  have ha : E.equiv s (τ s (θ l) x) = ω _ l (E.equiv s x) :=
    LinearMap.congr_fun (((S.term s).compare (T.term _) θ b hb
      (fun l => (h s l).1) (fun l => (h s l).2)).isIntertwining' l) x
  rw [← P.gen_action, hf, hf, ha, Q.gen_action]

end Reindex

section Tensor
variable [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [WeaklyLocallyCompactSpace G] [WeaklyLocallyCompactSpace H]
    (S : A.SectionFamily ρ τ) (T : B.SectionFamily σ υ) (F : D.SectionFamily δ ω)
    [∀ s, CompactSpace (LeftQuotient (S.term s).P)]
    [∀ t, CompactSpace (LeftQuotient (T.term t).P)]
    (e : SplitOrder ι κ η) (θ : L ≃ₜ* (G × H)) (b : R ≃ₗ[ℂ] V ⊗[ℂ] W)
    (hb : ∀ l w, b (δ l w) = external ρ σ (θ l) (b w))
    (h : ∀ s t l, (l ∈ (F.term (e.join s t)).P ↔ θ l ∈ (S.term s).P.prod (T.term t).P) ∧
      (l ∈ (F.term (e.join s t)).U ↔ θ l ∈ (S.term s).U.prod (T.term t).U))

/-- Split a term of the combined diagram as a tensor, preserving every transition. -/
def tensor : A.TensorComparison B D where
  order := e
  equiv s t := (((S.term s).prod (T.term t)).compare (F.term (e.join s t)) θ b hb
    (fun l => (h s t l).1) (fun l => (h s t l).2)).toLinearEquiv
  natural {s s' t t'} hs ht x y := by
    apply (F.term (e.join s' t')).ext
    intro l
    obtain ⟨v,hv⟩ := (S.term s).proj_surjective ((S.term s).eval x (θ l).1)
    obtain ⟨w,hw⟩ := (T.term t).proj_surjective ((T.term t).eval y (θ l).2)
    obtain ⟨r,hr⟩ := b.surjective (v ⊗ₜ[ℂ] w)
    have hxy : ((S.term s).prod (T.term t)).eval (x ⊗ₜ[ℂ] y) (θ l) =
        ((S.term s).prod (T.term t)).proj (b r) := by
      rw [hr, SectionModel.prod_eval, SectionModel.prod_proj, hv, hw]
    have hxy' : ((S.term s').prod (T.term t')).eval (A.map hs x ⊗ₜ[ℂ] B.map ht y) (θ l) =
        ((S.term s').prod (T.term t')).proj (b r) := by
      rw [hr, SectionModel.prod_eval, SectionModel.prod_proj,
        S.transition hs _ _ _ hv.symm, T.transition ht _ _ _ hw.symm]
    exact (F.transition _ _ _ r (((S.term s).prod (T.term t)).compare_eval_proj
      (F.term _) θ b hb (fun l => (h s t l).1) (fun l => (h s t l).2) hxy)).trans
        (((S.term s').prod (T.term t')).compare_eval_proj (F.term _) θ b hb
          (fun l => (h s' t' l).1) (fun l => (h s' t' l).2) hxy').symm

include h hb in
/-- The quotient in the sum degree maps onto the external tensor of the two quotients. -/
theorem terminalSurjection [Fintype ι] [Fintype κ] [Fintype η]
    (P : A.EquivariantPresentation i τ ξ) (Q : B.EquivariantPresentation j υ ψ)
    (J : D.EquivariantPresentation (i+j) ω ζ) :
    ∃ f : ζ.IntertwiningMap ((external ξ ψ).comp θ.toMonoidHom), Function.Surjective f := by
  let E := S.tensor T F e θ b hb h
  obtain ⟨f,hsurj,hf⟩ := E.exists_surjection P.toPresentation Q.toPresentation J.toPresentation
  refine ⟨{ toLinearMap := f, isIntertwining' := ?_ }, hsurj⟩
  intro l
  apply J.hom_ext
  intro u z
  obtain ⟨⟨s,t⟩,he⟩ := E.order.indices.surjective u
  change E.order.join s t = u at he
  subst u
  obtain ⟨w,rfl⟩ := (E.equiv s t).surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  | tmul x y =>
    have ha : E.equiv s t (τ s (θ l).1 x ⊗ₜ[ℂ] υ t (θ l).2 y) =
        ω _ l (E.equiv s t (x ⊗ₜ[ℂ] y)) :=
      LinearMap.congr_fun ((((S.term s).prod (T.term t)).compare (F.term _) θ b hb
        (fun l => (h s t l).1) (fun l => (h s t l).2)).isIntertwining' l) (x ⊗ₜ[ℂ] y)
    change f (ζ l (J.gen _ (E.equiv s t (x ⊗ₜ[ℂ] y)))) =
      external ξ ψ (θ l) (f (J.gen _ (E.equiv s t (x ⊗ₜ[ℂ] y))))
    rw [← J.gen_action, ← ha, hf, hf, P.gen_action, Q.gen_action, external_tmul]

end Tensor
end SectionFamily
end Langlands.Aubert.CutComplex.Diagram
