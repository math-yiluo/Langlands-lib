import Langlands.Endoscopy.CoTempered.InitialMVW
import Langlands.Representation.Induction.CompactQuotientSmoothDuality
import Langlands.Representation.Induction.SmoothModuleTransport
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Endoscopy.CoTempered.HighlyNonTemperedStar

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR InitialLanglands MeasureTheory SmoothRep
open scoped Classical

universe g r i o w t v k l
namespace InitialMVW
private theorem normalized {G : LocalGroup.{g}} {M : Type g} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] (P : ParabolicModel G.X M) {Z : Type r} [AddCommGroup Z] [Module ℂ Z]
    (σ : Representation ℂ M Z) (hs : IsSmooth σ)
    (hG : ∀ x : G.X, Measure.modularCharacter x = 1)
    (hc : CompactSpace (Induction.LeftQuotient P.P))
    (hsq : letI : LocallyCompactSpace P.P := P.closed.locallyCompactSpace
           ∀ x : P.P, (P.half.toMonoidHom x : ℂ) * P.half.toMonoidHom x =
             ((Measure.modularCharacter x : ℝ) : ℂ)) :
    Nonempty (Representation.Equiv (smoothContragredient (P.ind σ))
      (P.ind (smoothContragredient σ))) := by
  let := LocalGroup.isNonarchimedean G
  let : LocallyCompactSpace P.P := P.closed.locallyCompactSpace
  obtain ⟨μ,hpos,hscalar⟩ := Induction.exists_compactQuotient_measure hG P.P P.closed
  obtain ⟨E,_⟩ := Induction.exists_integralDualEquiv_of_section P.P P.project
    P.half.toMonoidHom (fun x => Measure.modularCharacter x) ⊤ μ P.contProject
    P.half.isOpen_ker hsq hpos hscalar P.closed P.lift P.contLift P.section_eq σ hs
  exact ⟨E⟩

private theorem transport {G : LocalGroup.{g}} {M N : Type g}
    [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    (P : ParabolicModel G.X M) (Q : ParabolicModel G.X N)
    {Z : Type*} {Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
    (σ : Representation ℂ M Z) (τ : Representation ℂ N Z')
    (θ : G.X ≃ₜ* G.X) (e : Q.P ≃* P.P) (he : ∀ x : Q.P, (e x : G.X) = θ x)
    (factors : Nonempty (Representation.Equiv
      (twist Q.half.toMonoidHom (τ.comp Q.project))
      ((twist P.half.toMonoidHom (σ.comp P.project)).comp e.toMonoidHom))) :
    Nonempty (Representation.Equiv ((P.ind σ).comp θ.toMonoidHom) (Q.ind τ)) := by
  obtain ⟨C⟩ := factors
  refine ⟨Induction.transportSmoothInducedEquiv θ e C.toLinearEquiv he ?_⟩
  intro x z
  exact (DFunLike.congr_fun (C.isIntertwining' x) z).symm

variable {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {G H : LocalGroup.{g}}
  {m n : HalfMultisegment Λ} {L : S.Induced G H m} {R : S.Induced G H n}
  {π : G.Irr.{g,r}} {τ : H.Irr.{g,r}}

set_option maxHeartbeats 5000000 in
private theorem duality (D : Transport π τ L R) :
    Nonempty (Representation.Equiv ((smoothContragredient (L.ind τ)).comp D.θ.toMonoidHom)
      (R.ind τ)) := by
  have hs : IsSmooth (S.inducing L.seg τ) :=
    MixedProductTensor.isSmooth_external (FiniteTensor.isSmooth_external
      (fun j => ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).representation)
      (fun j => ((S.linear (S.size (L.seg j))).model (S.delta (L.seg j))).property)) (H.model τ).property
  obtain ⟨E⟩ := normalized (G := G) L.model _ hs D.unimodular D.compact D.square
  obtain ⟨C⟩ := transport (G := G) L.model R.model
    (smoothContragredient (S.inducing L.seg τ)) (S.inducing R.seg τ)
    D.θ D.e D.restricts D.factors
  exact ⟨(pullbackEquiv D.θ E).trans C⟩

private theorem inject (D : Transport π τ L R) (head : HasHead (L.ind τ) π) :
    ∃ j : (G.model π).representation.IntertwiningMap (R.ind τ), Function.Injective j := by
  obtain ⟨a⟩ := D.fixed
  obtain ⟨E⟩ := duality D
  obtain ⟨q,hq,_⟩ := head
  exact ⟨E.toIntertwiningMap.comp ((pullbackMap D.θ (contragredientMap q)).comp
    a.symm.toIntertwiningMap), E.injective.comp
      ((contragredientMap_injective_of_surjective q hq).comp a.symm.injective)⟩

private theorem quotient (D : Transport π τ L R)
    (i : (G.model π).representation.IntertwiningMap (L.ind τ)) (hi : Function.Injective i)
    (h : ∃ η : G.Irr.{g,r}, HasHead (R.ind τ) η) : HasHead (R.ind τ) π := by
  obtain ⟨a⟩ := D.fixed
  obtain ⟨E⟩ := duality D
  have hs : IsSmooth (L.ind τ) := Induction.smoothInduced_smooth _ _
  have sur := contragredientMap_surjective_of_injective_of_compact_cofinal
    (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal G.X)
    (G.model π).isSmooth hs i hi
  let q := a.toIntertwiningMap.comp ((pullbackMap D.θ (contragredientMap i)).comp E.symm.toIntertwiningMap)
  have hq : Function.Surjective q := a.surjective.comp (sur.comp E.symm.surjective)
  obtain ⟨η,p,_,hp⟩ := h
  refine ⟨q,hq,fun U hU t ht => (hp U hU t ht).trans ?_⟩
  exact (hp (G.model π) π.val.exists_eq.choose_spec.choose q hq).symm

private theorem self (π : G.Irr.{g,r}) : HasHead (G.model π).representation π := by
  let _ : (G.model π).representation.IsIrreducible := π.val.exists_eq.choose_spec.choose
  refine ⟨Representation.IntertwiningMap.id _, Function.surjective_id, ?_⟩
  intro U hU t ht
  let _ : U.representation.IsIrreducible := hU
  let _ : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.X) U.representation.asModule
  have hn : t ≠ 0 := by
    obtain ⟨z,hz⟩ := exists_ne (0 : U)
    obtain ⟨v,rfl⟩ := ht z
    exact fun h => hz (by rw [h]; rfl)
  have hi := (Representation.IsIrreducible.injective_or_eq_zero t).resolve_right hn
  exact (LinearMap.ker_eq_bot.mpr hi).trans (LinearMap.ker_eq_bot.mpr Function.injective_id).symm

private theorem order {R : S.Induced G H (S.opposite m)} (h : Matches L R) :
    Antitone (fun j => (L.seg j).mid) ↔ Monotone (fun j => (R.seg j).mid) := by
  obtain ⟨e,h⟩ := h
  constructor
  · intro ha i j hij
    simp only [h,neg_le_neg_iff]
    exact ha (show i.cast e ≤ j.cast e from hij)
  · intro hm i j hij
    have hh := hm (show i.cast e.symm ≤ j.cast e.symm from hij)
    simpa only [h, neg_le_neg_iff, Fin.cast_cast, Fin.cast_refl, id_eq] using hh

private theorem labels {W : Type w} {f : Λ → W} {R : S.Induced G H (S.opposite m)}
    (h : Matches L R) (twice : ∀ ρ, f (S.dual (S.dual ρ)) = f ρ) :
    List.ofFn (reflect S f ∘ R.seg) = List.ofFn (recordSegment f ∘ L.seg) := by
  obtain ⟨e,h⟩ := h
  rw [List.ofFn_congr e.symm (recordSegment f ∘ L.seg)]
  congr 1
  funext j
  simp only [Function.comp_apply,h,reflect,recordSegment,twice,neg_neg]

end InitialMVW

open InitialMVW

theorem initialMVW : InitialMVWStatement.{g,r,i,o,w,t,v,k,l} := by
  intro W V _ _ K B Λ S f twice D
  refine ⟨⟨twice,?_,?_,?_,?_,?_⟩,?_⟩
  · intro t
    obtain ⟨L,⟨E⟩⟩ := D.empty t
    refine ⟨by simp [HalfMultisegment.Positive],D.tempered t,L,?_,HasHead.of_equiv E (self _)⟩
    have ht : L.t = 0 := by simpa using congrArg Multiset.card L.enum
    intro i
    exact False.elim (by have h := i.isLt; omega)
  · intro q x y m n hx hy
    exact congrArg Sigma.fst (D.unique q x y m n hx hy).2
  · intro G H π m n τ σ hx hy
    obtain ⟨he,he'⟩ := D.unique ⟨G,π⟩ ⟨H,τ⟩ ⟨H,σ⟩ m n hx hy
    exact ⟨he,eq_of_heq (Sigma.mk.inj he').2⟩
  · rintro q m t ⟨_,_,L,ha,head⟩
    obtain ⟨R,hm,⟨P⟩⟩ := D.forward q _ t.code.2 m L ha
    exact ⟨R,(order hm).mp ha,inject P head⟩
  · rintro q m t pos ⟨R,hr,j,hj⟩
    obtain ⟨L,hm,⟨P⟩⟩ := D.backward q t m pos R hr
    have ha := (order hm).mpr hr
    exact ⟨pos,D.tempered t,L,ha,quotient P j hj (D.head q.1 t m pos L ha)⟩
  · intro q m H τ L ha head
    obtain ⟨R,hm,⟨P⟩⟩ := D.forward q H τ m L ha
    exact ⟨m,R,labels hm twice,inject P head⟩

end Langlands.Endoscopy.CoTempered
