import Langlands.Endoscopy.Tempered.SelectedActionStatement
import Langlands.Endoscopy.Tempered.TwoPieceInductionProof
import Langlands.Representation.Whittaker.Transport

/-! # Restriction of the ordinary paired action

Each selected connected induction is realized as an equivariant retract of a
restricted full induction whose inclusion intertwines the paired operators,
in both finite selection geometries and for conjugate pairs. Whittaker
invariance of the full operators then passes to the selected operators and
to their generic summands.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction Whittaker
open ConnectedLevi LeviSections MeasureTheory TablePlace FiniteLocal
open scoped Classical

universe u v w i g r o a j l t k b s m

section Transport
variable {G : Type*} [Group G] {H : Subgroup G}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {X : Type*} [AddCommGroup X] [Module ℂ X] {σ : Representation ℂ H X}
    {W : Type*} [AddCommGroup W] [Module ℂ W] {Y : Representation ℂ H W}

private def selectedPiece (A : ρ.IntertwiningMap ρ) (T : Y.IntertwiningMap Y) : Prop :=
  ∃ (ι : Y.IntertwiningMap (ρ.comp H.subtype))
      (π : Representation.IntertwiningMap (ρ.comp H.subtype) Y),
    Function.LeftInverse π ι ∧ ∀ f, A (ι f) = ι (T f)

private theorem changePair {A : ρ.IntertwiningMap ρ} {S : σ.IntertwiningMap σ}
    (h : selectedPiece A S) (e : σ.Equiv Y) (T : Y.IntertwiningMap Y)
    (he : e.toLinearEquiv.conj S.toLinearMap = T.toLinearMap) : selectedPiece A T := by
  obtain ⟨i,p,hp,hi⟩ := h
  refine ⟨i.comp e.symm.toIntertwiningMap, e.toIntertwiningMap.comp p, ?_, ?_⟩
  · intro x
    change e (p (i (e.symm x))) = x
    rw [hp, e.apply_symm_apply]
  · intro x
    have eq : e (S (e.symm x)) = T x := LinearMap.congr_fun he x
    change A (i (e.symm x)) = i (e.symm (T x))
    rw [hi, ← eq, e.symm_apply_apply]

private theorem untwistPair [TopologicalSpace H] (c : H ≃ₜ* H) (ε : G)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    {A : ρ.IntertwiningMap ρ} {S : σ.IntertwiningMap σ} {T : Y.IntertwiningMap Y}
    (h : selectedPiece A S) (he : PairedEquiv c σ S Y T) : selectedPiece A T := by
  rcases he with ⟨e,he⟩ | ⟨e,he⟩
  · exact changePair h e T he
  let T' : Representation.IntertwiningMap (Y.comp c.toMonoidHom) (Y.comp c.toMonoidHom) :=
    { toLinearMap := T.toLinearMap, isIntertwining' h := T.isIntertwining' (c h) }
  obtain ⟨i,p,hp,hi⟩ := changePair h e T' he
  have h₁ (h : H) : (c.symm h : G) * ε = ε * (h : G) := by
    rw [hc, c.apply_symm_apply]
  have h₂ (h : H) : ε⁻¹ * (c.symm h : G) = (h : G) * ε⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₁, mul_inv_cancel_right]
  have act (h : H) (y) : (Y.comp c.toMonoidHom) (c.symm h) y = Y h y := by
    change Y (c (c.symm h)) y = _
    rw [c.apply_symm_apply]
  let j : Y.IntertwiningMap (ρ.comp H.subtype) :=
    { toLinearMap := ρ ε⁻¹ ∘ₗ i.toLinearMap
      isIntertwining' h := by
        ext x
        change ρ ε⁻¹ (i (Y h x)) = ρ (h : G) (ρ ε⁻¹ (i x))
        rw [← act h x, i.isIntertwining]
        change ρ ε⁻¹ (ρ (c.symm h : G) (i x)) = _
        rw [← Module.End.mul_apply, ← map_mul, h₂, map_mul, Module.End.mul_apply] }
  let q : Representation.IntertwiningMap (ρ.comp H.subtype) Y :=
    { toLinearMap := p.toLinearMap ∘ₗ ρ ε
      isIntertwining' h := by
        ext x
        change p (ρ ε (ρ (h : G) x)) = Y h (p (ρ ε x))
        rw [← Module.End.mul_apply, ← map_mul, ← h₁, map_mul, Module.End.mul_apply]
        exact (LinearMap.congr_fun (p.isIntertwining' (c.symm h)) (ρ ε x)).trans (act h _) }
  refine ⟨j,q,?_,?_⟩
  · intro x
    change p (ρ ε (ρ ε⁻¹ (i x))) = x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, hp]
  · intro x
    change A (ρ ε⁻¹ (i x)) = ρ ε⁻¹ (i (T' x))
    rw [A.isIntertwining, hi]

private theorem onPiece {A : ρ.IntertwiningMap ρ} {T : Y.IntertwiningMap Y}
    (h : selectedPiece A T) {N : Subgroup G} {η : N →* ℂˣ} {U : Subgroup H} {χ : U →* ℂˣ}
    (e : U ≃* N) (he : ∀ n, (e n).val = (n.val : G) ∧ η (e n) = χ n)
    (hA : ∀ (ℓ : functionals N η ρ) v, ℓ.val (A v) = ℓ.val v)
    (ℓ : functionals U χ Y) (v) : ℓ.val (T v) = ℓ.val v := by
  obtain ⟨i,p,hp,hi⟩ := h
  let L : functionals N η ρ := ⟨ℓ.val.comp p.toLinearMap, by
    intro n x
    obtain ⟨u,rfl⟩ := e.surjective n
    change ℓ.val (p (ρ (e u).val x)) = (η (e u) : ℂ) * ℓ.val (p x)
    rw [(he u).1, (he u).2]
    change ℓ.val (p ((ρ.comp H.subtype) u.val x)) = _
    rw [p.isIntertwining]
    exact ℓ.property u (p x)⟩
  have hL : ℓ.val (p (A (i v))) = ℓ.val (p (i v)) := hA L (i v)
  rwa [hi, hp, hp] at hL

/-- If every Whittaker functional on each member of a family is fixed by its
endomorphism, then the endomorphism is the identity on every generic summand
of any splitting, with no multiplicity or dimension restriction. -/
private theorem fixesGenericOfFixed {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {J : Type*} {X : J → Type*} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    {R : ∀ b, Representation ℂ Γ (X b)} (T : ∀ b, (R b).IntertwiningMap (R b))
    (D : ∀ b, Splitting (R b)) (U : Subgroup Γ) (χ : U →* ℂˣ)
    (h : ∀ b (ℓ : functionals U χ (R b)) v, ℓ.val (T b v) = ℓ.val v) :
    FixesGeneric T D U χ := by
  rintro ⟨b,i⟩ ha y
  let S := D b
  have hi : Nontrivial (functionals U χ (S.rep i)) := ha
  obtain ⟨ℓ,hℓ⟩ := exists_ne (0 : functionals U χ (S.rep i))
  let E := (T b).comp (S.inc i) - S.inc i
  have noLeftInv (p : (R b).IntertwiningMap (S.rep i)) (hp : ∀ z, p (E z) = z) : False := by
    apply hℓ
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    have he : (functionalsComap p ℓ).val (E z) = ℓ.val z := by
      rw [functionalsComap_apply, hp]
    rw [← he]
    change (functionalsComap p ℓ).val (T b (S.inc i z) - S.inc i z) = 0
    rw [map_sub, h, sub_self]
  have hE : E y = 0 := by
    rw [← S.total (E y)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := S.irr i
    have := S.irr j
    let F := (S.proj j).comp E
    rcases Representation.IsIrreducible.bijective_or_eq_zero F with hbij | hzero
    · let e := F.ofBijective hbij
      exact (noLeftInv (e.symm.toIntertwiningMap.comp (S.proj j))
        (fun z => e.toLinearEquiv.symm_apply_apply z)).elim
    · have hz : S.proj j (E y) = 0 := congrArg (fun f => f y) hzero
      rw [hz, map_zero]
  exact sub_eq_zero.mp hE
end Transport

section Pieces
variable {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (hc : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K)

include hc in
set_option maxHeartbeats 3600000 in
private theorem coverPiece (C : Cover.{u,v,w,i,g,r,o,a,j,l,t} P) (S : C.E.Series)
    (d : FixedClass C.E.C C.E.W) :
    ∃ b : P.residualOcc, selectedPiece (H := P.H) (P.pairedAt b).selfMap
      (paired (model P) (identity P) (C.T d.val) (C.E.pairing S d)) := by
  rcases d with ⟨d,hd⟩
  let _ := S.fin
  obtain ⟨b,k,hk⟩ := S.onto d
  subst d
  let d := S.label b k
  let D : FixedClass C.E.C C.E.W := ⟨d,hd⟩
  let i := (S.pieces b).inc k
  let p := (S.pieces b).proj k
  let E := openSubgroupInductionEquiv P.parabolic (identity P) (P.twistAt b) C.E.cover
  let ι := includeSection (model P) (identity P) (P.inducingAt b) C.E.cover (C.E.inclusion i)
  let π := (smoothInducedMap (intersection P) (C.E.projection p)).comp E.toIntertwiningMap
  have hι (f : SmoothFunctions (intersection P) (C.E.σ d)) (y : P.H) :
      eval _ _ (ι f) y = i (eval _ _ f y) := by
    exact congrArg (fun x => eval _ _ x y)
      (E.apply_symm_apply (smoothInducedMap (intersection P) (C.E.inclusion i) f))
  refine ⟨b,ι,π,?_,?_⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext h
    change p (eval _ _ (ι f) (h : (P.B.group P.x).X)) = eval _ _ f h
    rw [hι]
    exact (S.pieces b).retract k _
  · intro f
    apply E.injective
    apply Subtype.ext
    apply Subtype.ext
    funext h
    change (P.pairedAt b).extension (output (model P) (identity P) (P.inducingAt b)
      (P.pairedAt b) (ι f) h) = eval _ _ (ι (paired (model P) (identity P) (C.T d)
        (C.E.pairing S D) f)) (h : (P.B.group P.x).X)
    have ho : output (model P) (identity P) (P.inducingAt b) (P.pairedAt b) (ι f) h =
        i (eval (intersection P) (C.E.τ d) (C.T d f) h) := by
      apply separate hc (C.E.packet.admissible b).1
      intro ℓ
      let m : SmoothDual (res C.E.L P.inducingAt b) :=
        ⟨ℓ.val, isSmoothVector_comp C.E.L.toSubgroup.subtype continuous_subtype_val ℓ.property⟩
      let : IsTopologicalGroup C.E.L := inferInstanceAs (IsTopologicalGroup C.E.L.toSubgroup)
      apply (C.full b (ι f) h m).compare (C.integral d f h (contragredientMap i m))
      intro n
      let y : identity P := ⟨(lift P).rep⁻¹ * n * h, (identity P).mul_mem
        ((identity P).mul_mem ((identity P).inv_mem C.D.lift) (C.D.inside n.property)) h.property⟩
      exact (congrArg m.val (hι f y)).trans (onH_apply (identity P)
        (fun x => (contragredientMap i m).val (eval _ _ f x)) y).symm
    rw [hι, ho]
    exact S.fixed D b i _

private def restrictPiece (P : TablePlace.{u,v,w,i,g,r,o,a}) (b : P.residualOcc) :
    Representation.IntertwiningMap (restrictedInd P.R P.p b) (P.piece b) where
  toLinearMap :=
    { toFun := openSubgroupInductionRestrict P.parabolic (identity P) (P.twistAt b)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  isIntertwining' _ := rfl

include hc in
set_option maxHeartbeats 2400000 in
private theorem insidePiece (I : Inside.{u,v,w,i,g,r,o,a,l,t} P) (b : P.residualOcc) :
    selectedPiece (H := P.H) (P.pairedAt b).selfMap (I.connectedOperator b) := by
  obtain ⟨ι,hι,_⟩ := twoPieceInduction P.parabolic (identity P) I.ε I.inside I.outside
    I.square I.cover (P.twistAt b)
  refine ⟨ι,restrictPiece P b,?_,?_⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext h
    exact hι.1 f h
  · intro f
    obtain ⟨hon,hoff⟩ := I.onSections hc b ι hι f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (P.pairedAt b).extension (P.translated b (ι f) x) =
      eval _ _ (ι (I.connectedOperator b f)) x
    by_cases hx : x ∈ P.H
    · exact (hon ⟨x,hx⟩).trans (hι.1 _ ⟨x,hx⟩).symm
    · exact (congrArg (P.pairedAt b).extension (hoff x hx)).trans
        ((P.pairedAt b).extension.toLinearMap.map_zero.trans
          (hι.2 (I.connectedOperator b f) x hx).symm)
end Pieces

set_option maxHeartbeats 3800000 in
/-- The paired action on selected connected inductions: equivariant retracts
with operator-compatible inclusions, and fixedness on selected generic summands. -/
theorem selectedAction : SelectedActionStatement.{u,v,w,i,g,r,o,a,j,l,t,k,b,s,m} := by
  intro P _ _ hc Z W _ _ Y T hsel
  have pieces (z : Z) : ∃ b : P.residualOcc,
      selectedPiece (H := P.H) (P.pairedAt b).selfMap (T z) := by
    rcases hsel with ⟨C,S,pick,hpair,ho⟩ | ⟨I,pick,hpair⟩
    · obtain ⟨ν,hν,orbit⟩ := ho
      obtain ⟨d,hd⟩ := orbit z
      have h : (C.E.tag d).map pick = some z := hd.1
      obtain ⟨d',_,hz⟩ := Option.map_eq_some_iff.mp h
      subst z
      obtain ⟨b,hb⟩ := coverPiece hc C S d'
      exact ⟨b,untwistPair P.c C.ε C.conj hb (hpair d')⟩
    · obtain ⟨b,rfl⟩ := pick.surjective z
      exact ⟨b,untwistPair P.c I.ε I.conj (insidePiece hc I b) (hpair b)⟩
  refine ⟨pieces, ?_⟩
  intro N η U χ e he hfull
  have hT (d) (ℓ : functionals U χ (Y d)) (v) : ℓ.val (T d v) = ℓ.val v := by
    obtain ⟨b,hb⟩ := pieces d
    exact onPiece hb e he (hfull ((P.B.packet P.p.residual).toSupport b)) ℓ v
  exact ⟨hT,fun Δ => fixesGenericOfFixed T Δ U χ hT⟩

end Langlands.Endoscopy.Tempered
