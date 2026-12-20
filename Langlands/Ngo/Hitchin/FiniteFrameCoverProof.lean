import Langlands.Ngo.Hitchin.FiniteFrameCover
import Langlands.Ngo.Endoscopy.MonodromyProof

/-! # Finite frame schemes and connectedness for surjective monodromy -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale

universe u v

namespace Langlands.Ngo.EtaleRightTorsor

open Monodromy

namespace FrameCover

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {D : Type v} [Group D] (τ : EtaleRightTorsor X D)

section Coordinates

variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A] (e : D ≃ A)

/-- A chosen frame identifies sections with continuous maps to a discrete copy of the group. -/
def coordinates {T : Over X} (a : τ.F.obj (op T)) : τ.F.obj (op T) ≃ C(↥T.left, A) :=
  let c : τ.F.obj (op T) ≃ LocallyConstant T.left D :=
    { toFun := coord τ a
      invFun := τ.act a
      left_inv := act_coord τ a
      right_inv := fun d => coord_eq τ a _ (d := d) rfl }
  (c.trans (LocallyConstant.congrRight e)).trans
    { toFun := fun d => d.toContinuousMap
      invFun := fun g => ⟨g, (IsLocallyConstant.iff_continuous g).mpr g.continuous⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include e in
theorem small : FunctorToTypes.Small.{u} τ.F := by
  intro T
  rcases isEmpty_or_nonempty (τ.F.obj T) with h | h
  · infer_instance
  · exact small_map (coordinates τ e (T := T.unop) h.some)

variable [FunctorToTypes.Small.{u} τ.F]

theorem shrink_sheaf : Presheaf.IsSheaf (Scheme.etaleTopology.over X)
    (FunctorToTypes.shrink.{u} τ.F) := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_of_nat_equiv (fun _ => equivShrink _)
    (fun _ _ _ _ => by simp) ((isSheaf_iff_isSheaf_of_type _ _).mp τ.sheaf)

/-- The coordinate description is natural over each trivializing scheme. -/
def localIso {U : Over X} (a : τ.F.obj (op U)) :
    (Over.map U.hom).op ⋙ FunctorToTypes.shrink.{u} τ.F ≅
      (Over.forget U.left).op ⋙ continuousMapPresheaf.{u, u} A := by
  let f (V : Over U.left) : (Over.map U.hom).obj V ⟶ U := Over.homMk V.hom rfl
  refine NatIso.ofComponents (fun V => ((equivShrink.{u} _).symm.trans
    (coordinates τ e (τ.F.map (f V.unop).op a))).toIso) ?_
  intro V W i
  ext p
  apply ContinuousMap.ext
  intro t
  let j := (Over.map U.hom).map i.unop
  let q := (equivShrink.{u} (τ.F.obj ((Over.map U.hom).op.obj V))).symm p
  have hj : j ≫ f V.unop = f W.unop := Over.OverMorphism.ext (Over.w i.unop)
  apply congrArg e
  change coord τ (τ.F.map (f W.unop).op a)
    ((equivShrink.{u} _).symm (equivShrink.{u} _ (τ.F.map j.op q))) t =
    coord τ (τ.F.map (f V.unop).op a) q (j.left t)
  rw [Equiv.symm_apply_apply, ← hj, ← res_comp, coord_map]
  rfl

end Coordinates

/-- A finite torsor on an arbitrary base is represented by a finite étale surjection. -/
theorem represent [Finite D] :
    ∃ (P : Over X) (s : τ.F.obj (op P)),
      IsFinite P.hom ∧ Etale P.hom ∧ Surjective P.hom ∧
      ∀ V : Over X, Function.Bijective fun t : V ⟶ P => τ.F.map t.op s := by
  obtain ⟨𝒰, ha⟩ := τ.locally_nonempty
  let A := Shrink.{u} D
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let e : D ≃ A := equivShrink _
  have := small τ e
  obtain ⟨Y, g, hg, het, ⟨r⟩⟩ := finiteLocallyConstantRepresentable X
    (FunctorToTypes.shrink.{u} τ.F) (shrink_sheaf τ)
    ⟨𝒰, fun i => ⟨A, inferInstance, ⟨localIso τ e (ha i).some⟩⟩⟩
  let P := Over.mk g
  let s : τ.F.obj (op P) := (equivShrink.{u} _).symm (r.homEquiv (𝟙 P))
  refine ⟨P, s, hg, het, ⟨?_⟩, ?_⟩
  · intro x
    obtain ⟨i, y, rfl⟩ := ((Scheme.presieve₀_mem_precoverage_iff _).1 𝒰.mem₀).1 x
    let b : Over.mk (𝒰.f i) ⟶ P := r.homEquiv.symm (equivShrink _ (ha i).some)
    exact ⟨b.left y, show (b.left ≫ P.hom) y = _ by rw [Over.w]; rfl⟩
  · intro V
    let E : (V ⟶ P) ≃ τ.F.obj (op V) := r.homEquiv.trans (equivShrink _).symm
    have he (t : V ⟶ P) : E t = τ.F.map t.op s := by
      change (equivShrink.{u} _).symm (r.homEquiv t) = _
      rw [r.homEquiv_eq]
      exact Equiv.symm_apply_apply (equivShrink.{u} _) (τ.F.map t.op s)
    exact (funext he : (fun t => E t) = _) ▸ E.bijective

variable [ConnectedSpace X] [IsLocallyNoetherian X]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X}

omit [ConnectedSpace X] in
/-- Transport preserves the connected component of a geometric lift. -/
theorem transport_mem (P : Cover X) (y : Fiber x P) (γ : endoscopicPiOne x) :
    pt (transport γ P y) ∈ connectedComponent (pt y) := by
  obtain ⟨C, _, i, hi, hr⟩ := component P (pt y)
  obtain ⟨c, hc⟩ := factor i y (hr.symm ▸ mem_connectedComponent)
  rw [← hr, ← hc, move]
  exact ⟨pt (transport γ C c), rfl⟩

/-- On the representing scheme, a surjective monodromy homomorphism makes the
geometric fibre a single orbit. Every component meets that fibre. -/
theorem connected {q : τ.Frame x} {ρ : endoscopicPiOne x →* D}
    (h : τ.HasMonodromy x q ρ) (hsur : Function.Surjective ρ)
    (P : Cover X) (s : τ.F.obj (op P.obj))
    (hu : ∀ V : Over X, Function.Bijective fun t : V ⟶ P.obj => τ.F.map t.op s) :
    ConnectedSpace P.obj.left := by
  obtain ⟨_, Y, w, a, _, hγ⟩ := h
  obtain ⟨b, hb⟩ := (hu Y.obj).2 a
  change τ.F.map b.op s = a at hb
  let y : Fiber x P := w ≫ b
  have orbit (z : Fiber x P) : ∃ γ : endoscopicPiOne x, transport γ P y = z := by
    let d := coord τ q (τ.F.map z.op s)
    obtain ⟨γ, hd⟩ := hsur (d (IsLocalRing.closedPoint Ω))
    have he : LocallyConstant.const (Over.mk x).left (ρ γ) = d := by
      ext t
      rw [show t = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
      exact hd
    refine ⟨γ, (hu (Over.mk x)).1 ?_⟩
    change τ.F.map (transport γ P (w ≫ b)).op s = τ.F.map z.op s
    rw [move, ← res_comp, hb, hγ, he]
    exact act_coord τ _ _
  refine connectedSpace_iff_connectedComponent.mpr ⟨pt y, Set.eq_univ_of_forall fun t => ?_⟩
  obtain ⟨z, hz⟩ := meets x P t
  obtain ⟨γ, rfl⟩ := orbit z
  rw [connectedComponent_eq (transport_mem P y γ), ← connectedComponent_eq hz]
  exact mem_connectedComponent

end FrameCover

/-- Finite étale representability and the pointed connected cover of the image of monodromy. -/
theorem finiteFrameCover : FiniteFrameCoverStatement.{u, v} := by
  intro X D _
  constructor
  · intro _ τ
    exact FrameCover.represent τ
  intro _ _ Ω _ _ x τ p ρ hρ
  have hf : Finite ρ.range := hρ.1.range_finite.to_subtype
  have hl : IsLocallyConstant ρ.rangeRestrict :=
    IsLocallyConstant.desc _ Subtype.val hρ.1 Subtype.val_injective
  obtain ⟨σ, q, hq⟩ := (monodromy x ρ.range).1 ρ.rangeRestrict hl
  have ha := (monodromy x ρ.range).2.2.1 σ q ρ.rangeRestrict hq ρ.range.subtype τ p hρ
  obtain ⟨P, s, hfin, het, hsur, hu⟩ := FrameCover.represent σ
  obtain ⟨y, hy⟩ := (hu (Over.mk x)).2 q
  exact ⟨hf, σ, q, hq, ha, P, s, y, hfin, het, hsur,
    FrameCover.connected σ hq ρ.rangeRestrict_surjective ⟨P, hfin, het⟩ s hu, hu, hy⟩

end Langlands.Ngo.EtaleRightTorsor
