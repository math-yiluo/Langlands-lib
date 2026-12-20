import Langlands.Endoscopy.GenericIntertwining.ComponentParabolic
import Langlands.Endoscopy.GenericIntertwining.Jacquet
import Langlands.Representation.Aubert.General.SemidirectRestriction
import Langlands.Representation.Aubert.General.SubgroupOfModulus
import Langlands.Representation.Whittaker.Transport

/-! # Restricting normalized models and projecting to a Levi summand -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open Induction Aubert.General

universe g v w

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    {D E : Parabolic G} (hN : D.N ≤ H) (hR : E.N ≤ H)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- Intersect with a subgroup containing the radical, as a parabolic in that subgroup. -/
abbrev part (hN : D.N ≤ H) : Parabolic H where
  P := D.P.subgroupOf H
  M := D.M.subgroupOf H
  N := D.N.subgroupOf H
  closed := D.closed.preimage continuous_subtype_val
  split := by
    refine ⟨Subgroup.comap_mono D.split.levi_le, Subgroup.comap_mono D.split.unipotent_le,
      normalizes_subgroupOf D.split.le_normalizer, ?_⟩
    apply Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mpr
    intro q
    let p : D.P := ⟨q.val.val, q.property⟩
    let m := D.split.projection p
    have hm : m.val ∈ H := Reflection.projection_mem hN p q.val.property
    refine ⟨⟨⟨⟨m.val,hm⟩, D.split.levi_le m.property⟩, m.property⟩,
      D.split.projection_inv_mul_mem p, ?_⟩
    intro n hn
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg Subtype.val ((D.split.projection_eq_iff p
      ⟨n.val.val.val,n.property⟩).mpr hn)).symm

/-- Restrict a lift whose representative belongs to the subgroup. -/
def partLift (hN : D.N ≤ H) (hR : E.N ≤ H) (w : Lift D E) (hw : w.rep ∈ H) :
    Lift (part hN) (part hR) where
  rep := ⟨w.rep,hw⟩
  carries g := w.carries g.val

/-- Restriction of the Levi action, with the Levi viewed as a subgroup of `H`. -/
abbrev leviPart (hN : D.N ≤ H) (π : Representation ℂ D.M V) :
    Representation ℂ (part hN).M V := π.comp (H.subtype.subgroupComap D.M)

theorem part_projection (p : (part hN).P) :
    H.subtype.subgroupComap D.M ((part hN).split.projection p) =
      D.split.projection (H.subtype.subgroupComap D.P p) :=
  ((D.split.projection_eq_iff (H.subtype.subgroupComap D.P p)
    (H.subtype.subgroupComap D.M ((part hN).split.projection p))).mpr
      ((part hN).split.projection_inv_mul_mem p)).symm

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
    (ho : IsOpen (H : Set G))
    {π : Representation ℂ D.M V} {σ : Representation ℂ (part hN).M W}

include ho in
theorem part_half (p : (part hN).P) :
    (part hN).half.toMonoidHom p = D.half.toMonoidHom (H.subtype.subgroupComap D.P p) := by
  have eq := closedNormalizerCharacter_subgroupOf_of_mem H D.N (H.isClosed_of_isOpen ho)
    D.closed hN p.val (D.split.le_normalizer p.property) ((part hN).split.le_normalizer p.property)
  apply Units.ext
  change (↑↑(NNReal.sqrt ((HaarModulus.closedNormalizerCharacter (D.N.subgroupOf H)
    (D.closed.preimage continuous_subtype_val) ⟨p.val,(part hN).split.le_normalizer p.property⟩).val)) : ℂ) = _
  rw [eq]
  rfl

/-- A map from the restricted Levi to a constituent descends to normalized coefficients. -/
def partMap (ho : IsOpen (H : Set G)) (T : (leviPart hN π).IntertwiningMap σ) :
    Representation.IntertwiningMap
      ((Reflection.fullCoefficient D π).comp (H.subtype.subgroupComap D.P))
      (Reflection.fullCoefficient (part hN) σ) where
  toLinearMap := T.toLinearMap
  isIntertwining' p := by
    ext x
    change T.toLinearMap ((D.half.toMonoidHom (H.subtype.subgroupComap D.P p) : ℂ) •
      π (D.split.projection (H.subtype.subgroupComap D.P p)) x) =
      ((part hN).half.toMonoidHom p : ℂ) • σ ((part hN).split.projection p) (T.toLinearMap x)
    erw [map_smul, part_half hN ho p, ← part_projection hN p]
    exact congrArg ((D.half.toMonoidHom (H.subtype.subgroupComap D.P p) : ℂ) • ·)
      (T.isIntertwining _ _ ((part hN).split.projection p) x)

/-- Restrict the argument to `H` and act on the values by `T`. -/
def project (ho : IsOpen (H : Set G)) (T : (leviPart hN π).IntertwiningMap σ) :
    Representation.IntertwiningMap ((D.ind π).comp H.subtype) ((part hN).ind σ) where
  toFun f := smoothInducedMap _ (partMap hN ho T)
    (openSubgroupInductionRestrict D.P ⟨H,ho⟩ (Reflection.fullCoefficient D π) f)
  map_add' f g := map_add (smoothInducedMap _ (partMap hN ho T))
    (openSubgroupInductionRestrict D.P ⟨H,ho⟩ (Reflection.fullCoefficient D π) f)
    (openSubgroupInductionRestrict D.P ⟨H,ho⟩ (Reflection.fullCoefficient D π) g)
  map_smul' c f := map_smul (smoothInducedMap _ (partMap hN ho T)) c
    (openSubgroupInductionRestrict D.P ⟨H,ho⟩ (Reflection.fullCoefficient D π) f)
  isIntertwining' _ := rfl

theorem project_eval (T : (leviPart hN π).IntertwiningMap σ) (f : D.sections π) (x : H) :
    (part hN).eval σ (project hN ho T f) x = T (D.eval π f x.val) := rfl

/-- The same linear map works on the Weyl-transformed inducing actions. -/
def moved (hR : E.N ≤ H) (w : Lift D E) (hw : w.rep ∈ H)
    (T : (leviPart hN π).IntertwiningMap σ) :
    (leviPart hR (w.act π)).IntertwiningMap ((partLift hN hR w hw).act σ) where
  toLinearMap := T.toLinearMap
  isIntertwining' m := T.isIntertwining' ((partLift hN hR w hw).levi.symm m)

/-- Projection by a fixed map on the carrier preserves flat sections. -/
theorem project_flat {K : Subgroup G} {π : ℂ → Representation ℂ D.M V}
    {σ : ℂ → Representation ℂ (part hN).M W}
    (T : ∀ z, (leviPart hN (π z)).IntertwiningMap (σ z))
    (hT : ∀ z, (T z).toLinearMap = (T 0).toLinearMap)
    {f : ∀ z, D.sections (π z)} (hf : Flat D K π f) :
    Flat (part hN) (K.subgroupOf H) σ (fun z => project hN ho (T z) (f z)) := by
  intro z k hk
  change (T z).toLinearMap (D.eval (π z) (f z) k.val) =
    (T 0).toLinearMap (D.eval (π 0) (f 0) k.val)
  rw [hT, hf z k.val hk]

/-- For a parabolic meeting both components and an equivalence on restricted
Levi actions, restriction and projection is an isomorphism. -/
def restrictEquiv {ε : G} (r : Reflection H ε) (ho : IsOpen (H : Set G)) (hP : ¬ D.P ≤ H)
    (e : (leviPart hN π).Equiv σ) :
    Representation.Equiv ((D.ind π).comp H.subtype) ((part hN).ind σ) :=
  (r.coveredEquiv ho hP (Reflection.fullCoefficient D π)).trans
    (smoothInducedEquiv _ (Representation.Equiv.mk e.toLinearEquiv
      (partMap hN ho e.toIntertwiningMap).isIntertwining'))

theorem restrictEquiv_apply {ε : G} (r : Reflection H ε) (hP : ¬ D.P ≤ H)
    (e : (leviPart hN π).Equiv σ) (f : D.sections π) :
    restrictEquiv hN r ho hP e f = project hN ho e.toIntertwiningMap f := rfl

open Whittaker

/-- Pull a functional through an equivalence on the open component. -/
def restrictFunctionals {U : Subgroup G} (hU : U ≤ H) (χ : U →* ℂˣ)
    {ρ : Representation ℂ G V} {τ : Representation ℂ H W}
    (e : Representation.Equiv (ρ.comp H.subtype) τ) :
    componentSpace hU χ τ ≃ₗ[ℂ] functionals U χ ρ := by
  rw [← componentSpace_restrict hU χ ρ]
  exact {
    toLinearMap := functionalsComap e.toIntertwiningMap
    invFun := functionalsComap e.symm.toIntertwiningMap
    left_inv := by
      intro ℓ
      apply Subtype.ext
      exact LinearMap.ext (fun x => congrArg ℓ.val (e.toLinearEquiv.apply_symm_apply x))
    right_inv := by
      intro ℓ
      apply Subtype.ext
      exact LinearMap.ext (fun x => congrArg ℓ.val (e.toLinearEquiv.symm_apply_apply x)) }

include ho in
theorem restrict_finrank {ε : G} (r : Reflection H ε) (hP : ¬ D.P ≤ H)
    {U : Subgroup G} (hU : U ≤ H) (χ : U →* ℂˣ) (e : (leviPart hN π).Equiv σ) :
    Module.finrank ℂ (functionals U χ (D.ind π)) =
      Module.finrank ℂ (componentSpace hU χ ((part hN).ind σ)) :=
  (restrictFunctionals hU χ (restrictEquiv hN r ho hP e)).finrank_eq.symm

end Langlands.Endoscopy.GenericIntertwining.Component
