import Langlands.Ngo.FramedCameralRestriction
import Langlands.Ngo.Local.CameralSchemeNormalization
import Langlands.Ngo.Local.LieDefectIndexProof
import Langlands.AlgebraicGeometry.NormalizationDefect.CompletedRestriction
import Langlands.AlgebraicGeometry.NormalizationDefect.Completion
import Langlands.AlgebraicGeometry.NormalizationDefect.Germs

/-! # Summing defects using framed completions -/

noncomputable section
universe u v w z r
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.AlgebraicGeometry
open SemidirectProduct IsLocalRing
open scoped Langlands.Ngo.Local
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Ngo.Hitchin

variable {K : Type u} [Field K] [IsAlgClosed K]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base) (hk : GoodCharacteristic K β)
    {Θ : Type w} [Group Θ] {act : Θ →* P.Aut}
    {S Y Z : Scheme.{u}} (y : Y ⟶ S) [IsFinite y] {ξ : Z ⟶ Y} (hξ : IsCurveNormalization ξ)
    [IsNoetherian S] (hs : topologicalKrullDim S ≤ 1)
    (ρ : P.weylGroup ⋊[weylAction act] Θ →* Aut Y)
    (σ : P.weylGroup ⋊[weylAction act] Θ →* Aut Z)
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)

include hk hξ hs hσ in
/-- A Weyl-equivariant presentation over a completion gives a Cartesian
normalization square with Weyl-equivariant top map. -/
lemma lift_completed_cameral (a : toralInvariants K P →ₐ[K] PowerSeries K)
    (ha : a (rootDiscriminant K P) ≠ 0) [Module.Finite (PowerSeries K) (Local.cameralAlgebra a)]
    (d : Spec (.of (PowerSeries K)) ⟶ S)
    (hd : let A := S.presheaf.stalk (d (closedPoint (PowerSeries K)))
          ∃ e : AdicCompletion (maximalIdeal A) A ≃+* PowerSeries K,
            ∀ b, e (algebraMap A _ b) = (Scheme.stalkClosedPointTo d).hom b)
    (f : Spec (.of (Local.cameralAlgebra a)) ⟶ Y)
    (sy : IsPullback f (Defect.Affine.specMap (algebraMap (PowerSeries K) (Local.cameralAlgebra a))) y d)
    (hf : ∀ w : P.weylGroup, f ≫ (ρ (inl w)).asIso.hom =
      Defect.Affine.specMap (Local.cameralAction a w⁻¹).toRingHom ≫ f) :
    ∃ p : Spec (.of (Local.normalizedCameral a)) ⟶ Z,
      IsPullback p (Local.cameralNormalizationMap a) ξ f ∧
      ∀ w : P.weylGroup, p ≫ (σ (inl w)).asIso.hom =
        Defect.Affine.specMap (Local.normalizedAction a w⁻¹).toRingHom ≫ p := by
  have hn := Defect.normalization_completed hs y hξ d hd sy (IsPullback.of_hasPullback ξ f).flip
  obtain ⟨e, he, _, hw⟩ := Local.cameralSchemeNormalization_iso β hk a ha hn
  have he' : e.inv ≫ pullback.snd ξ f = Local.cameralNormalizationMap a := by
    rw [Iso.inv_comp_eq]
    exact he.symm
  have h : e.inv ≫ pullback.fst ξ f ≫ ξ = Local.cameralNormalizationMap a ≫ f := by
    rw [pullback.condition, ← Category.assoc, he']
  refine ⟨e.inv ≫ pullback.fst ξ f,
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, h]⟩ e.symm rfl he', fun w => ?_⟩
  let g := pullback.lift (pullback.fst ξ f ≫ (σ (inl w)).asIso.hom)
    (pullback.snd ξ f ≫ Defect.Affine.specMap (Local.cameralAction a w⁻¹).toRingHom)
    (by rw [Category.assoc, hσ, pullback.condition_assoc, Category.assoc, hf])
  have hg := hw w g (pullback.lift_snd ..)
  have hi : Defect.Affine.specMap (Local.normalizedAction a w⁻¹).toRingHom ≫ e.inv =
      e.inv ≫ g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, ← Category.assoc _ e.inv, hi, Category.assoc]
  exact congrArg (fun k => e.inv ≫ k) (pullback.lift_fst ..).symm

variable {I : Type r} [Fintype I] [Finite Θ]
    (a : I → toralInvariants K P →ₐ[K] PowerSeries K)
    [∀ i, Module.Finite (PowerSeries K) (Local.cameralAlgebra (a i))]
    (d : I → Θ → (Spec (.of (PowerSeries K)) ⟶ S))
    (hd : ∀ i θ, let A := S.presheaf.stalk (d i θ (closedPoint (PowerSeries K)))
          ∃ e : AdicCompletion (maximalIdeal A) A ≃+* PowerSeries K,
            ∀ b, e (algebraMap A _ b) = (Scheme.stalkClosedPointTo (d i θ)).hom b)
    (f : ∀ i, Spec (.of (Local.cameralAlgebra (a i))) ⟶ Y)
    (sy : ∀ i θ, IsPullback (f i ≫ (ρ (inr θ)⁻¹).asIso.hom)
      (Defect.Affine.specMap (algebraMap (PowerSeries K) (Local.cameralAlgebra (a i)))) y (d i θ))

omit [IsAlgClosed K] [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] in
include hξ hσ hd sy in
private theorem restriction_bijective (hY : topologicalKrullDim Y = 1) (q : Y ⟶ Spec (.of K))
    (hρ : ∀ g, (ρ g).asIso.hom ≫ q = q) (hy : ∀ i, f i ≫ q = Local.cameralStructure (a i))
    (p : ∀ i, Spec (.of (Local.normalizedCameral (a i))) ⟶ Z)
    (sz : ∀ i, IsPullback (p i) (Local.cameralNormalizationMap (a i)) ξ (f i))
    (centres : let x := fun j : I × Θ => d j.1 j.2 (closedPoint (PowerSeries K))
      Function.Injective x ∧ (∀ i, IsClosed ({x i} : Set S)) ∧
        Modules.stalkSupport ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)) ⊆ Set.range x) :
    Function.Bijective (framedCameralRestriction ρ σ hσ hρ a f p (fun i => (sz i).w) hy) := by
  let E := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
  let x := fun j : I × Θ => d j.1 j.2 (closedPoint (PowerSeries K))
  obtain ⟨hinj, hcl, hsup⟩ := centres
  have : IsNoetherian Y := stacks_isNoetherian_of_locallyOfFiniteType y
  have : IsFinite ξ := hξ.1
  have : E.IsQuasicoherent := Defect.pushforward_quasicoherent y ξ hξ
  have : E.IsFiniteType := Defect.pushforward_finite_type y ξ hξ
  have hfin := Defect.pushforward_finite_support y ξ hY hξ
  have sq (i : I) (θ : Θ) : IsPullback (p i ≫ (σ (inr θ)⁻¹).asIso.hom)
      (Local.cameralNormalizationMap (a i)) ξ (f i ≫ (ρ (inr θ)⁻¹).asIso.hom) :=
    (sz i).paste_horiz (IsPullback.of_horiz_isIso ⟨hσ _⟩)
  choose e he using fun (j : I × Θ) => Defect.completed_pull y ξ (d j.1 j.2)
    (hd j.1 j.2) (Defect.stalk_finiteLength E hfin (x j)) (sy j.1 j.2) (sq j.1 j.2)
  let g := Equiv.ofBijective _ (Defect.germPi_bijective E x hinj hcl hsup)
  let u (j : I × Θ) := (e j).trans (Local.cameralSectionsEquiv (a j.1)).toEquiv
  let c : (∀ j : I × Θ, Local.normalizationQuotient (a j.1)) ≃
      (∀ i, Θ → Local.normalizationQuotient (a i)) :=
    ⟨fun s i θ => s (i,θ), fun t j => t j.1 j.2, fun _ => rfl, fun _ => rfl⟩
  let l := (g.trans (Equiv.piCongrRight u)).trans c
  suffices eq : ⇑(framedCameralRestriction ρ σ hσ hρ a f p (fun i => (sz i).w) hy) = ⇑l by
    rw [eq]
    exact l.bijective
  funext s i θ
  change Local.cameralSectionsEquiv (a i) (Defect.pull (sz i).w (Defect.pull (hσ (inr θ)⁻¹) s)) =
    Local.cameralSectionsEquiv (a i) (e (i,θ) (E.presheaf.germ ⊤ (x (i,θ)) trivial s))
  exact congrArg (Local.cameralSectionsEquiv (a i)) ((Defect.pull_comp (sz i).w (hσ (inr θ)⁻¹) s).trans (he (i,θ) s).symm)

include hk hξ hs hσ hd sy in
/-- The equivariant defect is the sum of local Lie defects provided that the
deck translates of the framed centres are distinct and cover the support of
the direct image of the normalization quotient. -/
theorem framed_disc_sum (hY : topologicalKrullDim Y = 1) (q : Y ⟶ Spec (.of K))
    (hρ : ∀ g, (ρ g).asIso.hom ≫ q = q)
    (ha : ∀ i, a i (rootDiscriminant K P) ≠ 0)
    (hf : ∀ i (w : P.weylGroup), f i ≫ (ρ (inl w)).asIso.hom =
      Defect.Affine.specMap (Local.cameralAction (a i) w⁻¹).toRingHom ≫ f i)
    (hy : ∀ i, f i ≫ q = Local.cameralStructure (a i))
    (centres : let x := fun j : I × Θ => d j.1 j.2 (closedPoint (PowerSeries K))
      Function.Injective x ∧ (∀ i, IsClosed ({x i} : Set S)) ∧
        Modules.stalkSupport ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)) ⊆ Set.range x) :
    equivariantNormalizationDefect K q ξ ρ σ hσ hρ (dualLatticeAction K (deckCharacterAction act)) =
      ∑ i, Local.lieDefectDimension (a i) := by
  have : ∀ i, Module.Finite K (Local.lieDefect (a i)) := fun i =>
    (Local.lieDefectIndex K ι M N P β hk (a i) (ha i)).choose_spec.1
  have sy₁ (i : I) : IsPullback (f i)
      (Defect.Affine.specMap (algebraMap (PowerSeries K) (Local.cameralAlgebra (a i)))) y (d i 1) := by
    have h := sy i 1
    rw [map_one, inv_one, map_one] at h
    change IsPullback (f i ≫ 𝟙 Y) _ _ _ at h
    rwa [Category.comp_id] at h
  choose p sz hp using fun i => lift_completed_cameral β hk y hξ hs ρ σ hσ
    (a i) (ha i) (d i 1) (hd i 1) (f i) (sy₁ i) (hf i)
  apply framedCameralRestriction_sum ρ σ hσ hρ a f p (fun i => (sz i).w) hy hf hp
  exact restriction_bijective y hξ ρ σ hσ a d hd f sy hY q hρ hy p sz centres

end Langlands.Ngo.Hitchin
