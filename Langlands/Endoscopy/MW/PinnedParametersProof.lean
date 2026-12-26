import Langlands.Endoscopy.MW.PinnedParameters
import Langlands.Endoscopy.MW.CentralClassProof
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection

/-! # Comparing the pinned center with the dual of the algebraic fundamental group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open AlgebraicFundamentalGroup Cover LocalDuality Multiplicative Nonstandard Representation

attribute [local instance] geometricAffine

namespace PinnedComparison

variable {Γ M W : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  [Group W] [TopologicalSpace W] (D : BasedDatum.{0,0,0}) (τ : Representation ℤ Γ M)
  (f : D.Y →ₗ[ℤ] M)

omit [TopologicalSpace Γ] in
private theorem centre_equiv (hf : Function.Surjective f)
    (hk : LinearMap.ker f = D.datum.corootSpan ℤ) :
    ∃ e : AnalyticDual τ ≃* dualCentre D, ∀ z y,
      (e z).val (ofAdd y) = AnalyticDual.character τ z (ofAdd (f y)) := by
  have hz (i : D.I) : f (D.datum.coroot i) = 0 := by
    rw [← LinearMap.mem_ker, hk]
    exact (D.datum.corootSpanMem ℤ i).property
  let p : AnalyticDual τ →* dualCentre D :=
    { toFun := fun z => ⟨(AnalyticDual.character τ z).comp f.toAddMonoidHom.toMultiplicative,
        fun i => by
          change AnalyticDual.character τ z (ofAdd (f (D.datum.coroot i))) = 1
          rw [hz, ofAdd_zero, map_one]⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hp : Function.Bijective p := by
    constructor
    · intro a b h
      apply (AnalyticDual.character τ).injective
      apply MonoidHom.ext
      intro x
      obtain ⟨y, hy⟩ := hf x.toAdd
      have he := congrArg (fun z : dualCentre D => z.val (ofAdd y)) h
      change AnalyticDual.character τ a (ofAdd (f y)) = AnalyticDual.character τ b (ofAdd (f y)) at he
      rw [hy] at he
      exact he
    · rintro ⟨κ, hc⟩
      let g : D.Y →ₗ[ℤ] Additive ℂˣ := κ.toAdditiveRight.toIntLinearMap
      have hg : LinearMap.ker f ≤ LinearMap.ker g := by
        rw [hk]
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact congrArg Additive.ofMul (hc i)
      let l : M →ₗ[ℤ] Additive ℂˣ := f.liftOfSurjective hf ⟨g, hg⟩
      let z := l.toAddMonoidHom.toMultiplicativeLeft
      refine ⟨(AnalyticDual.character τ).symm z, Subtype.ext (MonoidHom.ext fun y => ?_)⟩
      exact congrArg Additive.toMul (LinearMap.equivOfSurjective_apply hf hg (m := y.toAdd))
  exact ⟨MulEquiv.ofBijective p hp, fun _ _ => rfl⟩

variable (e : AnalyticDual τ ≃* dualCentre D)
  (he : ∀ z y, (e z).val (ofAdd y) = AnalyticDual.character τ z (ofAdd (f y)))

include he in
omit [TopologicalSpace Γ] in
private theorem centre_action (a b : D.datum.Aut) (s : Γ)
    (hw : ∃ w : D.datum.weylGroup, w.val * a = b)
    (ha : ∀ y, f (a.coweightMap y) = τ s⁻¹ (f y)) (z : AnalyticDual τ) :
    e (s • z) = centreAction D b (e z) := by
  obtain ⟨w, rfl⟩ := hw
  apply Subtype.ext
  change (e (s • z)).val = dualAction D (w.val * a) (e z).val
  rw [map_mul, MulAut.mul_apply]
  have h := dualAction_weyl_dualCentre D w (centreAction D a (e z))
  refine Eq.trans ?_ h.symm
  apply MonoidHom.ext
  intro y
  change (e (s • z)).val (ofAdd y.toAdd) = (e z).val (ofAdd (a.coweightMap y.toAdd))
  rw [he, he, ha]
  rfl

variable (ρ : W →ₜ* Γ) (s : W →* MulAut (dualCentre D))
  (hs : ∀ w z, e (ρ w • z) = s w (e z))

include he hs in
private theorem cocycle_equiv (hf : Function.Surjective f) :
    ∃ E : ordinaryCocycles τ ρ ≃* centralCocycles D s,
      ∀ a w, (E a).val w = e (a.val w) := by
  let p : ordinaryCocycles τ ρ →* centralCocycles D s :=
    { toFun := fun a => ⟨fun w => e (a.val w), by
        constructor
        · intro y
          have h : Continuous (AnalyticDual.coordinates τ) := continuous_induced_dom
          have h' := (continuous_apply (f y.toAdd)).comp (h.comp a.val.continuous)
          exact h'.congr fun w => (he (a.val w) y.toAdd).symm
        · intro u v
          change e (a.val (u * v)) = e (a.val u) * s u (e (a.val v))
          rw [a.property u v, map_mul, hs]⟩
      map_one' := Subtype.ext (funext fun _ => map_one e)
      map_mul' a b := Subtype.ext (funext fun w => map_mul e (a.val w) (b.val w)) }
  have hp : Function.Bijective p := by
    constructor
    · intro a b h
      exact Subtype.ext (ContinuousMap.ext fun w => e.injective
        (congrArg (fun u : centralCocycles D s => u.val w) h))
    · intro b
      have hc : Continuous (fun w => e.symm (b.val w)) := by
        apply (continuous_induced_rng (f := AnalyticDual.coordinates τ)).mpr
        apply continuous_pi
        intro x
        obtain ⟨y, rfl⟩ := hf x
        refine (b.property.1 (ofAdd y)).congr fun w => ?_
        have h := he (e.symm (b.val w)) y
        rw [MulEquiv.apply_symm_apply] at h
        exact h
      refine ⟨⟨⟨fun w => e.symm (b.val w), hc⟩, ?_⟩, Subtype.ext (funext fun w =>
        e.apply_symm_apply (b.val w))⟩
      intro u v
      apply e.injective
      change e (e.symm (b.val (u * v))) = e (e.symm (b.val u) * (ρ u • e.symm (b.val v)))
      rw [map_mul, hs, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply, b.property.2]
  exact ⟨MulEquiv.ofBijective p hp, fun _ _ => rfl⟩

include hs in
private theorem same_iff (E : ordinaryCocycles τ ρ ≃* centralCocycles D s)
    (hE : ∀ a w, (E a).val w = e (a.val w)) (a b : ordinaryCocycles τ ρ) :
    SameParameter ρ a b ↔ centralClass D s (E a) = centralClass D s (E b) := by
  rw [centralClass_eq_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e z, fun w => ?_⟩
    rw [hE, hE, hz, map_mul, map_mul, hs, map_inv]
    ac_rfl
  · rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := e.surjective u
    refine ⟨z, fun w => e.injective ?_⟩
    rw [map_mul, map_mul, hs, map_inv, ← hE, ← hE, hu]
    ac_rfl

end PinnedComparison

open PinnedComparison

variable {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (d : GaloisPinningData F (AlgebraicClosure F) G)

set_option backward.isDefEq.respectTransparency false in
omit [CharZero F] in
private theorem maximal_of_pinning : IsMaximalTorus d.inclusion := by
  have hT : IsTorus d.torus.toGrp := ⟨AlgebraicClosure F, inferInstance, inferInstance, d.isSplitTorus⟩
  let : IsAffine d.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Flat (algebraBaseMap F (AlgebraicClosure F)) := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  let : Surjective (algebraBaseMap F (AlgebraicClosure F)) := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  have hi := IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F (AlgebraicClosure F))
    d.isMaximalTorus.2.1
  exact IsMaximalTorus.of_baseChange hi d.isMaximalTorus

variable [LocallyOfFiniteType G.X.hom] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

private theorem pinned_unique {a b c} (hb : InPinnedCoordinates hG d ρ a b)
    (hc : InPinnedCoordinates hG d ρ a c) : b = c :=
  Subtype.ext (funext fun w => Subtype.ext (MonoidHom.ext fun y =>
    (hb w y.toAdd).trans (hc w y.toAdd).symm))

set_option maxHeartbeats 1050000 in
private theorem pinned_equiv :
    ∃ E : CentralParameters ρ hG ≃* WeilCocycles d ρ,
      (∀ a, InPinnedCoordinates hG d ρ a (E a)) ∧
      ∀ a b, SameParameter ρ a b ↔ centralClass _ _ (E a) = centralClass _ _ (E b) := by
  let τ := fundamentalGroupGalois F G (AlgebraicClosure F) hG
  let hT := (maximal_of_pinning d).1
  have hq := maximalTorusQuotient torusFundamental F (AlgebraicClosure F) d.torus hT
    G hG d.inclusion (maximal_of_pinning d)
  have hf : Function.Surjective (pinnedProjection hG d) := hq.1
  obtain ⟨e, he⟩ := centre_equiv (pinningDatum d) τ (pinnedProjection hG d) hf
    (hq.2 d.rootDatum d.isRootDatum)
  have hs (w : W) (z : AnalyticDual τ) : e (ρ w • z) = weilCentreAction d ρ w (e z) := by
    exact centre_action (pinningDatum d) τ (pinnedProjection hG d) e he (d.galoisAction (ρ w))
      (pinningStar d (ρ w)).val (ρ w) (d.exists_weyl_mul_galoisAction_eq_starAction (ρ w))
      (fun y => LinearMap.congr_fun
        ((torusFundamentalMap F (AlgebraicClosure F) d.torus hT G hG d.inclusion).isIntertwining'
          (ρ w)⁻¹) y) z
  obtain ⟨E, hE⟩ := cocycle_equiv (pinningDatum d) τ (pinnedProjection hG d) e he ρ
    (weilCentreAction d ρ) hs hf
  refine ⟨E, ?_, same_iff _ τ e ρ _ hs E hE⟩
  intro a w y
  rw [hE]
  exact he _ _

private theorem realizes [TopologicalSpace F] (E : CentralParameters ρ hG ≃* WeilCocycles d ρ)
    (hE : ∀ a, InPinnedCoordinates hG d ρ a (E a))
    (heq : ∀ a b, SameParameter ρ a b ↔ centralClass _ _ (E a) = centralClass _ _ (E b))
    (L : TorusLaw ρ) (R : CharacterFamily ρ) (hR : ExtendsLaw ρ L R) :
    (∃! ω, RealizesCharacters hG d ρ R ω) ∧
      ∀ ω, RealizesCharacters hG d ρ R ω → ∀ c, PointContinuous hG (ω c) := by
  let q : CentralParameters ρ hG →* WeilClass d ρ := (centralClass _ _).comp E.toMonoidHom
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective _).comp E.surjective
  have hk : q.ker ≤ (R G hG).ker := by
    intro a ha
    have h : q a = q 1 := (show q a = 1 from ha).trans (map_one q).symm
    exact (hR.2.2.1 G hG a 1 ((heq a 1).mpr h)).trans (map_one (R G hG))
  constructor
  · let ω := q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
      ⟨R G hG, hk⟩
    have hω (a) : ω (q a) = R G hG a := q.liftOfRightInverse_comp_apply _ _ ⟨R G hG, hk⟩ a
    refine ⟨ω, ?_, ?_⟩
    · intro a b hb
      rw [pinned_unique hG d ρ hb (hE a)]
      exact hω a
    · intro ψ hψ
      apply MonoidHom.ext
      intro c
      obtain ⟨a, rfl⟩ := hq c
      exact (hψ a (E a) (hE a)).trans (hω a).symm
  · intro ω hω c
    obtain ⟨a, rfl⟩ := hq c
    have h : ω (q a) = R G hG a := hω a (E a) (hE a)
    rw [h]
    exact hR.2.1 G hG a

theorem pinnedParameters_spec : PinnedParametersStatement := by
  intro F _ _ G _ _ hG d W _ _ ρ
  obtain ⟨E, hE, heq⟩ := pinned_equiv hG d ρ
  refine ⟨⟨E, hE, ?_⟩, ?_, fun {_} => realizes hG d ρ E hE heq⟩
  · intro E' hE'
    exact MulEquiv.ext fun a => pinned_unique hG d ρ (hE' a) (hE a)
  · intro a b a' b' hb hb'
    rw [pinned_unique hG d ρ hb (hE a), pinned_unique hG d ρ hb' (hE a')]
    exact heq a a'

end Langlands.Endoscopy.MW
