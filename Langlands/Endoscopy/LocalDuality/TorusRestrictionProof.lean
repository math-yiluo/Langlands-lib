import Langlands.Endoscopy.LocalDuality.TorusRestriction
import Langlands.Endoscopy.LocalDuality.FixedDualPullbackContinuity

/-! # Compatibility of torus restriction with the two normalized local dualities -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u v w z

section Pullback

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
  {N : Type w} [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : IntertwiningMap ρ τ)

/-- Surjectivity on character modules gives injectivity on fixed complex points. -/
theorem fixedDualPullback_injective (hf : Function.Surjective f) :
    Function.Injective (fixedDualPullback f) := by
  intro κ ξ h
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  obtain ⟨x, hx⟩ := hf y.toAdd
  change κ.val (ofAdd y.toAdd) = ξ.val (ofAdd y.toAdd)
  rw [← hx]
  exact congrArg (fun χ : fixedDual ρ => χ.val (ofAdd x)) h

private theorem exists_component_map (r : fixedDual τ →* fixedDual ρ) (hr : Continuous r) :
    ∃ p : Components τ →* Components ρ,
      ∀ κ, p (component τ κ) = component ρ (r κ) := by
  have h : Subgroup.connectedComponentOfOne (fixedDual τ) ≤
      (Subgroup.connectedComponentOfOne (fixedDual ρ)).comap r := by
    intro κ hκ
    change r κ ∈ connectedComponent (1 : fixedDual ρ)
    have hm := hr.mapsTo_connectedComponent 1 hκ
    rw [map_one] at hm
    exact hm
  exact ⟨QuotientGroup.map _ _ r h, fun _ => rfl⟩

/-- Evaluation of a pulled-back character on a torsion coinvariant. -/
theorem torsionRestriction_fixedDualPullback (κ : fixedDual τ)
    (t : Multiplicative (TorsionCoinvariants ρ)) :
    torsionRestriction ρ (fixedDualPullback f κ) t = torsionRestriction τ κ (torsionMap f t) := by
  change onCoinvariants ρ (fixedDualPullback f κ) (ofAdd t.toAdd.val) =
    onCoinvariants τ κ (ofAdd (Coinvariants.map ρ τ f t.toAdd.val))
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ t.toAdd.val
  rw [← hx, Coinvariants.map_mk]
  rfl

/-- Restricting the induced map on coinvariants to torsion respects composition. -/
theorem torsionMap_comp {P : Type z} [AddCommGroup P] {υ : Representation ℤ Γ P}
    (g : IntertwiningMap τ υ) (t : Multiplicative (TorsionCoinvariants ρ)) :
    torsionMap (g.comp f) t = torsionMap g (torsionMap f t) := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact LinearMap.congr_fun (Coinvariants.map_comp υ f g).symm t.toAdd.val

end Pullback

section Restriction

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
  (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)

/-- A maximal torus presents the fundamental group as a quotient of its cocharacters. -/
theorem torusFundamentalMap_surjective (hfund : TorusFundamentalStatement.{u})
    (hi : IsMaximalTorus i) : Function.Surjective (torusFundamentalMap F K T hT G hG i) := by
  let b := chosenChoice F G hG
  let a : Choice F G := { b with torus := T, inclusion := i, isMaximal := hi }
  have hc := ((algebraicFundamentalGroupComparison F K G hG).1 a b).2.2.1
  intro y
  obtain ⟨x, hx⟩ := hc.surjective y
  obtain ⟨ν, hν⟩ := (a.corootImage K).mkQ_surjective x
  refine ⟨ν, ?_⟩
  have h := (hfund F K T hT).2.2 G hG a (𝟙 a.torus) ν
  rw [show CommGroupScheme.groupHom (𝟙 a.torus) = 𝟙 a.torus.toGrp from rfl,
    Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.trans ((congrArg (a.comparison K b) hν).trans hx)

private theorem restriction_eval (κ : fixedDual (fundamentalGroupGalois F G K hG))
    (t : TorusClasses F K T) :
    torsionRestriction (torusAction F K T) (fixedCentreRestriction F K T hT G hG i κ) t =
      torsionRestriction (fundamentalGroupGalois F G K hG) κ
        (reductiveClassesMap F K hT.isConnectedReductive_of_fieldSplitting hG i
          (torusToReductive F K T hT t)) := by
  unfold fixedCentreRestriction
  rw [torsionRestriction_fixedDualPullback]
  dsimp only [torusFundamentalMap]
  rw [torsionMap_comp]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem classMap_torus (hinv : ReductiveInvariant.{u})
    (dT : TorusH1 F K T ≃* TorusClasses F K T) (hdT : IsTorusClassMap F K T dT)
    (d : SchemeH1 F K G ≃ ReductiveClasses F K G hG) (hd : IsReductiveClassMap F K G hG d)
    (x : TorusH1 F K T) :
    d (schemeH1Map F K i x) = reductiveClassesMap F K hT.isConnectedReductive_of_fieldSplitting
      hG i (torusToReductive F K T hT (dT x)) := by
  have ht := (hinv F K).2 T hT dT hdT x
  have hn := ((hinv F K).1 T.toGrp hT.isConnectedReductive_of_fieldSplitting).2.2 G hG i x _ ht
  exact (((hinv F K).1 G hG).1 _).unique (hd _) hn

end Restriction

/-- With the normalized dualities, restriction on components is dual to the map
on local cohomology for every morphism from a torus to a quasi-split group. -/
theorem torusRestrictionReduction : TorusRestrictionReductionStatement.{u} := by
  intro htor hred hfund hinv F K _ _ _ _ _ _ _ T hT G hq i
  let hG := hq.isConnectedReductive
  have hdual := (htor F K T hT).1
  obtain ⟨dT, hdT, _⟩ := hdual.2.2.1
  have hr : Continuous (fixedCentreRestriction F K T hT G hG i) :=
    continuous_fixedDualPullback (torusFundamentalMap F K T hT G hG i)
  obtain ⟨p, hp⟩ := exists_component_map _ hr
  have hs : Function.Surjective (component (fundamentalGroupGalois F G K hG)) :=
    QuotientGroup.mk'_surjective _
  refine ⟨hdual, (hred F K G hq).1, hr, ?_, p, ⟨hp, ?_⟩, ?_⟩
  · intro hi
    exact fixedDualPullback_injective _ (torusFundamentalMap_surjective F K T hT G hG i hfund hi)
  · intro d hd
    have hdmap := classMap_torus F K T hT G hG i hinv dT hdT d hd
    constructor
    · let := d.commGroup
      intro x y
      apply d.injective
      have hmul : ∀ a b, d (a * b) = d a * d b := d.mulEquiv.map_mul
      simp only [hmul, hdmap, map_mul]
    · intro eT eG heT heG c x
      obtain ⟨κ, rfl⟩ := hs c
      rw [hp, heG, hdmap, ← restriction_eval]
      exact (heT _ x _).mpr ((hdT _ x _).mp rfl)
  · intro q hq'
    apply MonoidHom.ext
    intro c
    obtain ⟨κ, rfl⟩ := hs c
    exact (hq'.1 κ).trans (hp κ).symm

end Langlands.Endoscopy.LocalDuality
