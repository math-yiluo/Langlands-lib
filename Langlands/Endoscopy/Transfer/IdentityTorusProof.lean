import Langlands.Endoscopy.Transfer.IdentityTorus
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives

/-! # Singleton regular orbits in identity transfer -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.IdentityTorus
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

private theorem evaluate {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {dg : Measure A}
    (θ : A ≃* A) (p : A) (hp : ∀ x, (TwistedSpace.ofAut θ).conj x p = p)
    (m : OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer p)) (hm : IsProbabilityMeasure m.ν)
    (f : A → ℂ) : twistedOrbitalIntegral θ p m 1 f = f p := by
  have h₁ : (TwistedSpace.ofAut θ).centralizer p ≤ (1 : A →* ℂˣ).ker := fun _ _ => rfl
  have h : weightedOrbit (TwistedSpace.ofAut θ) p le_rfl 1 f = fun _ => f p := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => simp only [weightedOrbit, dite_eq_left h₁, descend_mk, MonoidHom.one_apply,
        Units.val_one, one_mul, hp]
  simp [twistedOrbitalIntegral, orbital, h]

section Geometry
variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "torusId" => Iso.refl T.toGrp

private theorem comm_conj (x y : rationalPoints T.toGrp) : (rationalTwist torusId).conj x y = y := by
  change x⁻¹ * y * (x ≫ 𝟙 _) = y
  rw [Category.comp_id, mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one]

private theorem geom [IsAffineHom T.toGrp.X.hom] (p q : rationalPoints T.toGrp) :
    geometricConjugate torusId p q ↔ p = q := by
  rw [StableRepresentatives.geometricConjugate_iff]
  have hc (x y : rationalPoints ((GroupScheme.baseChange
      (GaloisPointComparison.baseMap F (AlgebraicClosure F))).obj T.toGrp)) :
      (StableRepresentatives.twistK torusId).conj x y = y := by
    rw [StableRepresentatives.twistK_conj, Iso.refl_hom, CategoryTheory.Functor.map_id]
    let TK := (CommGroupScheme.baseChange (GaloisPointComparison.baseMap F (AlgebraicClosure F))).obj T
    exact comm_conj (T := TK) x y
  constructor
  · rintro ⟨x, hx⟩
    rw [hc] at hx
    exact StableRepresentatives.ext_injective hx
  · rintro rfl
    exact ⟨1, hc _ _⟩

variable [IsAffineHom T.toGrp.X.hom]

private theorem stable_single (p : Regular torusId) (U : StableRepresentatives torusId p) : U.reps = {p} := by
  have he (q) (hq : q ∈ U.reps) : p = q := Subtype.ext ((geom _ _).mp (U.stable q hq))
  obtain ⟨r, hr, -⟩ := U.covers p.val ((geom _ _).mpr rfl)
  ext q
  rw [Finset.mem_singleton]
  exact ⟨fun h => (he q h).symm, fun h => (h.trans (he r hr)).symm ▸ hr⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
variable {N : NormData (Iso.refl T.toGrp) (Iso.refl T.toGrp)}
variable {D : Source (Iso.refl T.toGrp)}
variable {E : Auxiliary (Iso.refl T.toGrp) (Iso.refl T.toGrp)}
variable {S : Stable E}

variable (h : IdentityData (T := T) (E := E) N D S)
include h

private theorem locus (p : Regular torusId) (x : rationalPoints T.toGrp) :
    x ∈ N.locus E p ↔ p.val = x := by
  change (_ ∧ _ ∧ N.Related (E.project p.val) x) ↔ _
  rw [h.related, h.projection]
  exact ⟨fun h' => h'.2.2, fun e => ⟨h.strong _, h.regular _, e⟩⟩

private theorem source_single (p : Regular torusId) (R : N.Representatives E p) : R.reps = {p} := by
  have he (q) (hq : q ∈ R.reps) : p = q :=
    Subtype.ext ((locus h p q.val).mp (R.classes.mem ⟨q, hq⟩))
  obtain ⟨⟨r, hr⟩, -⟩ := R.classes.covers p.val ((locus h p _).mpr rfl)
  ext q
  rw [Finset.mem_singleton]
  exact ⟨fun h' => (he q h').symm, fun heq => (heq.trans (he r hr)).symm ▸ hr⟩

private theorem source_exists (p : Regular torusId) : Nonempty (N.Representatives E p) := by
  classical
  refine ⟨{ reps := {p}, classes := ⟨?_, ?_, ?_⟩ }⟩
  · rintro ⟨q, hq⟩
    have e : q = p := Finset.mem_singleton.mp hq
    subst q
    exact (locus h p _).mpr rfl
  · intro x hx
    obtain rfl := (locus h p x).mp hx
    exact ⟨⟨p, Finset.mem_singleton_self _⟩, 1, Subgroup.mem_top _, comm_conj _ _⟩
  · intro r s _
    exact Subtype.ext ((Finset.mem_singleton.mp r.property).trans
      (Finset.mem_singleton.mp s.property).symm)

private theorem source_eval (p : Regular torusId) (f : SchwartzBruhat (rationalPoints T.toGrp)) :
    sourceOrbital D p f = f p.val := by
  rw [sourceOrbital, h.sourceChar]
  exact evaluate _ _ (fun x => comm_conj x p.val) (D.full p) (h.sourceMass p) f

private theorem stable_eval (p : Regular torusId) (U : StableRepresentatives torusId p) (g : E.testSpace S.χ) :
    stableOrbitalIntegral S p U g = g.val p.val := by
  have := h.targetMass p
  have he : E.restriction S.χ S.action p (S.projection p) g = fun _ => g.val p.val := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change g.val (S.action.act x p.val) = _
      obtain ⟨y, rfl⟩ := S.action.surjective x
      rw [S.action.lifted, comm_conj]
  simp [stableOrbitalIntegral, stable_single, auxiliaryOrbital, he]

private theorem test (f : SchwartzBruhat (rationalPoints T.toGrp)) : f.val ∈ E.testSpace S.χ := by
  refine ⟨f.locallyConstant, ?_, tsupport f.val, f.hasCompactSupport, ?_⟩
  · intro c p
    have hk : E.includeCenter c ∈ E.project.ker := by
      rw [S.action.kernel]
      exact ⟨c, rfl⟩
    have hc := MonoidHom.mem_ker.mp hk
    rw [h.projection] at hc
    simp [hc, h.targetChar]
  · intro p hp
    rw [h.projection]
    exact subset_closure hp

end Geometry

/-- Full quotient evaluation, singleton transversals and unique matching. -/
theorem identityTorus : IdentityTorusStatement.{u} := by
  constructor
  · intro A _ _ _ _ _ _ dg _ p
    let B := TwistedSpace.ofAut (MulEquiv.refl A)
    have hp (x : A) : B.conj x p = p := by
      change x⁻¹ * p * x = p
      rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    have hZ : B.centralizer p = ⊤ := top_unique (fun x _ => hp x)
    refine ⟨hZ, ?_, fun m hm f => ⟨evaluate _ _ hp m hm f, ?_⟩⟩
    · constructor
      intro x y
      induction x using Quotient.inductionOn with
      | h s =>
        induction y using Quotient.inductionOn with
        | h t => exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (show t * s⁻¹ ∈
            B.centralizer p from hp _))
    · intro ω hω
      have hk : ¬ B.centralizer p ≤ ω.ker := by
        intro h
        apply hω
        exact MonoidHom.ext fun x => h (show x ∈ B.centralizer p from hp x)
      change (∫ q, weightedOrbit B p le_rfl ω f q ∂m.ν) = 0
      simp [weightedOrbit, hk]
  · intro F _ _ _ _ _ T _ _ _ N D E S h
    refine ⟨geom, fun p => ⟨source_eval h p, source_single h p,
      fun U => ⟨stable_single p U, stable_eval h p U⟩⟩, ?_⟩
    intro Δ hΔ f
    have he (g : E.testSpace S.χ) : MatchesWith N D S Δ f g ↔ g.val = f.val := by
      constructor
      · intro hg
        funext x
        let p : Regular (Iso.refl T.toGrp) := ⟨x, h.regular x⟩
        obtain ⟨⟨R⟩, heq⟩ := hg.2 ⟨p, h.strong _⟩
        have e : stableOrbitalIntegral S p (S.representatives p) g = transferSum D Δ p R f :=
          heq R (S.representatives p)
        rw [stable_eval h, transferSum, source_single h, Finset.sum_singleton,
          hΔ, one_mul, source_eval h] at e
        exact e
      · intro hg
        refine ⟨h.compatible, fun p => ⟨source_exists h p.val, fun R U => ?_⟩⟩
        rw [stable_eval h, transferSum, source_single h, Finset.sum_singleton,
          hΔ, one_mul, source_eval h, hg]
    refine ⟨he, ⟨f.val, test h f⟩, (he _).mpr rfl, ?_⟩
    exact fun g hg => Subtype.ext ((he g).mp hg)

end Langlands.Endoscopy.Transfer.IdentityTorus
