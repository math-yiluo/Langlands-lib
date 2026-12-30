import Langlands.Endoscopy.Real.ProductRealRotationTraceRecovery
import Langlands.Endoscopy.Real.ProductRealRotationTraceNormalization

/-! # When a restricted trace density determines the extension -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {X : F.OrientedClasses.{u,v,w} μ φ} {U V : UnitaryLift α X.out.val}
  {S : Set R.zeroGroup} {c : R.zeroGroup → ℂ}

/-- A density for the negative component trace on all tests agrees with `c` almost
everywhere for the restriction to `S`. -/
def HasTraceRestriction (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val)
    (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) : Prop :=
  ∃ b : R.zeroGroup → ℂ, b =ᵐ[μ.restrict S] c ∧
    ∀ f : TestFunction R 1, TraceIntegral μ (fun g => f.val g * b g) (orientedTrace X U (-1) f)

theorem HasTraceRestriction.twist (h : HasTraceRestriction X U S c) (ν : ℤˣ →* ℂˣ) :
    HasTraceRestriction X (U.twist ν) S (fun g => (ν (-1)).val * c g) := by
  obtain ⟨b,hb,ht⟩ := h
  refine ⟨fun g => (ν (-1)).val * b g,hb.mono fun _ h => congrArg ((ν (-1)).val * ·) h,?_⟩
  intro f
  simp only [mul_left_comm (f.val _ : ℂ) (ν (-1)).val]
  refine ⟨(ht f).1.const_mul _,?_⟩
  rw [orientedTrace_twist,(ht f).2,integral_const_mul]

theorem HasTraceRestriction.congr {c' : R.zeroGroup → ℂ} (h : HasTraceRestriction X U S c)
    (he : c =ᵐ[μ.restrict S] c') : HasTraceRestriction X U S c' := by
  obtain ⟨b,hb,ht⟩ := h
  exact ⟨b,hb.trans he,ht⟩

theorem HasTraceRestriction.ae_eq (hR : R.IsInnerType) {c' : R.zeroGroup → ℂ}
    (h : HasTraceRestriction X U S c) (h' : HasTraceRestriction X U S c') :
    c =ᵐ[μ.restrict S] c' := by
  obtain ⟨b,hb,ht⟩ := h
  obtain ⟨b',hb',ht'⟩ := h'
  have he : b =ᵐ[μ.restrict S] b' := ae_restrict_of_ae (ae_eq_of_traceIntegrals hR _ ht ht')
  exact hb.symm.trans (he.trans hb')

theorem HasTraceRestriction.twist_iff (hR : R.IsInnerType) (h : HasTraceRestriction X U S c)
    (ν : ℤˣ →* ℂˣ) : HasTraceRestriction X (U.twist ν) S c ↔
      (ν (-1)).val = 1 ∨ c =ᵐ[μ.restrict S] 0 := by
  constructor
  · intro h'
    by_cases hν : (ν (-1)).val = 1
    · exact Or.inl hν
    right
    filter_upwards [(h.twist ν).ae_eq hR h'] with g hg
    exact show c g = 0 from by
      by_contra hn
      exact hν (mul_right_cancel₀ hn (hg.trans (one_mul _).symm))
  · intro he
    refine (h.twist ν).congr ?_
    rcases he with hν | hc
    · simp [hν]
    · filter_upwards [hc] with g hg
      change c g = 0 at hg
      simp [hg]

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

include hc ht in
theorem HasTraceRestriction.unique (h : HasTraceRestriction X U S c)
    (h' : HasTraceRestriction X V S c) (hn : ¬ c =ᵐ[μ.restrict S] 0) : U = V := by
  obtain ⟨ν,hν⟩ := (U.twistEquiv (oriented_discreteTerm X).irreducible
    ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))).surjective V
  change U.twist ν = V at hν
  subst V
  have hv := ((h.twist_iff (connectedRealPointsInnerType A G R hc) ν).mp h').resolve_right hn
  symm
  apply (U.twist_eq_iff _ _).mpr
  intro p x
  rcases Int.units_eq_one_or p.right with r|r <;> simp [r,hv]

include hc ht in
theorem existsUnique_traceRestriction_iff (X : F.OrientedClasses.{u,v,w} μ φ)
    (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) :
    (∃! U : UnitaryLift α X.out.val, HasTraceRestriction X U S c) ↔
      (∃ U : UnitaryLift α X.out.val, HasTraceRestriction X U S c) ∧ ¬ c =ᵐ[μ.restrict S] 0 := by
  constructor
  · rintro ⟨U,h,hu⟩
    refine ⟨⟨U,h⟩,fun hz => ?_⟩
    let ν := Units.map (Int.castRingHom ℂ).toMonoidHom
    have he := hu (U.twist ν) ((h.twist_iff (connectedRealPointsInnerType A G R hc) ν).mpr
      (Or.inr hz))
    have h1 : U.twist 1 = U := (U.twist_eq_iff _ _).mpr fun p x => by simp
    have heq : ν = 1 := (U.twistEquiv (oriented_discreteTerm X).irreducible
      ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))).injective (he.trans h1.symm)
    have he' := congrArg (fun f : ℤˣ →* ℂˣ => (f (-1)).val) heq
    norm_num [ν] at he'
  · rintro ⟨⟨U,h⟩,hn⟩
    exact ⟨U,h,fun _ h' => h'.unique hc ht h hn⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
