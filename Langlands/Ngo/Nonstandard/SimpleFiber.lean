import Langlands.Ngo.Nonstandard.JetPolynomial
import Langlands.Ngo.Nonstandard.SimpleProduct
import Mathlib.Topology.Constructible

/-! # Constructible conditions on the generic prescribed fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory TensorProduct Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat DeltaCodimension
attribute [local instance] CameralJetCoordinates.finite CameralJetCoordinates.add
  CameralJetCoordinates.mod CameralJetCoordinates.finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

namespace LinearJetFiber

/-- On the specializations of a point the germ of a constructible set
is constant at that point. -/
theorem constructible_germ {Y : Type*} [TopologicalSpace Y] (y : Y)
    {s : Set Y} (hs : IsConstructible s) :
    ∃ O : TopologicalSpace.Opens Y, y ∈ O ∧ ∀ x ∈ O, y ⤳ x → (x ∈ s ↔ y ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases hy : y ∈ U
    · exact ⟨⟨U, ho⟩, hy, fun x hx _ => iff_of_true hx hy⟩
    · exact ⟨⊤, trivial, fun x _ h => iff_of_false (fun hx => hy (h.mem_open ho hx)) hy⟩
  | union s _ t _ ihs iht =>
    obtain ⟨U, hu, hU⟩ := ihs
    obtain ⟨V, hv, hV⟩ := iht
    exact ⟨U ⊓ V, ⟨hu, hv⟩, fun x hx h => or_congr (hU x hx.1 h) (hV x hx.2 h)⟩
  | compl s _ ih =>
    obtain ⟨U, hu, hU⟩ := ih
    exact ⟨U, hu, fun x hx h => not_congr (hU x hx h)⟩

theorem specializes_vector (F : LinearJetFiber k) (v : Ω ⊗[k] F.V)
    (hv : F.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] F.value) :
    F.generic ⤳ F.vector v (IsLocalRing.closedPoint Ω) := by
  obtain ⟨x, rfl⟩ : v ∈ Set.range (F.parametrize (E := Ω)) := by rw [range_parametrize]; exact hv
  rw [← map_apply]
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  intro a ha
  change MvPolynomial.aeval (R := k) F.coordinate a = 0 at ha
  change MvPolynomial.aeval (R := k) x (MvPolynomial.aeval F.coordinate a) ∈
    (IsLocalRing.closedPoint Ω).asIdeal
  rw [ha, map_zero]
  exact Ideal.zero_mem _

end LinearJetFiber

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup
variable {X : Over (sp k)} (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left}
    {n N : ℕ} (J : CameralJetCoordinates X (H.E.twistedBase D) n N)
    (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (e : (schemeYoneda (sp k)).obj (J.ambient h w₀) ≅ base X (H.E.twistedBase D))

/-- The simple zero test with the given centres, extended by `χ`. -/
def SimpleAway (b : sp Ω ⟶ (J.ambient h w₀).left) (χ : AlgebraicClosure k →ₐ[k] Ω) : Prop :=
  ∀ x : sp Ω ⟶ X.left, x ≫ X.hom = b ≫ (J.ambient h w₀).hom →
    x ∉ Set.range (fun i => sm χ.toRingHom ≫ (J.δ i).point) → H.SimpleAt (pointSection e b rfl) x

/-- It suffices to check membership at the original centres. -/
theorem containsSimple (he : J.Compatible h w₀ e)
    (O : (J.ambient h w₀).left.Opens) (S : Set (J.ambient h w₀).left)
    (ho : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
      J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
      let b := (J.fiber h w₀).vector v
      b (IsLocalRing.closedPoint Ω) ∉ S → ∀ χ : AlgebraicClosure k →ₐ[k] Ω,
      H.SimpleAway J h w₀ e b χ → b (IsLocalRing.closedPoint Ω) ∈ O) :
    H.ContainsSimple J h w₀ O e S := by
  intro Ω _ _ _ v hv b hs
  let χ : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  have marks := H.rationalMarks_of_reference J.distinct (J.hasReference h w₀ e he χ v hv)
  exact ⟨ToralDisc.Index H.M, inferInstance, _, by simp [ToralDisc.Index], marks, ho Ω v hv hs χ⟩

/-- The generic point of the fibre satisfies the simple zero test for
every embedding of the constants. It also avoids images with the degree gap. -/
def SimpleGeneric : Prop :=
  ¬ LeviImage.Parametrized (Curve.degree X D).toNat (J.fiber h w₀).generic ∧
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
    J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
    let b := (J.fiber h w₀).vector v
    b (IsLocalRing.closedPoint Ω) = (J.fiber h w₀).generic →
    ∀ χ : AlgebraicClosure k →ₐ[k] Ω, H.SimpleAway J h w₀ e b χ

theorem fiberThreshold [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (n N : ℕ) (hN : 2 ≤ N) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ J : CameralJetCoordinates X (H.E.twistedBase D) n N, Function.Surjective J.ev ∧
      ∀ (h : Function.Surjective J.ev) (w₀ : J.Index → k)
        (e : (schemeYoneda (sp k)).obj (J.ambient h w₀) ≅ base X (H.E.twistedBase D)),
        J.Compatible h w₀ e → H.SimpleGeneric J h w₀ e := by
  obtain ⟨d, hd⟩ := H.simpleThreshold n N hN
  refine ⟨d, ?_⟩
  intro D hD J
  obtain ⟨surj, test⟩ := hd D hD J
  refine ⟨surj, ?_⟩
  intro h w₀ e he
  obtain ⟨avoid, simple⟩ := test h w₀
  refine ⟨avoid, ?_⟩
  intro Ω _ _ _ v hv b hb χ
  have marks := H.rationalMarks_of_reference J.distinct (J.hasReference h w₀ e he χ v hv)
  exact simple Ω e b hb _ (ToralDisc.Index H.M) (by simp [ToralDisc.Index]) marks

variable {H J h w₀ e}

/-- Spread a constructible condition on geometric points to an open meeting
the prescribed fibre. Containment in the condition is relative to the fibre. -/
theorem SimpleGeneric.spread (hg : H.SimpleGeneric J h w₀ e)
    {s : Set (J.ambient h w₀).left} (hs : IsConstructible s)
    (good : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (v : Ω ⊗[k] J.V),
      J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀ →
      let b := (J.fiber h w₀).vector v
      ¬ LeviImage.Parametrized (Curve.degree X D).toNat (b (IsLocalRing.closedPoint Ω)) →
      (∀ χ : AlgebraicClosure k →ₐ[k] Ω, H.SimpleAway J h w₀ e b χ) → b (IsLocalRing.closedPoint Ω) ∈ s) :
    ∃ O : (J.ambient h w₀).left.Opens, J.HasSection h w₀ O ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (v : L ⊗[k] J.V),
        J.ev.baseChange L v = (1 : L) ⊗ₜ[k] w₀ →
        (J.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∈ O →
        (J.fiber h w₀).vector v (IsLocalRing.closedPoint L) ∈ s := by
  obtain ⟨Ω, _, _, _, v, hv, hb⟩ := (J.fiber h w₀).generic_vector
  have hm : (J.fiber h w₀).generic ∈ s := by
    rw [← hb]
    exact good Ω v hv (by rw [hb]; exact hg.1) (hg.2 Ω v hv hb)
  obtain ⟨O, ho, hO⟩ := LinearJetFiber.constructible_germ (J.fiber h w₀).generic hs
  refine ⟨O, J.hasSection_of_generic h w₀ O ho, ?_⟩
  intro L _ _ v hv hO'
  exact (hO _ hO' ((J.fiber h w₀).specializes_vector v hv)).mpr hm

end CameralChartData
end Langlands.Ngo.Nonstandard
