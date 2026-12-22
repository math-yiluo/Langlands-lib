import Langlands.Stabilization.Geometric.Descent.JordanSlice
import Mathlib.Order.Filter.Germ.Basic

/-! # Ordinary and stable orbital germs of the semisimple slice -/

noncomputable section

open Langlands.Global Filter Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Stabilization.Geometric.Descent

/-- Whether to take the specified ordinary orbit or its complete stable class. -/
inductive OrbitalKind
  | ordinary
  | stable

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)}

namespace RegularPoint

variable {W : GlobalCentralTorus G} {ω : W.Character} {T : GeometricTests ω S}
    {p : G.Points S} (a : RegularPoint ω p) (D : DistributionBasis ω S T)

/-- The orbital form in basis normalization. -/
def form : OrbitalKind → T.space →ₗ[ℂ] ℂ
  | .ordinary => D.invariant (D.orbital a.orbit.val)
  | .stable => D.regularStableSum a.stable

variable {D} (N : D.RegularNormalization)

/-- The common factor from the ordinary orbital integrals to basis coordinates. -/
def ratio : ℂˣ := (N.orbitalRatio a.stable).choose

theorem ratio_spec (c : ↥a.stable.orbits) :
    D.OrbitalRatio c.val ((N.lifts a.stable).measure c) (a.ratio N) :=
  (N.orbitalRatio a.stable).choose_spec c

/-- Evaluation with the quotient measures on the chosen compatible lifts. -/
def integral (kind : OrbitalKind) (f : T.space) : ℂ :=
  match kind with
  | .ordinary => (N.lifts a.stable).value a.orbit f
  | .stable => ∑ c, (N.lifts a.stable).value c f

theorem integral_eq (kind : OrbitalKind) (f : T.space) :
    a.integral N kind f = (a.ratio N : ℂ) * a.form D kind f := by
  cases kind with
  | ordinary => exact (a.ratio_spec N a.orbit).value_eq f
  | stable =>
    have he (c : ↥a.stable.orbits) : (N.lifts a.stable).value c f =
        (a.ratio N : ℂ) * D.invariant (D.orbital c.val) f := (a.ratio_spec N c).value_eq f
    simp only [integral, form, he, ← Finset.mul_sum, DistributionBasis.regularStableSum,
      LinearMap.sum_apply]
    rw [← Finset.sum_attach a.stable.orbits]
    rfl

theorem form_eq (kind : OrbitalKind) (f : T.space) :
    a.form D kind f = a.integral N kind f / (a.ratio N : ℂ) := by
  rw [a.integral_eq, mul_div_cancel_left₀ _ (Units.ne_zero _)]

include N in
theorem stable_zero {f : T.space} (hf : f ∈ D.stablyNull) : a.form D .stable f = 0 := by
  rw [N.kernel, D.mem_regularStableKernel] at hf
  exact hf a.stable

end RegularPoint

private def formGerm {I : Type v} {V : Type w} [AddCommGroup V] [Module ℂ V]
    (L : Filter I) (B : I → V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] Germ L ℂ where
  toFun f := Germ.ofFun (fun i => B i f)
  map_add' f g := by
    simp only [map_add]
    exact Germ.coe_add (fun i => B i f) (fun i => B i g)
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    exact Germ.coe_smul c (fun i => B i f)

namespace JordanSlice

variable {j : G.Indices S} {k : H.Indices S} {q : GlobalCentralExtension G Q}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {d : LocalDescendant q x k}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    (J : JordanSlice d χ ζ) (A : DistributionBasis χ S T) (D : DistributionBasis ζ S U)
    (kind : OrbitalKind)

/-- Ambient orbital integrals evaluated at `s * d.inclusion y` as `y` tends to one. -/
def ambientGerm : T.space →ₗ[ℂ] Germ J.atOne ℂ :=
  formGerm J.atOne fun a => a.ambient.form A kind

/-- Descendant orbital integrals at `y` on the same simultaneous regular locus. -/
def descendantGerm : U.space →ₗ[ℂ] Germ J.atOne ℂ :=
  formGerm J.atOne fun a => a.descendant.form D kind

theorem germ_eq_iff (f : T.space) (t : U.space) :
    J.ambientGerm A kind f = J.descendantGerm D kind t ↔
      ∀ᶠ a in J.atOne, a.ambient.form A kind f = a.descendant.form D kind t :=
  Germ.coe_eq

variable {A D}

theorem germ_eq_iff_integral (N : A.RegularNormalization) (M : D.RegularNormalization)
    (f : T.space) (t : U.space) :
    J.ambientGerm A kind f = J.descendantGerm D kind t ↔
      ∀ᶠ a in J.atOne, a.ambient.integral N kind f * (a.descendant.ratio M : ℂ) =
        a.descendant.integral M kind t * (a.ambient.ratio N : ℂ) := by
  rw [J.germ_eq_iff]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun a => by
    rw [a.ambient.form_eq N, a.descendant.form_eq M, div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)]

theorem ambient_stablyNull_le_ker (N : A.RegularNormalization) :
    A.stablyNull ≤ LinearMap.ker (J.ambientGerm A .stable) := by
  intro f hf
  apply LinearMap.mem_ker.mpr
  rw [← map_zero (J.ambientGerm A .stable)]
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun a => (a.ambient.stable_zero N hf).trans (map_zero _).symm

theorem descendant_stablyNull_le_ker (M : D.RegularNormalization) :
    D.stablyNull ≤ LinearMap.ker (J.descendantGerm D .stable) := by
  intro t ht
  apply LinearMap.mem_ker.mpr
  rw [← map_zero (J.descendantGerm D .stable)]
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun a => (a.descendant.stable_zero M ht).trans (map_zero _).symm

end JordanSlice
end Langlands.Stabilization.Geometric.Descent
