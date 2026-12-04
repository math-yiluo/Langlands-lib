import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # Scalar action of central torus points on principal-series subquotients -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzUnramified

open Langlands Langlands.Global Langlands.Global.AdelicFunctoriality

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {σ : SecondKindInvolution E F A} {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)} {n : ℕ} (c : UnramifiedChart σ p n)
  {Ω : Type*} [Field Ω] (ξ : c.torus →* Ωˣ)

set_option quotPrecheck false

local notation "G" => LocalPoints σ p

/-- In the unnormalized principal series, a central torus point acts by the
value of the inducing character. -/
theorem UnramifiedChart.principalSeries_apply_central (t : c.torus)
    (ht : ∀ g : G, Commute (t : G) g)
    (f : Induction.SmoothFunctions c.borel (c.borelLine ξ)) :
    (c.principalSeries ξ).representation (t : G) f = (ξ t : Ω) • f := by
  let b : c.borel := ⟨t, c.torus_le_borel t.property⟩
  have hb : c.torusProjection b = t :=
    Subtype.ext (c.torusProjection_of_mem_torus b t.property)
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change f.val.val (g * (t : G)) = (ξ t : Ω) * f.val.val g
  have hv := f.val.property b g
  change f.val.val ((t : G) * g) = c.borelLine ξ b (f.val.val g) at hv
  rw [(ht g).eq.symm, hv, c.borelLine_apply, hb]

/-- The same scalar acts on every subquotient of the principal series. -/
theorem UnramifiedChart.apply_central_of_principalSeries_subquotient
    {Y : Type*} [AddCommGroup Y] [Module Ω Y]
    (τ : Representation Ω (LocalPoints σ p) Y)
    (hτ : IsSubquotientOf (c.principalSeries ξ).representation τ)
    (t : c.torus) (ht : ∀ g : G, Commute (t : G) g) (y : Y) :
    τ (t : G) y = (ξ t : Ω) • y := by
  obtain ⟨S, T, hT⟩ := hτ
  obtain ⟨z, rfl⟩ := hT y
  change τ (t : G) (T z) = (ξ t : Ω) • T z
  rw [← T.isIntertwining]
  have h : S.toRepresentation (t : G) z = (ξ t : Ω) • z :=
    Subtype.ext (c.principalSeries_apply_central ξ t ht z.val)
  rw [h, map_smul]

variable {K : Type*} [Field K] [Algebra K Ω]
  {π : SmoothRep K (LocalPoints σ p)}

/-- The central scalar persists on a spherical subquotient of the principal series. -/
theorem UnramifiedChart.HasPrincipalSeriesParameter.apply_central
    (hξ : c.HasPrincipalSeriesParameter π ξ) (t : c.torus)
    (ht : ∀ g : G, Commute (t : G) g) (v : Ω ⊗[K] π) :
    scalarExtension Ω π.representation (t : G) v = (ξ t : Ω) • v := by
  obtain ⟨S, f, hf⟩ := hξ.2.2
  obtain ⟨w, rfl⟩ := hf v
  have he : S.toRepresentation (t : G) w = (ξ t : Ω) • w := by
    apply Subtype.ext
    exact c.principalSeries_apply_central ξ t ht w.val
  calc
    scalarExtension Ω π.representation (t : G) (f w) =
        f (S.toRepresentation (t : G) w) :=
      (Representation.IntertwiningMap.isIntertwining _ _ f (t : G) w).symm
    _ = f ((ξ t : Ω) • w) := congrArg f he
    _ = (ξ t : Ω) • f w := map_smul f _ _

end Langlands.Shimura.KottwitzUnramified
