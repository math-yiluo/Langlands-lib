import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The energy-space resolvent of a sum of squares

The closure of the joint graph of a finite family of skew-symmetric operators
is a Hilbert space. If `J` is the projection onto its first coordinate, `J J†`
extends the inverse of `1 - ∑ᵢ Xᵢ²` on the image of the common domain.
-/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] {D : Submodule ℂ H} (X : ι → D →ₗ[ℂ] D)

local notation "Field" => PiLp 2 (fun _ : ι => H)
local notation "Ambient" => WithLp 2 (H × Field)

private def graphMap : D →ₗ[ℂ] Ambient :=
  (WithLp.linearEquiv 2 ℂ (H × Field)).symm.toLinearMap.comp
    (D.subtype.prod ((WithLp.linearEquiv 2 ℂ (ι → H)).symm.toLinearMap.comp
      (LinearMap.pi fun i => D.subtype.comp (X i))))

/-- The closure in the Hilbert product of the joint graph of the operators. -/
def energySpace : Submodule ℂ Ambient :=
  (graphMap X).range.topologicalClosure

/-- The element of the energy space given by a vector in the common domain. -/
def fromDomain (x : D) : energySpace X :=
  ⟨graphMap X x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩

/-- The first coordinate of the closed graph. -/
def inclusion : energySpace X →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H Field).comp (energySpace X).subtypeL

/-- The `i`-th weak derivative coordinate of the closed graph. -/
def weakDerivative (i : ι) : energySpace X →L[ℂ] H :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => H) i).comp
    ((WithLp.sndL 2 ℂ H Field).comp (energySpace X).subtypeL)

@[simp] theorem inclusion_fromDomain (x : D) : inclusion X (fromDomain X x) = (x : H) :=
  rfl

@[simp] theorem weakDerivative_fromDomain (i : ι) (x : D) :
    weakDerivative X i (fromDomain X x) = (X i x : H) :=
  rfl

theorem norm_inclusion_le : ‖inclusion X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    change ‖u.val.fst‖ ≤ 1 * ‖u.val‖
    rw [one_mul]
    exact WithLp.norm_fst_le H u.val

theorem denseRange_inclusion (hD : Dense (D : Set H)) : DenseRange (inclusion X) :=
  hD.mono (fun x hx => ⟨fromDomain X ⟨x, hx⟩, rfl⟩)

variable {X}

/-- Integration by parts extends from the common domain to the closed graph. -/
theorem inner_weakDerivative
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (i : ι) (u : energySpace X) (x : D) :
    ⟪weakDerivative X i u, (x : H)⟫_ℂ = -⟪inclusion X u, (X i x : H)⟫_ℂ := by
  have h : Set.EqOn (fun z : Ambient => ⟪z.snd i, (x : H)⟫_ℂ)
      (fun z : Ambient => -⟪z.fst, (X i x : H)⟫_ℂ) (LinearMap.range (graphMap X) : Set Ambient) := by
    rintro z ⟨y, rfl⟩
    exact hX i y x
  have hsnd : Continuous (fun z : Ambient => z.snd i) :=
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => H) i).comp (WithLp.sndL 2 ℂ H Field)).continuous
  have hfst : Continuous (fun z : Ambient => z.fst) := (WithLp.fstL 2 ℂ H Field).continuous
  exact h.closure (hsnd.inner continuous_const) ((hfst.inner continuous_const).neg) u.property

theorem inclusion_injective (hD : Dense (D : Set H))
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ) :
    Function.Injective (inclusion X) := by
  refine (LinearMap.ker_eq_bot (f := (inclusion X).toLinearMap)).mp
    (LinearMap.ker_eq_bot'.mpr fun u hu => ?_)
  have hi (i : ι) : weakDerivative X i u = 0 := by
    apply ext_inner_right ℂ
    have h : Set.EqOn (fun x : H => ⟪weakDerivative X i u, x⟫_ℂ)
        (fun x : H => ⟪(0 : H), x⟫_ℂ) (D : Set H) := by
      intro x hx
      have htest := inner_weakDerivative hX i u ⟨x, hx⟩
      change inclusion X u = 0 at hu
      simpa only [hu, inner_zero_left, neg_zero] using htest
    exact congrFun ((continuous_const.inner continuous_id).ext_on hD
      (continuous_const.inner continuous_id) h)
  apply Subtype.ext
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext hu ((WithLp.ext_iff 2).mpr (funext hi))

variable [CompleteSpace H]

instance : CompleteSpace (energySpace X) :=
  (isClosed_closure (s := (LinearMap.range (graphMap X) : Set Ambient))).completeSpace_coe

variable (X)

set_option backward.isDefEq.respectTransparency false in
/-- The positive resolvent `J J†` on the ambient Hilbert space. -/
def resolvent : H →L[ℂ] H :=
  (inclusion X).comp
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H) (inclusion X))

theorem resolvent_isPositive : (resolvent X).IsPositive := by
  unfold resolvent
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (𝕜 := ℂ) (E := energySpace X) (F := H)
    (inclusion X)

theorem norm_resolvent_le : ‖resolvent X‖ ≤ 1 := by
  have hJ := norm_inclusion_le X
  calc
    ‖resolvent X‖ =
        ‖ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H) (inclusion X)‖ *
        ‖ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H) (inclusion X)‖ := by
      simpa only [resolvent, ContinuousLinearMap.adjoint_adjoint] using
        (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H)
          (inclusion X)).norm_adjoint_comp_self
    _ = ‖inclusion X‖ * ‖inclusion X‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 := by simpa only [one_mul] using
      mul_le_mul hJ hJ (norm_nonneg (inclusion X)) zero_le_one

theorem resolvent_injective (hD : Dense (D : Set H)) : Function.Injective (resolvent X) := by
  apply (ContinuousLinearMap.self_comp_adjoint_injective_iff (𝕜 := ℂ) (E := energySpace X)
    (F := H) (inclusion X)).mpr
  apply LinearMap.ker_eq_bot.mp
  rw [← ContinuousLinearMap.orthogonal_range (𝕜 := ℂ) (E := energySpace X) (F := H) (inclusion X)]
  have hr : (inclusion X).range.topologicalClosure = ⊤ :=
    SetLike.coe_injective (denseRange_inclusion X hD).closure_eq
  rw [← Submodule.orthogonal_closure, hr, Submodule.top_orthogonal_eq_bot]

theorem denseRange_resolvent (hD : Dense (D : Set H)) : DenseRange (resolvent X) := by
  have ho : (resolvent X).rangeᗮ = (resolvent X).ker := by
    rw [ContinuousLinearMap.orthogonal_range,
      IsSelfAdjoint.adjoint_eq (resolvent_isPositive X).isSelfAdjoint]
  have hker : (resolvent X).ker = ⊥ := LinearMap.ker_eq_bot.mpr (resolvent_injective X hD)
  have h := congrArg (fun V : Submodule ℂ H => Vᗮ) (ho.trans hker)
  rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top] at h
  exact denseRange_iff_closure_range.mpr (SetLike.coe_set_eq.mpr h)

variable {X}

set_option backward.isDefEq.respectTransparency false in
/-- The resolvent inverts `1 - ∑ᵢ Xᵢ²` on the common domain. -/
theorem resolvent_apply_sub_sum
    (hX : ∀ i (x y : D), ⟪(X i x : H), (y : H)⟫_ℂ = -⟪(x : H), (X i y : H)⟫_ℂ)
    (x : D) :
    resolvent X (↑(x - ∑ i, X i (X i x)) : H) = (x : H) := by
  have hadj : ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := energySpace X) (F := H) (inclusion X)
      (↑(x - ∑ i, X i (X i x)) : H) = fromDomain X x := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪inclusion X u, D.subtype (x - ∑ i, X i (X i x))⟫_ℂ =
      ⟪u.val, graphMap X x⟫_ℂ
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    change ⟪inclusion X u, D.subtype (x - ∑ i, X i (X i x))⟫_ℂ =
      ⟪inclusion X u, (x : H)⟫_ℂ + ∑ i, ⟪weakDerivative X i u, (X i x : H)⟫_ℂ
    rw [map_sub, map_sum, inner_sub_right, inner_sum]
    simp only [inner_weakDerivative hX, Finset.sum_neg_distrib, sub_eq_add_neg,
      Submodule.subtype_apply]
  rw [resolvent, ContinuousLinearMap.comp_apply, hadj, inclusion_fromDomain]

end Langlands.Analysis.SumOfSquares
