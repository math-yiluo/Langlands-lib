import Langlands.Endoscopy.Weighted.ClassFactor

/-! # The factor at a refined class from the orbit refinement -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

/-- The factor of a surviving class, multiplied by the matching character at
the transporter of a refinement, is the common multiplier times the Lie
factor of the refined class. The universe parameters are those of
`ClassFactorStatement`, in its order. -/
theorem classFactor.{u, v, w, t, e, l, s, a, b, i, j, k, z, u_1, u_10, u_11, u_12, u_13,
    u_14, u_15, u_16, u_17, u_18, u_19, u_2, u_20, u_21, u_22, u_23, u_24, u_25, u_3, u_4,
    u_5, u_6, u_7, u_8, u_9} :
    ClassFactorStatement.{u, v, w, t, e, l, s, a, b, i, j, k, z, u_1, u_10, u_11, u_12, u_13,
      u_14, u_15, u_16, u_17, u_18, u_19, u_2, u_20, u_21, u_22, u_23, u_24, u_25, u_3, u_4,
      u_5, u_6, u_7, u_8, u_9} := by
  intro F _ _ _ _ n ι P j Λ D W C y L hω hn o o' ho ho'
    Γ S Y A _ _ _ _ _ _ _ x _ _ U V H J X' _ _ _ _ _ _ K B' π d T i Uₐ Vₐ Gbar _ _ _ Kₐ πₐ Ab
    W' U' V' L' M' _ _ _ _ _ _ _ _ D' ρ l Vᵣ Rbar _ _ _ Kᵣ N Bₐ Nₐ Bᵣ Nᵣ _ _ _ _ Dₐ Dᵣ
    Pₐ Q P₀ Z c b I _ E _ r ν hreg hr z₀ hZ f ha hf η e e₀ he m hp hκ q a
  have ref := OrbitExpansion.refinement c b r ν hreg (P.L.U.target.extension o')
    (P.L.U.source.extension o) (P.L.q j.val) η hr hZ (fun v => f (C.embed y L v)) ha
    (C.A y).π (C.A y).pr (C.A y).X m ⟨q,a⟩
  have hγ : P.L.P.left (e q) η = D.source ⟨y,q⟩ :=
    P.L.injective ((he q).trans (D.incl_source _).symm)
  obtain ⟨k, hk, g, hg, hpin⟩ := hp q
  have hδ : C.factor ⟨y,q⟩ = i.coefficient c P₀ Z r ν hreg (P.L.U.target.extension o')
      (P.L.U.source.extension o) (P.L.q j.val) (P.L.P.left (e q) η)
      (f (C.embed y L ((C.A y).pr ((C.A y).X q)))) := by
    rw [C.moved_factor hω (hn q) k hk, hpin, hγ, hg, i.coefficient_smul c P₀ Z r ν hreg
      (P.L.U.target.extension o') (P.L.U.source.extension o) (P.L.q j.val)
      b.restriction (D.source ⟨y,q⟩) g, P.L.U.source.lift_eq ho, P.L.U.target.lift_eq ho',
      mwAbsoluteAt, mwAbsolute]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    ring
  rw [hδ, hκ, hf, C.points, show C.ω ((C.A y).transporter q a) =
    P.L.ω ((C.intoLevi y) (scOrbitTransporter (C.A y).π ((C.A y).X q) a)) from
      DFunLike.congr_fun hω ((C.intoLevi y) (scOrbitTransporter (C.A y).π ((C.A y).X q) a))]
  exact ref

end Langlands.Endoscopy.Weighted.Unramified
