import Langlands.Stabilization.Descent.DescentBoundary

/-! # The boundary of the covering torus lift -/

namespace Langlands.Stabilization.Descent

universe u v w

namespace DescentSquare.Ambient.Lifts

variable {L : DescentSquare.{u}} {P : L.Ambient} (d : P.Lifts)

private theorem project_tau : P.π d.τ = P.torus (d.zv⁻¹ * d.ζ * d.b) := by
  have h : P.π d.x = (P.torus d.zv)⁻¹ *
      (P.torus d.ζ * P.π d.i * (P.torus d.b * P.π d.k)) := by
    rw [← d.factor, inv_mul_cancel_left]
  unfold τ
  rw [map_mul, map_mul, map_inv, map_inv, h, map_mul, map_mul, map_inv,
    mul_assoc (P.torus d.ζ), ← mul_assoc (P.π d.i), d.central.eq]
  group

private theorem middle (t : L.X.B) (ht : P.sc (L.sharp.b t) = d.τ) (σ : L.Γ) :
    L.Y.β σ (L.sharp.b t) / L.sharp.b t =
      L.incSharp.b (d.one.val.2.1 σ) * L.sharp.b (d.two.val.2.1 σ) *
        d.three.val.2.1 σ / d.base.val.2.1 σ := by
  have he : L.Y.β σ (L.sharp.b t) =
      L.sharp.b (d.two.val.2.1 σ) / d.base.val.2.1 σ * L.sharp.b t *
      L.incSharp.b (d.one.val.2.1 σ) * d.three.val.2.1 σ := by
    apply P.injSC
    rw [P.equiv, map_mul, map_mul, map_mul, map_div, ht,
      d.twoB, d.baseB, d.oneB, d.threeB]
    rw [mul_assoc _ (d.i * (σ • d.i)⁻¹), mul_assoc d.i,
      Subgroup.mem_center_iff.mp (d.centralK σ)]
    simp only [τ, smul_mul', smul_inv', div_eq_mul_inv]
    group
  rw [he, div_eq_iff_eq_mul]
  simp only [div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem last (t : L.X.B) (ht : P.sc (L.sharp.b t) = d.τ) :
    L.n (L.Y.g (L.sharp.b t)) =
      1 * L.n (L.sharp.c d.two.val.2.2) * L.n d.three.val.2.2 / d.base.val.2.2 := by
  have hg : L.X.g t = d.zv⁻¹ * d.ζ * d.b := by
    apply P.injT
    rw [← P.cover, ht, d.project_tau]
  have hf : L.n (L.sharp.c d.ζ) = 1 := by
    apply L.inj
    rw [L.twist, d.fixed, div_eq_mul_inv, mul_inv_cancel, map_one]
  rw [← L.sharp.squareG, hg, d.twoC, d.threeC, d.baseC, one_mul]
  simp only [map_mul, map_inv, hf, mul_one, div_eq_mul_inv]
  rw [mul_assoc (L.n (L.sharp.c d.z)) _ (L.n (L.sharp.c d.b)),
    mul_right_comm, mul_inv_cancel, one_mul]

private theorem comparison : d.Comparison := by
  obtain ⟨t,ht⟩ := P.preimage d.τ ⟨_,d.project_tau.symm⟩
  have h : L.target.boundary (1, L.sharp.b t) = (d.total / d.base).val := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun σ => ?_) ?_)
    · change 1 * L.Y.β σ (L.sharp.b t) / L.sharp.b t = _
      rw [one_mul]
      exact d.middle t ht σ
    · exact d.last t ht
  refine ⟨⟨t,ht,h⟩, ?_⟩
  have he : L.target.classOf (d.total / d.base) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_,h⟩
  rw [map_div, div_eq_one] at he
  unfold total at he
  rw [map_mul, map_mul] at he
  exact he

end DescentSquare.Ambient.Lifts

theorem descentBoundary : DescentBoundaryStatement.{u,v,w} := by
  refine ⟨fun _ _ d => d.comparison, ?_⟩
  intro W M K P Γ _ _ F diag Q _ _ _ reduce U Q₁ Q₂ Q₃ _ _ _ _ _ _ _
    R a b c qInf q₀ hd hq hl
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,A,B,C,g,hx,ha,hb,hc,h⟩ := hl u
  have he : A * B * C = diag g := by
    apply RestrictedProduct.ext
    intro v
    obtain ⟨d,h₁,h₂,h₃,h₄⟩ := h v
    change A v * B v * C v = diag g v
    rw [h₁,h₂,h₃,h₄]
    exact d.comparison.2
  change q₀ (qInf u) = 1
  rw [hx, hq]
  change a x.1 * b x.2.1 * c x.2.2 = 1
  rw [ha, hb, hc, ← map_mul, ← map_mul, he, hd]

end Langlands.Stabilization.Descent
