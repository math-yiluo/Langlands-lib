import Langlands.Endoscopy.Weighted.PinnedTorus

/-! # Transport of the pinned data along a stable orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PinnedTorus
open Principal

variable {Γ U V G H X : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group G] [Group H] [MulDistribMulAction Γ G] [MulAction Γ X]
  {C : TorusComplex Γ U V} {B : TwistedSpace H X} {π : G →* H}
  {T : PinnedTorus C B π}

/-- Compatibility of the covering map with the adjoint torus, Galois
equivariance of conjugation and closure of the cochains under division. -/
structure Conjugation (T : PinnedTorus C B π) : Prop where
  torus : ∀ u, ∃ v, π (T.sc u) = T.ad v
  equivariant : ∀ (σ : Γ) g x, σ • B.conj (π g) x = B.conj (π (σ • g)) (σ • x)
  regular : ∀ z, C.regular z → C.regular (T.v * z⁻¹)

private theorem conj_left (B : TwistedSpace H X) (g a : H) (x : X) :
    B.conj g⁻¹ (B.left a x) = B.left (MulAut.conj g a) (B.conj g⁻¹ x) := by
  change B.right (B.left g⁻¹⁻¹ (B.left a x)) g⁻¹ =
    B.left (g * a * g⁻¹) (B.right (B.left g⁻¹⁻¹ x) g⁻¹)
  rw [inv_inv, B.commute, B.commute, B.commute, ← B.mul_left, ← B.mul_left,
    inv_mul_cancel_right]

private theorem ad_conj (B : TwistedSpace H X) (g a : H) (x : X) :
    B.ad (B.conj g⁻¹ x) (MulAut.conj g a) = MulAut.conj g (B.ad x a) := by
  rw [TwistedSpace.conj, inv_inv, B.commute, B.right_eq_left_ad, B.ad_left, B.ad_left]
  change g * (B.ad x g⁻¹ * B.ad x (g * a * g⁻¹) * (B.ad x g⁻¹)⁻¹) * g⁻¹ = g * B.ad x a * g⁻¹
  rw [map_mul, map_mul, map_inv]
  group

variable (c : T.Conjugation) {g : G} {z : Γ → U}
  (hz : ∀ σ, T.sc (z σ) = g⁻¹ * σ • g) (hd : ∀ σ, C.d (z σ) = 1)

include hz in
private theorem twist_eq (σ : Γ) : σ • g = g * T.sc (z σ) := by
  rw [hz, mul_inv_cancel_left]

include c hz in
private theorem equivariant_ad (σ : Γ) (v : V) :
    MulAut.conj (π (σ • g)) (T.ad v) = MulAut.conj (π g) (T.ad v) := by
  obtain ⟨w, hw⟩ := c.torus (z σ)
  rw [twist_eq hz, map_mul, hw]
  change π g * T.ad w * T.ad v * (π g * T.ad w)⁻¹ = π g * T.ad v * (π g)⁻¹
  rw [mul_assoc (π g) (T.ad w) (T.ad v), ← map_mul, mul_comm w v, map_mul]
  group

include c hz hd in
private theorem conjugate_rational (σ : Γ) :
    σ • B.conj (π g)⁻¹ (B.left (T.ad T.ν) T.e) = B.conj (π g)⁻¹ (B.left (T.ad T.ν) T.e) := by
  have he : B.ad T.e (π (T.sc (z σ))) = π (T.sc (z σ)) := by
    have h := T.differential (z σ)
    rw [hd, map_one] at h
    exact inv_mul_eq_one.mp h.symm
  have hc : B.conj (π (T.sc (z σ)))⁻¹ T.e = T.e :=
    (B.centralizer T.e).inv_mem ((B.mem_centralizer_iff_ad_eq _ _).mpr he)
  rw [← map_inv, c.equivariant, T.rational, smul_inv', map_inv, map_inv,
    conj_left, equivariant_ad c hz, conj_left, twist_eq hz, map_mul, mul_inv_rev,
    B.conj_mul, hc]

include c hz in
private theorem conjugate_compatible (σ : Γ) :
    σ • B.left (MulAut.conj (π g) (T.ad T.ν)) (B.conj (π g)⁻¹ T.e) =
      B.left (MulAut.conj (π g) (T.ad (C.act₁ σ T.ν))) (σ • B.conj (π g)⁻¹ T.e) := by
  rw [← conj_left, ← map_inv, c.equivariant, c.equivariant, T.compatible,
    smul_inv', map_inv, conj_left, equivariant_ad c hz]

private theorem conjugate_origin (c : T.Conjugation) (g : G) (σ : Γ) :
    σ • B.conj (π g)⁻¹ T.e =
      B.conj (π ((T.g * g⁻¹)⁻¹ * σ • (T.g * g⁻¹))) (B.conj (π g)⁻¹ T.e) := by
  rw [← map_inv, c.equivariant, T.origin, ← B.conj_mul, ← B.conj_mul, ← map_mul, ← map_mul,
    smul_mul']
  congr 2
  group

/-- Transport by left conjugation. The stabilizer cocycle takes values
in the torus killed by the twisted differential. -/
def conjugate (c : T.Conjugation) (g : G) (z : Γ → U) (hr : C.regular z)
    (hz : ∀ σ, T.sc (z σ) = g⁻¹ * σ • g) (hd : ∀ σ, C.d (z σ) = 1) : PinnedTorus C B π where
  sc := (MulAut.conj g).toMonoidHom.comp T.sc
  sc_injective := (MulAut.conj g).injective.comp T.sc_injective
  sc_equivariant σ u := by
    change g * T.sc (C.act₀ σ u) * g⁻¹ = σ • (g * T.sc u * g⁻¹)
    rw [smul_mul', smul_mul', smul_inv', ← T.sc_equivariant, twist_eq hz,
      mul_assoc g (T.sc (z σ)) (T.sc (C.act₀ σ u)), ← map_mul, mul_comm (z σ), map_mul]
    group
  ad := (MulAut.conj (π g)).toMonoidHom.comp T.ad
  ad_injective := (MulAut.conj (π g)).injective.comp T.ad_injective
  g := T.g * g⁻¹
  e := B.conj (π g)⁻¹ T.e
  origin := conjugate_origin c g
  differential u := by
    change MulAut.conj (π g) (T.ad (C.d u)) =
      (B.ad (B.conj (π g)⁻¹ T.e) (π (g * T.sc u * g⁻¹)))⁻¹ * π (g * T.sc u * g⁻¹)
    rw [map_mul π, map_mul π, map_inv π, T.differential, map_mul (MulAut.conj _), map_inv]
    change _ = (B.ad (B.conj (π g)⁻¹ T.e) (MulAut.conj (π g) (π (T.sc u))))⁻¹ * _
    rw [ad_conj]
    rfl
  ν := T.ν
  compatible := conjugate_compatible c hz
  rational σ := by
    change σ • B.left (MulAut.conj (π g) (T.ad T.ν)) (B.conj (π g)⁻¹ T.e) =
      B.left (MulAut.conj (π g) (T.ad T.ν)) (B.conj (π g)⁻¹ T.e)
    rw [← conj_left]
    exact conjugate_rational c hz hd σ
  r := T.r
  n σ := MulAut.conj g (T.n σ)
  fixed σ := by
    change B.ad (B.conj (π g)⁻¹ T.e) (π (MulAut.conj g (T.sc (T.r σ)) * MulAut.conj g (T.n σ))) =
      π (MulAut.conj g (T.sc (T.r σ)) * MulAut.conj g (T.n σ))
    rw [← map_mul, MulAut.conj_apply, map_mul π, map_mul π, map_inv π, ← MulAut.conj_apply,
      ad_conj, T.fixed]
  splitting σ τ := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_mul (MulAut.conj g)]
    rw [T.splitting]
    simp only [MulAut.conj_apply, smul_mul', smul_inv']
    group
  v := T.v * z⁻¹
  coord σ := by
    change MulAut.conj g (T.sc (T.v σ * (z σ)⁻¹)) =
      MulAut.conj g (T.sc (T.r σ)) * MulAut.conj g (T.n σ) * ((T.g * g⁻¹)⁻¹ * σ • (T.g * g⁻¹))
    rw [map_mul T.sc, map_inv, hz, T.coord, smul_mul', smul_inv']
    simp only [MulAut.conj_apply]
    group
  regular := c.regular z hr

theorem transport_conjugate (c : T.Conjugation) (g : G) (z : Γ → U) (hr : C.regular z)
    (hz : ∀ σ, T.sc (z σ) = g⁻¹ * σ • g) (hd : ∀ σ, C.d (z σ) = 1) :
    T.Transport (conjugate c g z hr hz hd) g := ⟨fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem point_conjugate (c : T.Conjugation) (g : G) (z : Γ → U) (hr : C.regular z)
    (hz : ∀ σ, T.sc (z σ) = g⁻¹ * σ • g) (hd : ∀ σ, C.d (z σ) = 1) :
    let T' := conjugate c g z hr hz hd
    B.left (T'.ad T'.ν) T'.e = B.conj (π g)⁻¹ (B.left (T.ad T.ν) T.e) :=
  (conj_left B (π g) (T.ad T.ν) T.e).symm

end Langlands.Endoscopy.Weighted.PinnedTorus
