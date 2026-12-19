import Langlands.Endoscopy.Weighted.OrbitComparison

/-! # Abelianization of a rational element of the descended group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

variable {Γ S R Y A V H : Type*} [Group Γ] [TopologicalSpace Γ] [Group R]
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y]
  {x : MulAction.fixedPoints Γ Y} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup V]
  [Group H] [MulDistribMulAction Γ H]

/-- Coordinates for writing a rational element of `R` on geometric points
`H` as the product of a lift to `S` and a central element of the torus `V`.
`A` is the torus in `S` and the differential of `E` is the covering map. -/
structure AbelianLift (d : LieOrbitFactor S x A) (l : RationalLifts Γ S R)
    (E : TorusComplex Γ A V) (H : Type*) [Group H] [MulDistribMulAction Γ H] where
  center : Subgroup.center S ≤ isotropy S x
  action : ∀ (σ : Γ) a, E.act₀ σ a = σ • a
  regular : ∀ z, IsLocallyConstant z → E.regular z
  sc : S →* H
  equivariant : ∀ (σ : Γ) g, sc (σ • g) = σ • sc g
  torus : V →* H
  injective : Function.Injective torus
  eqv : ∀ (σ : Γ) v, torus (E.act₁ σ v) = σ • torus v
  cover : ∀ t : isotropy S x, torus (E.d (d.e t)) = sc t.val
  rat : R →* H
  fixed : ∀ (σ : Γ) a, σ • rat a = rat a
  b : R → V
  central : ∀ a, torus (b a) ∈ Subgroup.center H
  split : ∀ a, rat a = sc (l.lift a).val * torus (b a)

namespace AbelianLift
variable {d : LieOrbitFactor S x A} {l : RationalLifts Γ S R} {E : TorusComplex Γ A V}
  (M : AbelianLift d l E H)

/-- The connecting cocycle of the adjoint lift in the stabilizer. -/
def z (a : R) : Cocycle Γ A := OrbitEmbedding.cocycle d (liftTransporter M.center (l.lift a))

theorem z_eq (a : R) (σ : Γ) :
    (M.z a).val σ = d.e ⟨(l.lift a).val⁻¹ * σ • (l.lift a).val, M.center ((l.lift a).property σ)⟩ := by
  apply congrArg d.e
  apply Subtype.ext
  change (liftTransporter M.center (l.lift a)).val⁻¹ * σ • (liftTransporter M.center (l.lift a)).val = _
  rw [liftTransporter_val]

theorem z_lc (a : R) : IsLocallyConstant (M.z a).val :=
  OrbitEmbedding.locallyConstant d (liftTransporter M.center (l.lift a))

/-- The geometric cycle has the inverse of the connecting cocycle because
its degree-one component is the central multiplier. -/
def representative (a : R) : (Γ → A) × V := ((M.z a).val⁻¹, M.b a)

theorem cycle (a : R) : E.IsCycle (M.representative a) := by
  refine ⟨M.regular _ ((M.z_lc a).comp (fun t => t⁻¹)), fun σ τ => ?_, fun σ => ?_⟩
  · change ((M.z a).val (σ * τ))⁻¹ = ((M.z a).val σ)⁻¹ * E.act₀ σ (((M.z a).val τ)⁻¹)
    rw [(M.z a).property, map_inv, M.action, mul_inv_rev, mul_comm]
  · change E.d (((M.z a).val σ)⁻¹) = (M.b a)⁻¹ * E.act₁ σ (M.b a)
    rw [mul_comm ((M.b a)⁻¹)]
    apply M.injective
    rw [map_mul, map_inv, M.eqv, map_inv, map_inv, M.z_eq, M.cover]
    have h := M.fixed σ a
    rw [M.split, smul_mul', ← M.equivariant] at h
    change (M.sc ((l.lift a).val⁻¹ * σ • (l.lift a).val))⁻¹ = _
    rw [map_mul, map_inv, mul_inv_rev, inv_inv]
    have h' := congrArg (fun k => (M.sc (σ • (l.lift a).val))⁻¹ * k * (M.torus (M.b a))⁻¹) h.symm
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right] using h'

/-- The central discrepancy of two choices of lift. -/
def defect (a b : R) : isotropy S x :=
  ⟨((l.lift a * l.lift b).val)⁻¹ * (l.lift (a * b)).val, M.center (l.central a b)⟩

theorem lift_mul (a b : R) :
    (l.lift (a * b)).val = (l.lift a).val * (l.lift b).val * (M.defect a b).val :=
  (mul_inv_cancel_left _ _).symm

theorem z_mul (a b : R) (σ : Γ) :
    (M.z (a * b)).val σ =
      (d.e (M.defect a b))⁻¹ * ((M.z a).val σ * (M.z b).val σ) * σ • d.e (M.defect a b) := by
  rw [← d.he, M.z_eq, M.z_eq, M.z_eq, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  apply congrArg d.e
  apply Subtype.ext
  change (l.lift (a * b)).val⁻¹ * σ • (l.lift (a * b)).val =
    (M.defect a b).val⁻¹ * (((l.lift a).val⁻¹ * σ • (l.lift a).val) *
      ((l.lift b).val⁻¹ * σ • (l.lift b).val)) * σ • (M.defect a b).val
  have h := Subgroup.mem_center_iff.mp ((l.lift a).property σ) (l.lift b).val⁻¹
  rw [M.lift_mul, smul_mul', smul_mul', mul_inv_rev, mul_inv_rev, ← mul_assoc,
    mul_assoc (M.defect a b).val⁻¹]
  rw [show ((l.lift a).val⁻¹ * σ • (l.lift a).val) *
      ((l.lift b).val⁻¹ * σ • (l.lift b).val) =
      (l.lift b).val⁻¹ * ((l.lift a).val⁻¹ * σ • (l.lift a).val) * σ • (l.lift b).val by
    rw [h]; simp only [mul_assoc]]
  simp only [mul_assoc]

theorem b_mul (a b : R) :
    M.b a * M.b b = M.b (a * b) * E.d (d.e (M.defect a b)) := by
  have h := map_mul M.rat a b
  rw [M.split, M.split, M.split, M.lift_mul, map_mul, map_mul] at h
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (M.torus (M.b a)),
    ← Subgroup.mem_center_iff.mp (M.central a), mul_assoc] at h
  apply M.injective
  rw [mul_comm (M.b (a * b)), map_mul, map_mul, M.cover]
  exact mul_left_cancel (mul_left_cancel h.symm)

theorem representative_mul (a b : R) :
    M.representative a * M.representative b =
      M.representative (a * b) * E.boundary (d.e (M.defect a b)) := by
  refine Prod.ext (funext fun σ => ?_) (M.b_mul a b)
  change ((M.z a).val σ)⁻¹ * ((M.z b).val σ)⁻¹ =
    ((M.z (a * b)).val σ)⁻¹ * ((d.e (M.defect a b))⁻¹ * E.act₀ σ (d.e (M.defect a b)))
  rw [M.z_mul, M.action, mul_comm ((d.e (M.defect a b))⁻¹) ((M.z a).val σ * _),
    mul_assoc, mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul, mul_inv_rev, mul_comm]

variable {W U' V' : Type*} [Group W] [CommGroup U'] [CommGroup V'] {D : TorusComplex W U' V'}

/-- Character of the rational group attached to a dual cycle by the
pairing on the abelianization complex. -/
def character (P : TorusComplex.Pairing E D) {y : (W → U') × V'} (hy : D.IsCycle y) :
    R →* ℂˣ := MonoidHom.mk' (fun a => P.pair (M.representative a) y) (by
  intro a b
  have h := M.representative_mul a b
  have hprod : E.IsCycle (M.representative a * M.representative b) := by
    refine ⟨M.regular _ ((M.z_lc a).inv.mul (M.z_lc b).inv), fun σ τ => ?_, fun σ => ?_⟩
    · simp only [Prod.fst_mul, Pi.mul_apply, (M.cycle a).2.1, (M.cycle b).2.1, map_mul]
      ac_rfl
    · simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, (M.cycle a).2.2, (M.cycle b).2.2,
        mul_inv_rev]
      ac_rfl
  rw [← P.mul_left _ _ _ (M.cycle a) (M.cycle b) hprod hy, h]
  exact (P.change_left _ _ _ (M.cycle _) hy (h ▸ hprod)).symm)

variable {U V₀ B N : Type*} [CommGroup U] [CommGroup V₀] [CommGroup B] [CommGroup N]
  {C : TorusComplex Γ U V₀} {D₀ : TorusComplex W B N}

/-- The descended simply connected torus maps into the kernel of `1 - θ`.
The central multiplier has trivial image in this comparison. -/
def toTwisted (j : KernelTorusMap A C) (hl : ∀ z, E.regular z → IsLocallyConstant z) :
    E.Map C where
  f₀ := j.incl
  f₁ := 1
  eq₀ σ a := by rw [M.action]; exact j.equivariant σ a
  eq₁ := by simp
  comm a := (j.killed a).symm
  regular z h := j.regular _ (hl z h)

/-- Dual projection onto the adjoint torus of the descended group. -/
def fromTwisted (D : TorusComplex W U' V') (D₀ : TorusComplex W B N) (q : V' →* N)
    (he : ∀ w v, q (D.act₁ w v) = D₀.act₁ w (q v)) (hd : ∀ u, q (D.d u) = 1)
    (hr : D₀.regular 1) : D.Map D₀ where
  f₀ := 1
  f₁ := q
  eq₀ := by simp
  eq₁ := he
  comm u := by simp [hd]
  regular _ _ := hr

/-- The `t_w / θ(t_w)` term of the endoscopic relation disappears upon
restriction to the fixed torus. The action on `s` includes the Weyl action. -/
theorem projected_relation {T : Type*} [CommGroup T] (θ : MulAut T) (p : T →* B)
    (hp : ∀ t, p (θ t) = p t) (s : T) (α t twist : W → T)
    (ha : ∀ w, s = α w * (t w * (θ (t w))⁻¹) * twist w)
    (hs : ∀ w, p (twist w) = D₀.act₀ w (p s)) :
    ∀ w, p s = (p ∘ α) w * D₀.act₀ w (p s) := by
  intro w
  simpa only [map_mul, map_inv, hp, mul_inv_cancel, mul_one, hs, Function.comp_apply] using
    congrArg p (ha w)

/-- Projecting the endoscopic relation to the dual torus of the descended
group turns the central Weil parameter into the image of the dual cycle,
up to the boundary of the projected endoscopic element. -/
theorem dual_change (q : V' →* N) (he : ∀ w v, q (D.act₁ w v) = D₀.act₁ w (q v))
    (hd : ∀ u, q (D.d u) = 1) (hr : D₀.regular 1)
    (y : (W → U') × V') (α : W → B) (s : B) (hs : D₀.d s = q y.2)
    (ha : ∀ w, s = α w * D₀.act₀ w s) :
    (fromTwisted D D₀ q he hd hr).push y = (α, 1) * D₀.boundary s := by
  refine Prod.ext (funext fun w => ?_) ?_
  · change 1 = α w * (s⁻¹ * D₀.act₀ w s)
    rw [mul_left_comm, ← ha, inv_mul_cancel]
  · exact hs.symm.trans (one_mul _).symm

theorem character_eq_weight (P : TorusComplex.Pairing C D) (Q : TorusComplex.Pairing E D₀)
    (j : KernelTorusMap A C) (hl : ∀ z, E.regular z → IsLocallyConstant z)
    (q : V' →* N) (he : ∀ w v, q (D.act₁ w v) = D₀.act₁ w (q v))
    (hd : ∀ u, q (D.d u) = 1) (hr : D₀.regular 1)
    (hn : TorusComplex.Natural (M.toTwisted j hl) (fromTwisted D D₀ q he hd hr) Q P)
    {y : (W → U') × V'} (hy : D.IsCycle y) (hχ : j.character P hy = d.χ)
    {α : W → B} (hα : D₀.IsCycle (α, 1)) (s : B) (hs : D₀.d s = q y.2)
    (ha : ∀ w, s = α w * D₀.act₀ w s) :
    M.character Q hα = l.weight d M.center := by
  apply MonoidHom.ext
  intro a
  have h := hn _ _ (M.cycle a) hy
  have hc := (fromTwisted D D₀ q he hd hr).cycle hy
  rw [dual_change q he hd hr y α s hs ha] at hc h
  rw [Q.change_right _ _ _ (M.cycle a) hα hc] at h
  change Q.pair (M.representative a) (α, 1) = (d.χ (d.classOf (liftTransporter M.center (l.lift a))))⁻¹
  rw [h, ← hχ, ← OrbitEmbedding.class_eq, ← map_inv]
  exact (j.character_class P hy (invCocycle (M.z a)) (M.z_lc a).inv).symm

end AbelianLift
end Langlands.Endoscopy.Weighted
