import Langlands.Stabilization.Elliptic.PairSectionObstruction
import Langlands.Stabilization.Elliptic.RegularTransferReduction

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Matrix.GeneralLinearGroup Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace PairSection

/-- The pinned involution on the dual of the unitary group of degree two
inverts only central elements. -/
theorem central_of_pinned_inv (g : ComplexGL 2)
    (h : scalar (Fin 2) (det g)⁻¹ * g = g⁻¹) (y : ComplexGL 2) : g * y = y * g := by
  have hsq : g * g = scalar (Fin 2) (det g) := by
    calc g * g = scalar (Fin 2) (det g) * (scalar (Fin 2) (det g)⁻¹ * g) * g := by
            rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      _ = scalar (Fin 2) (det g) := by rw [h, inv_mul_cancel_right]
  have hadj : g.val = g.val.adjugate := by
    apply (Units.mul_right_inj g).mp
    rw [Matrix.mul_adjugate, ← coe_mul, hsq, coe_scalar, val_det_apply]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [Matrix.adjugate_fin_two] at hadj
  have he : g.val 0 0 = g.val 1 1 := congrArg (fun A => A 0 0) hadj
  have h01 : g.val 0 1 = 0 := neg_eq_self.mp (congrArg (fun A => A 0 1) hadj).symm
  have h10 : g.val 1 0 = 0 := neg_eq_self.mp (congrArg (fun A => A 1 0) hadj).symm
  have hg : g.val = Matrix.scalar (Fin 2) (g.val 0 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, he]
  apply Units.ext
  rw [coe_mul, coe_mul, hg]
  exact Matrix.scalar_comm _ (Commute.all _) _

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "Γ" => Gal(AlgebraicClosure F/F)

omit [NumberField F] in
/-- A lift of an involution which inverts an element of the dual group forces
that element to be central if the lift itself is an involution. -/
theorem central_of_lift {σ : Γ} (ρ : ComplexGL 2 →* ComplexGL L.n)
    (hinj : Function.Injective ρ) (hrange : ρ.range = L.dual)
    {r : ComplexGL L.n} (hr : (r, σ) ∈ L.group) (hr2 : r * r = 1)
    (hθ : ∀ g, r * ρ g * r⁻¹ = ρ (scalar (Fin 2) (det g)⁻¹ * g))
    {w : ComplexGL L.n} (hw : (w, σ) ∈ L.group) (hw2 : w * w = 1)
    {u : ComplexGL L.n} (hu : u ∈ L.dual) (hwu : w * u * w⁻¹ = u⁻¹) :
    ∀ y ∈ L.dual, u * y = y * u := by
  have hwr : w * r⁻¹ ∈ L.dual := by
    change (w * r⁻¹, (1 : Γ)) ∈ L.group
    simpa using L.group.mul_mem hw (L.group.inv_mem hr)
  rw [← hrange] at hwr hu
  obtain ⟨g, hg⟩ := hwr
  have hgθ : scalar (Fin 2) (det g)⁻¹ * g = g⁻¹ := by
    apply hinj
    rw [← hθ, map_inv, hg, mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left hw2,
      inv_eq_of_mul_eq_one_left hr2, mul_assoc r (w * r), mul_assoc w, hr2, mul_one]
  obtain ⟨v, hv⟩ := hu
  have hcomm : ρ g * ρ v = ρ v * ρ g := by
    rw [← map_mul, ← map_mul, central_of_pinned_inv g hgθ v]
  have hvθ : scalar (Fin 2) (det v)⁻¹ * v = v⁻¹ := by
    apply hinj
    rw [← hθ, map_inv, hv, ← hwu]
    rw [hg, hv] at hcomm
    have hrt : r⁻¹ * u * r = w⁻¹ * u * w := by
      calc r⁻¹ * u * r = w⁻¹ * (w * r⁻¹ * u) * r := by group
        _ = w⁻¹ * u * w := by rw [hcomm]; group
    rw [inv_eq_of_mul_eq_one_left hr2, inv_eq_of_mul_eq_one_left hw2] at hrt ⊢
    exact hrt
  intro y hy
  rw [← hrange] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [← hv, ← map_mul, ← map_mul, central_of_pinned_inv v hvθ a]

/-- The cocycle identity determines the action on the image of `s` for every
individual lift, independently of whether the extension splits. -/
theorem conjugate_by_lift (M : DualModel F G L) {A : EllipticTriple F L}
    {b : Choice F A.H} {a : Choice F G} (φ : b.torus ≅ a.torus) {x : ComplexGL L.n}
    (hx : AdmissibleVia M A b a
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso φ) x)
    {u : TorusDualPoints a} (hu : x * A.sDual * x⁻¹ = M.embed a u)
    {σ : Γ} {h : ComplexGL L.n} (hh : (h, σ) ∈ A.D.group) :
    x * h * x⁻¹ * M.embed a u * (x * h * x⁻¹)⁻¹ =
      M.embed a (u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) := by
  have hs : A.sDual * h * A.sDual⁻¹ = A.cDual σ * h := by
    simpa using congrArg Prod.fst (A.D.conj _ hh)
  have hh' : h * A.sDual * h⁻¹ = (A.cDual σ)⁻¹ * A.sDual := by
    calc h * A.sDual * h⁻¹ = (A.cDual σ)⁻¹ * (A.cDual σ * h) * A.sDual * h⁻¹ := by group
      _ = (A.cDual σ)⁻¹ * A.sDual := by rw [← hs]; group
  have hc : x * (A.cDual σ)⁻¹ = (A.cDual σ)⁻¹ * x :=
    Subgroup.mem_centralizer_iff.mp
      ((Subgroup.centralizer _).inv_mem (A.D.isCocycle.2.1 σ).2) x hx.1
  rw [embed_galois_conj_s M φ hx hu, ← hu]
  calc x * h * x⁻¹ * (x * A.sDual * x⁻¹) * (x * h * x⁻¹)⁻¹
      = x * (h * A.sDual * h⁻¹) * x⁻¹ := by group
    _ = (A.cDual σ)⁻¹ * (x * A.sDual * x⁻¹) := by rw [hh', ← mul_assoc, hc]; group

/-- A homomorphic section sends an element of order dividing two to another
such element. Conjugation by the admissibility witness preserves this property. -/
theorem section_lift {A : EllipticTriple F L} (s : Γ →* ComplexGL L.n)
    (hs : ∀ τ, (s τ, τ) ∈ A.D.group) {σ : Γ} (hσ : σ * σ = 1)
    {x : ComplexGL L.n} (hx : x ∈ L.dual) :
    (x * s σ * x⁻¹, σ) ∈ L.group ∧ (x * s σ * x⁻¹) * (x * s σ * x⁻¹) = 1 := by
  constructor
  · have hx' : (x, (1 : Γ)) ∈ L.group := hx
    have h : (s σ, σ) ∈ L.group := A.D.le (hs σ)
    simpa using L.group.mul_mem (L.group.mul_mem hx' h) (L.group.inv_mem hx')
  · calc x * s σ * x⁻¹ * (x * s σ * x⁻¹) = x * s (σ * σ) * x⁻¹ := by rw [map_mul]; group
      _ = 1 := by rw [hσ, map_one]; group

end PairSection

/-- Under the pinned degree-two unitary action, a section in the endoscopic
subgroup forces the restriction of the transferred `s` to be trivial. -/
theorem pairSectionObstruction : PairSectionObstructionStatement := by
  intro F _ _ G L M hG p σ hσ hact ρ hinj hrange r hr hr2 hθ A z hz s hs
  obtain ⟨φ, x, u, -, hx, hu, hκ⟩ := hz
  obtain ⟨hw, hw2⟩ := PairSection.section_lift (A := A) s hs hσ hx.1
  have hwu := PairSection.conjugate_by_lift M φ hx hu (hs σ)
  have huinv : u.comp (torusAction p.1.rep.a σ⁻¹).toAddMonoidHom.toMultiplicative = u⁻¹ := by
    rw [inv_eq_of_mul_eq_one_left hσ]
    apply MonoidHom.ext
    intro v
    change u (ofAdd (torusAction p.1.rep.a σ v.toAdd)) = (u v)⁻¹
    rw [hact, ofAdd_neg, map_inv]
    rfl
  rw [huinv, show M.embed p.1.rep.a u⁻¹ = (M.embed p.1.rep.a u)⁻¹ from
    map_inv (M.embed p.1.rep.a) u] at hwu
  rw [← hκ]
  apply toScDual_eq_one_of_central M hG
  exact PairSection.central_of_lift ρ hinj hrange hr hr2 hθ hw hw2
    ((M.isDual _).2.1 ⟨u, rfl⟩) hwu

end Langlands.Stabilization.Elliptic
