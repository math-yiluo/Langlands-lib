import Langlands.Stabilization.Elliptic.PairSectionObstructionProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.PairSectionObstruction
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Matrix.GeneralLinearGroup Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace PairSection

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The cocycle identity determines the action on the image of `s` for every
individual lift, independently of whether the extension splits. -/
theorem conjugate_by_lift (M : DualModel F G L) {A : GaloisEllipticTriple F L}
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
theorem section_lift {A : GaloisEllipticTriple F L} (s : Γ →* ComplexGL L.n)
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
  exact _root_.Langlands.Stabilization.Elliptic.PairSection.central_of_lift ρ hinj hrange hr hr2 hθ hw hw2
    ((M.isDual _).2.1 ⟨u, rfl⟩) hwu

end Langlands.Stabilization.Elliptic.GaloisTransfer
