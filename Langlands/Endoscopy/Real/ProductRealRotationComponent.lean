import Langlands.Endoscopy.Real.ProductRealRotationFibreProduct
import Langlands.Endoscopy.Real.ProductRealRotationFourier
import Langlands.Endoscopy.Real.OrthogonalBlockQuotientProof
import Langlands.Endoscopy.Real.RealOuterPacketStatement

/-! # Plane signs and the special orthogonal occurrence quotient -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean Packet Multiplicative TorusCocycle EllipticPlanes
open EvenOrthogonal (dual Space full standard)

variable {m : ℕ} {χ : RealWeil →* ℤˣ} {ι : Type*} [Fintype ι]
  {ρ : RealWeil →* full m (1 : ℂˣ)}

/-- The special occurrence quotient in multiplicative notation. -/
abbrev Component (L : OrthogonalBlocks ρ ι) :=
  Multiplicative (L.family.SOEven (orthogonalBlockCentralizer ρ L).1)

/-- The projection specified by the action on the blocks and the inclusion square. -/
def componentMap (L : OrthogonalBlocks ρ ι) : specialParameterCentralizer ρ →* Component L :=
  (orthogonalBlockQuotient ρ L).choose_spec.choose_spec.choose_spec.choose

theorem componentMap_surjective (L : OrthogonalBlocks ρ ι) : Function.Surjective (componentMap L) :=
  (orthogonalBlockQuotient ρ L).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1

theorem componentMap_eq_one (L : OrthogonalBlocks ρ ι) (g : specialParameterCentralizer ρ) :
    componentMap L g = 1 ↔ g = 1 ∨ ∀ x, g.val.val.val x = -x :=
  (orthogonalBlockQuotient ρ L).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1 g

theorem packetProjection_eq {n : ℕ} {L : OrthogonalBlocks ρ (Fin n)} (Q : RealPacketProjection L) :
    Q.p₀ = componentMap L := by
  have h := (orthogonalBlockQuotient ρ L).choose_spec.choose_spec.choose_spec.choose_spec
  exact (h.2.2.2.2.2.2.2.2.2 Q.p Q.p₀ Q.coords fun g =>
    (Q.inclusion (Q.p₀ g).toAdd).symm.trans (Q.square g)).2

variable {φ : OrthogonalSection m χ} {f : EllipticLift m χ} (hf : IsEllipticLift f)

/-- Passing from the twisted dual centralizer to the special centralizer on the standard space. -/
def specialEquiv (φ : OrthogonalSection m χ) :
    φ.dualCentralizer ≃* specialParameterCentralizer φ.toFull :=
  MulEquiv.subgroupCongr ((orthogonalSection m χ).2 φ).1

theorem dualSigns_neg (v : Space m ℂ) :
    (dualSigns hf (diagonalSigns m (-1))).val.val v = -v := by
  let t := ellipticSigns m (diagonalSigns m (-1))
  have ht : standard m χ (f (SemidirectProduct.inl t)) = (hf.dualMap t).val := by
    rw [← hf.inl_dualMap]
    change (hf.dualMap t).val * EvenOrthogonal.component m (1 : ℂˣ) (χ 1) = _
    rw [map_one, map_one, mul_one]
  change (hf.dualMap t).val.val v = _
  apply (torusPairs m).injective
  funext i
  rw [← ht, hf.2, map_neg]
  change pairScale (t i) (twoDimensionalAction _ 1 (torusPairs m v i)) = _
  have hi : t i = -1 := by
    apply Units.ext
    change ((↑(-1 : ℤˣ) : ℤ) : ℂ) = ↑(-1 : ℂˣ)
    simp
  simp [map_one, hi, pairScale]
  rfl

variable (L : OrthogonalBlocks φ.toFull ι) (E : PairSigns m ≃* φ.dualCentralizer)
  {g : dual m} (hE : ∀ t, (E t).val = g⁻¹ * dualSigns hf t * g)

include hE in
theorem specialEquiv_neg (v : Space m ℂ) :
    (specialEquiv φ (E (diagonalSigns m (-1)))).val.val.val v = -v := by
  change (E _).val.val.val v = _
  rw [hE]
  change g.val.val.symm ((dualSigns hf _).val.val (g.val.val v)) = _
  rw [dualSigns_neg, map_neg, LinearEquiv.symm_apply_apply]

/-- The projection of plane signs via the actual parameter centralizer. -/
def planeProjection : PairSigns m →* Component L :=
  (componentMap L).comp (E.trans (specialEquiv φ)).toMonoidHom

theorem planeProjection_surjective : Function.Surjective (planeProjection L E) :=
  (componentMap_surjective L).comp (E.trans (specialEquiv φ)).surjective

include hE in
theorem planeProjection_kernel : (diagonalSigns m).range = (planeProjection L E).ker := by
  ext t
  rw [MonoidHom.mem_ker]
  change _ ↔ componentMap L (specialEquiv φ (E t)) = 1
  rw [componentMap_eq_one]
  constructor
  · rintro ⟨u,rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · left
      rw [map_one, map_one, map_one]
    · exact Or.inr (specialEquiv_neg hf E hE)
  · rintro (ht | ht)
    · refine ⟨1,?_⟩
      apply E.injective
      apply (specialEquiv φ).injective
      rw [map_one, map_one, map_one, ht]
    · refine ⟨-1,?_⟩
      apply E.injective
      apply (specialEquiv φ).injective
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply LinearEquiv.ext
      exact fun v => (specialEquiv_neg hf E hE v).trans (ht v).symm

/-- Plane signs modulo simultaneous negation in the occurrence coordinates of `L`. -/
def componentEquiv (hE : ∀ t, (E t).val = g⁻¹ * dualSigns hf t * g) :
    RotationDual m ≃* Component L :=
  QuotientGroup.liftEquiv _ (planeProjection_surjective L E) (planeProjection_kernel hf L E hE)

theorem componentEquiv_apply (t : PairSigns m) :
    componentEquiv hf L E hE (toRotationDual m t) = componentMap L (specialEquiv φ (E t)) := rfl

variable {z : PairSigns m}

/-- The character of the special occurrence quotient obtained from the relative signature. -/
def componentLabel (hE : ∀ t, (E t).val = g⁻¹ * dualSigns hf t * g) (r : RotationSigns z) :
    AddChar (L.family.SOEven (orthogonalBlockCentralizer φ.toFull L).1) ℂ :=
  AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp
    ((rotationLabel r).comp (componentEquiv hf L E hE).symm.toMonoidHom))

theorem componentLabel_apply (r : RotationSigns z) (t : PairSigns m) :
    componentLabel hf L E hE r (componentMap L (specialEquiv φ (E t))).toAdd =
      (rotationLabel r (toRotationDual m t) : ℂ) := by
  change ((rotationLabel r ((componentEquiv hf L E hE).symm
    (componentMap L (specialEquiv φ (E t))))) : ℂ) = _
  rw [← componentEquiv_apply hf L E hE, MulEquiv.symm_apply_apply]

theorem componentLabel_packet {n : ℕ} {B : OrthogonalBlocks φ.toFull (Fin n)}
    (Q : RealPacketProjection B) (r : RotationSigns z) (t : PairSigns m) :
    componentLabel hf B E hE r (Q.p₀ (specialEquiv φ (E t))).toAdd =
      (signLabel m (r.val / z) t : ℂ) := by
  rw [packetProjection_eq Q, componentLabel_apply, rotationLabel_apply]

theorem componentLabel_injective :
    Function.Injective (componentLabel (z := z) hf L E hE) := by
  intro r q hrq
  apply rotationLabel_injective z
  apply MonoidHom.ext
  intro u
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range u
  apply Units.ext
  exact (componentLabel_apply hf L E hE r t).symm.trans (by
    rw [hrq, componentLabel_apply]
    rfl)

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
