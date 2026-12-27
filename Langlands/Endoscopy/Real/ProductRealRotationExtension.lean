import Langlands.Endoscopy.Real.ProductRealRotationFibreWeil
import Langlands.Endoscopy.Real.ProductRealRotationOriented

/-! # Orthogonal block extensions inside the ambient L-group -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean TorusCocycle
open EvenOrthogonal (dual standard)

variable {s : Shape} {m : ℕ} (hn : s.NO = 2 * (m + 1)) (χ : RealWeil →* ℤˣ)

local notation "L" => dual m ⋊[EvenOrthogonal.twist m χ] RealWeil

/-- The ambient standard representation in chamber coordinates. -/
def lMatrix (hn : s.NO = 2 * (m + 1)) (χ : RealWeil →* ℤˣ) :
    (dual m ⋊[EvenOrthogonal.twist m χ] RealWeil) →* PlaneMatrix (Index s) :=
  (fullMatrix hn).comp (standard m χ)

theorem lMatrix_inl (g : dual m) : lMatrix hn χ (SemidirectProduct.inl g) = dualMatrix hn g := by
  change fullMatrix hn (g.val * EvenOrthogonal.component m (1 : ℂˣ) (χ 1)) = _
  rw [map_one, map_one, mul_one]
  rfl

theorem lMatrix_ext {x y : L} (hr : x.right = y.right)
    (h : lMatrix hn χ x = lMatrix hn χ y) : x = y := by
  have hs := fullMatrix_injective hn h
  change x.left.val * EvenOrthogonal.component m (1 : ℂˣ) (χ x.right) =
    y.left.val * EvenOrthogonal.component m (1 : ℂˣ) (χ y.right) at hs
  rw [hr] at hs
  exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel hs)) hr

variable (u : Index s → ℤˣ)

/-- The subgroup of the orthogonal L-group with both block determinants prescribed. -/
noncomputable def extension (hn : s.NO = 2 * (m + 1)) (χ : RealWeil →* ℤˣ) (u : Index s → ℤˣ) :
    Subgroup (dual m ⋊[EvenOrthogonal.twist m χ] RealWeil) where
  carrier := {x | lMatrix hn χ x ∈ blockFibre u x.right}
  one_mem' := by
    change lMatrix hn χ 1 ∈ blockFibre u 1
    rw [map_one, blockFibre_one]
    exact mem_connectedComponentIn ⟨⟨one_mem_matrixIsometries _,det_one⟩,by simp⟩
  mul_mem' {x y} hx hy := by
    change lMatrix hn χ (x * y) ∈ blockFibre u (x * y).right
    rw [map_mul, SemidirectProduct.mul_right]
    exact mul_mem_blockFibre hx hy
  inv_mem' {x} hx := by
    change lMatrix hn χ x⁻¹ ∈ blockFibre u x.right⁻¹
    refine inv_mem_blockFibre (A := lMatrix hn χ x) hx (fullMatrix_isometry hn _) ?_ ?_
    · rw [← map_mul, mul_inv_cancel, map_one]
    · rw [← map_mul, inv_mul_cancel, map_one]

theorem inl_mem_extension (g : dual m) :
    SemidirectProduct.inl g ∈ extension hn χ u ↔
      dualMatrix hn g ∈ connectedComponentIn (signGroup u) 1 := by
  change lMatrix hn χ (SemidirectProduct.inl g) ∈ blockFibre u 1 ↔ _
  rw [lMatrix_inl, blockFibre_one]

theorem extension_kernel : lMatrix hn χ '' {x : L | x ∈ extension hn χ u ∧ x.right = 1} =
    connectedComponentIn (signGroup u) 1 := by
  ext A
  constructor
  · rintro ⟨x,⟨hx,hr⟩,rfl⟩
    change lMatrix hn χ x ∈ blockFibre u x.right at hx
    rwa [hr, blockFibre_one] at hx
  · intro ha
    have hp : A ∈ properMatrices (axisForm (Index s)) := (connectedComponentIn_subset _ _ ha).1
    rw [← range_dualMatrix hn] at hp
    obtain ⟨g,rfl⟩ := hp
    exact ⟨SemidirectProduct.inl g, ⟨(inl_mem_extension hn χ u g).mpr ha,rfl⟩, lMatrix_inl hn χ g⟩

variable {χ} {f : EllipticLift m χ} (hf : IsEllipticLift f)

theorem extension_commutes (t : PairSigns m) {x : L} (hx : x ∈ extension hn χ (chamberSigns hn t)) :
    SemidirectProduct.inl (dualSigns hf t) * x = x * SemidirectProduct.inl (dualSigns hf t) := by
  apply lMatrix_ext hn χ
  · simp
  rw [map_mul, map_mul, lMatrix_inl, dualMatrix_signs]
  exact (mem_blockFibre_iff.mp hx).1

variable (e : Index s → ℤ)

theorem composed_mem_extension (w : RealWeil) :
    ((ofWeights e).composed hn hf).val w ∈ extension hn χ u := by
  let φ := (ofWeights e).composed hn hf
  change fullMatrix hn (φ.toFull w) ∈ blockFibre u (φ.val w).right
  rw [show (φ.val w).right = w from DFunLike.congr_fun φ.property w,
    fullMatrix_composed hn hf e w]
  exact weilAction_mem_blockFibre u _ w

/-- Splitting given by the normalized exponent in chamber coordinates. -/
def extensionSection : RealWeil →* extension hn χ u :=
  ((ofWeights e).composed hn hf).val.codRestrict _ (composed_mem_extension hn u hf e)

theorem extensionSection_right (w : RealWeil) : (extensionSection hn u hf e w).val.right = w :=
  DFunLike.congr_fun ((ofWeights e).composed hn hf).property w

theorem extensionSection_matrix (w : RealWeil) : lMatrix hn χ (extensionSection hn u hf e w).val =
    weilAction (ofWeights e).corrected w := fullMatrix_composed hn hf e w

include hf in
theorem extension_fibre (w : RealWeil) (A : PlaneMatrix (Index s)) :
    A ∈ blockFibre u w ↔ ∃! x : extension hn χ u, x.val.right = w ∧ lMatrix hn χ x.val = A := by
  constructor
  · intro ha
    let k : Index s → ℤ := 0
    let y := extensionSection hn u hf k w
    rw [blockFibre_coset u (ofWeights k).corrected w] at ha
    obtain ⟨B,hb,rfl⟩ := ha
    rw [← extension_kernel hn χ u] at hb
    obtain ⟨z,⟨hz,hr⟩,rfl⟩ := hb
    have hy : y.val.right = w := extensionSection_right hn u hf k w
    have he : lMatrix hn χ y.val = weilAction (ofWeights k).corrected w :=
      extensionSection_matrix hn u hf k w
    have h₁ : (z * y.val).right = w := by rw [SemidirectProduct.mul_right, hr, hy, one_mul]
    have h₂ : lMatrix hn χ (z * y.val) = lMatrix hn χ z * weilAction (ofWeights k).corrected w := by
      rw [map_mul, he]
    refine ⟨⟨z * y.val, (extension hn χ u).mul_mem hz y.property⟩, ⟨h₁,h₂⟩, ?_⟩
    exact fun a h => Subtype.ext (lMatrix_ext hn χ (h.1.trans h₁.symm) (h.2.trans h₂.symm))
  · rintro ⟨x,⟨hr,hx⟩,_⟩
    rw [← hx, ← hr]
    exact x.property

variable {e} {φ : OrthogonalSection m χ}

include hf in
theorem oriented_factors_extension (ho : OrientedSpectrum φ e) :
    ∃ g : dual m, ∀ w, SemidirectProduct.inl g * φ.val w =
      (extensionSection hn u hf e w).val * SemidirectProduct.inl g :=
  (OrientedSpectrum.iff_factors hn hf).mp ho

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
