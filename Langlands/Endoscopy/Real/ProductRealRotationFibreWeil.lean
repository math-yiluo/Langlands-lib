import Langlands.Endoscopy.Real.ProductRealRotationWeil

/-! # The two orthogonal determinant conditions over the same Weil element -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Isometries with the determinant prescribed by the number of planes and the Weil element. -/
def axisFibre (ι : Type*) [DecidableEq ι] [Fintype ι] (w : RealWeil) : Set (PlaneMatrix ι) :=
  {A | A ∈ matrixIsometries (axisForm ι) ∧
    A.det = (realMark ((-1 : ℤˣ) ^ Fintype.card ι) w : ℂ)}

variable (u : ι → ℤˣ)

/-- Assemble the two fibres at one Weil element, prescribing the determinant on each block. -/
def blockFibre (w : RealWeil) : Set (PlaneMatrix ι) :=
  assemble u '' (axisFibre (Pos u) w ×ˢ axisFibre (Neg u) w)

theorem axisFibre_one : axisFibre ι 1 = properMatrices (axisForm ι) := by
  simp [axisFibre, properMatrices]

theorem blockFibre_one : blockFibre u 1 = connectedComponentIn (signGroup u) 1 := by
  rw [blockFibre, axisFibre_one, axisFibre_one, signGroup_component]

section
variable {u} {w v : RealWeil} {A B : PlaneMatrix ι}

theorem mul_mem_axisFibre (ha : A ∈ axisFibre ι w) (hb : B ∈ axisFibre ι v) :
    A * B ∈ axisFibre ι (w * v) := by
  refine ⟨?_,?_⟩
  · have h : Aᵀ * axisForm ι * A = axisForm ι := ha.1
    change (A * B)ᵀ * axisForm ι * (A * B) = axisForm ι
    rw [transpose_mul, mul_assoc _ Aᵀ, ← mul_assoc _ A, mul_assoc _ _ A, h]
    exact hb.1
  · rw [det_mul, ha.2, hb.2, map_mul, Units.val_mul]

theorem mul_mem_blockFibre (ha : A ∈ blockFibre u w) (hb : B ∈ blockFibre u v) :
    A * B ∈ blockFibre u (w * v) := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  exact ⟨p*q, ⟨mul_mem_axisFibre hp.1 hq.1, mul_mem_axisFibre hp.2 hq.2⟩, (assemble_mul u p q).symm⟩

theorem mem_blockFibre_iff : A ∈ blockFibre u w ↔
    signElement u * A = A * signElement u ∧ A ∈ matrixIsometries (axisForm ι) ∧
    (extract u A).1.det = (realMark ((-1 : ℤˣ) ^ Fintype.card (Pos u)) w : ℂ) ∧
    (extract u A).2.det = (realMark ((-1 : ℤˣ) ^ Fintype.card (Neg u)) w : ℂ) := by
  rw [sign_commute_iff]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [extract_assemble, assemble_isometry_iff]
    exact ⟨rfl, ⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
  · rintro ⟨h,hi,hp,hq⟩
    rw [← h, assemble_isometry_iff] at hi
    exact ⟨_, ⟨⟨hi.1,hp⟩,⟨hi.2,hq⟩⟩, h⟩

private theorem det_partner {X Y : PlaneMatrix ι} (h : X * Y = 1)
    (hd : X.det = (realMark ((-1 : ℤˣ) ^ Fintype.card ι) w : ℂ)) :
    Y.det = (realMark ((-1 : ℤˣ) ^ Fintype.card ι) w⁻¹ : ℂ) := by
  have ht := congrArg Matrix.det h
  rw [det_mul, hd, det_one] at ht
  rw [map_inv, Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right ht

theorem inv_mem_blockFibre (ha : A ∈ blockFibre u w) (hb : B ∈ matrixIsometries (axisForm ι))
    (hab : A * B = 1) (hba : B * A = 1) : B ∈ blockFibre u w⁻¹ := by
  obtain ⟨hs,_,hp,hq⟩ := mem_blockFibre_iff.mp ha
  have hs' : signElement u * B = B * signElement u := by
    have hi : IsUnit A := ⟨⟨A,B,hab,hba⟩,rfl⟩
    apply hi.mul_left_cancel
    rw [← mul_assoc, ← hs, mul_assoc, hab, ← mul_assoc, hab, mul_one, one_mul]
  have h : extract u A * extract u B = 1 := by
    apply assemble_injective u
    rw [← assemble_mul, (sign_commute_iff u A).mp hs, (sign_commute_iff u B).mp hs', hab,
      assemble_one]
  exact mem_blockFibre_iff.mpr ⟨hs', hb, det_partner (congrArg Prod.fst h) hp,
    det_partner (congrArg Prod.snd h) hq⟩

end

variable (b : ι → CircleCocycle) (w : RealWeil)

theorem weilAction_mem_axisFibre : weilAction b w ∈ axisFibre ι w :=
  ⟨weilAction_isometry b w, det_weilAction b w⟩

theorem weilAction_mem_blockFibre : weilAction b w ∈ blockFibre u w := by
  rw [← assemble_weilAction b u w, blockFibre]
  apply Set.mem_image_of_mem
  exact ⟨weilAction_mem_axisFibre (fun i : Pos u => b i) w,
    weilAction_mem_axisFibre (fun i : Neg u => b i) w⟩

theorem blockFibre_coset : blockFibre u w =
    (fun A => A * weilAction b w) '' connectedComponentIn (signGroup u) 1 := by
  rw [← blockFibre_one]
  ext A
  constructor
  · intro ha
    refine ⟨A * weilAction b w⁻¹,?_,?_⟩
    · simpa only [mul_inv_cancel] using mul_mem_blockFibre ha (weilAction_mem_blockFibre u b w⁻¹)
    · change A * weilAction b w⁻¹ * weilAction b w = A
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · rintro ⟨A,ha,rfl⟩
    simpa only [one_mul] using mul_mem_blockFibre ha (weilAction_mem_blockFibre u b w)

theorem blockFibre_connected : IsConnected (blockFibre u w) := by
  rw [blockFibre_coset u (fun _ => CircleCocycle.ofCharacter 1)]
  have hm : (1 : PlaneMatrix ι) ∈ signGroup u :=
    ⟨⟨one_mem_matrixIsometries _,det_one⟩,by simp⟩
  exact (isConnected_connectedComponentIn_iff.mpr hm).image _
    (continuous_id.mul continuous_const).continuousOn

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
