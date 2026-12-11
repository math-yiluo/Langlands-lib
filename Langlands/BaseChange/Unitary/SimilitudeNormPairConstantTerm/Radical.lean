import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks

/-! # The Levi projection and the splitting of the upper unitriangular radical

Taking diagonal blocks is a continuous homomorphism from the standard parabolic
similitudes onto the standard Levi, which is the identity on the Levi and whose
kernel is the parabolic radical. Consequently the upper unitriangular similitudes
are the products of their Levi parts and their parabolic-radical parts, and the
multiplication map is a homeomorphism. -/

noncomputable section

set_option autoImplicit false

open Topology

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace StandardLeviShape

variable {n : ℕ} {D : UnramifiedUnitaryDatum.{u, v} n} (P : StandardLeviShape D)

theorem continuous_blockDiag : Continuous P.blockDiag := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun x : D.R => if P.blockOf w i = P.blockOf w j then x w i j else 0
  split_ifs
  · exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply w))
  · exact continuous_const

theorem blockDiag_mem_order {x : D.R} (hx : x ∈ D.order) : P.blockDiag x ∈ D.order := by
  intro w i j
  change (if P.blockOf w i = P.blockOf w j then x w i j else 0) ∈ (D.localData w).Integers
  split_ifs
  · exact hx w i j
  · exact zero_mem _

theorem blockDiag_of_offBlock {x : D.R}
    (hx : ∀ (w : D.W) (i j : Fin n), P.blockOf w i ≠ P.blockOf w j → x w i j = 0) :
    P.blockDiag x = x := by
  funext w i j
  rw [blockDiag_apply]
  by_cases h : P.blockOf w i = P.blockOf w j
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hx w i j h]

theorem blockOf_index (w : D.W) (i : Fin (P.blocks w).length) (a : Fin ((P.blocks w).size i)) :
    P.blockOf w ((P.blocks w).index i a) = i :=
  BlockShape.coordinateBlock_index _ i a

theorem blockDiag_eq_one_iff (x : D.R) :
    P.blockDiag x = 1 ↔ ∀ (w : D.W) (i : Fin (P.blocks w).length)
      (a b : Fin ((P.blocks w).size i)),
        x w ((P.blocks w).index i a) ((P.blocks w).index i b) = if a = b then 1 else 0 := by
  constructor
  · intro h w i a b
    have he := congrFun (congrFun (congrFun h w) ((P.blocks w).index i a))
      ((P.blocks w).index i b)
    rw [blockDiag_apply, P.blockOf_index, P.blockOf_index, ite_eq_left rfl] at he
    rw [he]
    change (1 : Matrix (Fin n) (Fin n) (D.B w)) _ _ = _
    rw [Matrix.one_apply]
    exact if_congr ((P.blocks w).index i).injective.eq_iff rfl rfl
  · intro h
    funext w x y
    obtain ⟨⟨i, a⟩, rfl⟩ := (P.blocks w).indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := (P.blocks w).indexEquiv.surjective y
    change P.blockDiag x w ((P.blocks w).index i a) ((P.blocks w).index j b) =
      (1 : Matrix (Fin n) (Fin n) (D.B w)) ((P.blocks w).index i a) ((P.blocks w).index j b)
    rw [blockDiag_apply, P.blockOf_index, P.blockOf_index, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, h w i a b]
      exact if_congr ((P.blocks w).index i).injective.eq_iff.symm rfl rfl
    · have hne : (P.blocks w).index i a ≠ (P.blocks w).index j b := by
        intro he
        apply hij
        rw [← P.blockOf_index w i a, he, P.blockOf_index]
      rw [ite_eq_right hij, ite_eq_right hne]

end StandardLeviShape

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

/-- Two similitudes agree when their matrices and multipliers agree. -/
theorem G_ext {x y : C.G} (h₁ : (C.matrixUnit x).val = (C.matrixUnit y).val)
    (h₂ : C.multiplier x = C.multiplier y) : x = y :=
  Subtype.ext (Prod.ext (Units.ext h₁) h₂)

theorem matrixUnit_mul_adjoint (g : C.G) :
    (C.matrixUnit g).val * C.adjoint (C.matrixUnit g).val = C.scalarMatrix (C.multiplier g) :=
  (C.adjoint.mem_similitudes_iff g.val).mp g.property

theorem isBlockUpper_of_mem {g : C.G} (hg : g ∈ C.standardParabolic P) :
    P.IsBlockUpper (C.matrixUnit g).val :=
  (C.mem_standardParabolic_iff P g).mp hg

theorem isBlockUpper_inv_of_mem {g : C.G} (hg : g ∈ C.standardParabolic P) :
    P.IsBlockUpper (C.matrixUnit g)⁻¹.val := by
  rw [← map_inv]
  exact C.isBlockUpper_of_mem P (inv_mem hg)

theorem offBlock_of_mem_standardLevi {m : C.G} (hm : m ∈ C.standardLevi P) (w : C.unitary.W)
    (i j : Fin n) (hij : P.blockOf w i ≠ P.blockOf w j) : (C.matrixUnit m).val w i j = 0 :=
  (C.mem_standardLevi_iff_offBlock_eq_zero P m).mp hm w i j hij

theorem standardLevi_le_standardParabolic : C.standardLevi P ≤ C.standardParabolic P := by
  intro m hm
  rw [C.mem_standardParabolic_iff]
  intro w i j h
  exact C.offBlock_of_mem_standardLevi P hm w i j (ne_of_gt h)

theorem blockDiag_of_mem_standardLevi {m : C.G} (hm : m ∈ C.standardLevi P) :
    P.blockDiag (C.matrixUnit m).val = (C.matrixUnit m).val :=
  P.blockDiag_of_offBlock (C.offBlock_of_mem_standardLevi P hm)

/-- The block-diagonal part of a parabolic similitude, as an invertible matrix. -/
def blockDiagUnit (g : C.standardParabolic P) : C.H where
  val := P.blockDiag (C.matrixUnit g.val).val
  inv := P.blockDiag (C.matrixUnit g.val)⁻¹.val
  val_inv := by
    rw [← P.blockDiag_mul (C.isBlockUpper_of_mem P g.property)
      (C.isBlockUpper_inv_of_mem P g.property), Units.mul_inv, P.blockDiag_one]
  inv_val := by
    rw [← P.blockDiag_mul (C.isBlockUpper_inv_of_mem P g.property)
      (C.isBlockUpper_of_mem P g.property), Units.inv_mul, P.blockDiag_one]

theorem blockDiagUnit_mem (g : C.standardParabolic P) :
    ((C.blockDiagUnit P g, C.multiplier g.val) : C.H × Sˣ) ∈ C.adjoint.similitudes := by
  have hg := C.isBlockUpper_of_mem P g.property
  refine (C.adjoint.mem_similitudes_iff _).mpr ?_
  change P.blockDiag (C.matrixUnit g.val).val * C.adjoint (P.blockDiag (C.matrixUnit g.val).val) =
    C.scalarMatrix (C.multiplier g.val)
  rw [← C.blockDiag_adjoint P, ← P.blockDiag_mul hg (C.isBlockUpper_adjoint P hg),
    C.matrixUnit_mul_adjoint, C.blockDiag_scalarMatrix]

theorem blockDiagUnit_mem_standardLevi (g : C.standardParabolic P) :
    (⟨(C.blockDiagUnit P g, C.multiplier g.val), C.blockDiagUnit_mem P g⟩ : C.G) ∈
      C.standardLevi P := by
  rw [C.mem_standardLevi_iff_offBlock_eq_zero]
  intro w i j hij
  change P.blockDiag (C.matrixUnit g.val).val w i j = 0
  rw [StandardLeviShape.blockDiag_apply, ite_eq_right hij]

/-- The Levi component of a parabolic similitude: its diagonal blocks. -/
def parabolicLevi : C.standardParabolic P →* C.standardLevi P where
  toFun g := ⟨⟨(C.blockDiagUnit P g, C.multiplier g.val), C.blockDiagUnit_mem P g⟩,
    C.blockDiagUnit_mem_standardLevi P g⟩
  map_one' := by
    apply Subtype.ext
    apply C.G_ext
    · change P.blockDiag (C.matrixUnit 1).val = (C.matrixUnit 1).val
      rw [map_one, Units.val_one, P.blockDiag_one]
    · exact map_one C.multiplier
  map_mul' g h := by
    apply Subtype.ext
    apply C.G_ext
    · change P.blockDiag (C.matrixUnit (g.val * h.val)).val =
        P.blockDiag (C.matrixUnit g.val).val * P.blockDiag (C.matrixUnit h.val).val
      rw [map_mul, Units.val_mul, P.blockDiag_mul (C.isBlockUpper_of_mem P g.property)
        (C.isBlockUpper_of_mem P h.property)]
    · exact map_mul C.multiplier g.val h.val

theorem matrixUnit_parabolicLevi (g : C.standardParabolic P) :
    (C.matrixUnit (C.parabolicLevi P g).val).val = P.blockDiag (C.matrixUnit g.val).val := rfl

theorem matrixUnit_inv_parabolicLevi (g : C.standardParabolic P) :
    (C.matrixUnit (C.parabolicLevi P g).val)⁻¹.val = P.blockDiag (C.matrixUnit g.val)⁻¹.val := rfl

theorem multiplier_parabolicLevi (g : C.standardParabolic P) :
    C.multiplier (C.parabolicLevi P g).val = C.multiplier g.val := rfl

/-- The Levi projection is the identity on the Levi. -/
theorem parabolicLevi_of_mem_standardLevi (m : C.standardLevi P) :
    C.parabolicLevi P ⟨m.val, C.standardLevi_le_standardParabolic P m.property⟩ = m := by
  apply Subtype.ext
  apply C.G_ext
  · exact C.blockDiag_of_mem_standardLevi P m.property
  · rfl

theorem continuous_parabolicLevi :
    Continuous fun g : C.standardParabolic P => ((C.parabolicLevi P g : C.standardLevi P) : C.G) := by
  have hm : Continuous fun g : C.standardParabolic P => C.matrixUnit g.val :=
    C.continuous_matrixUnit.comp continuous_subtype_val
  have hunit : Continuous fun g : C.standardParabolic P => C.blockDiagUnit P g := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact P.continuous_blockDiag.comp (Units.continuous_val.comp hm)
    · exact P.continuous_blockDiag.comp (Units.continuous_coe_inv.comp hm)
  have hmult : Continuous fun g : C.standardParabolic P => C.multiplier g.val :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (hunit.prodMk hmult).subtype_mk _

section Radical

/-- The coordinate description of the upper unitriangular similitudes. -/
theorem mem_N_iff (g : C.G) :
    g ∈ C.N ↔ (∀ (w : C.unitary.W) (i j : Fin n), j < i → (C.matrixUnit g).val w i j = 0) ∧
      ∀ (w : C.unitary.W) (i : Fin n), (C.matrixUnit g).val w i i = 1 := by
  change (C.linearMatrix g).val.IsUpperTriangular ∧ (∀ i, C.linearMatrix g i i = 1) ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun w i j hij => congrFun (h₁ hij) w, fun w i => congrFun (h₂ i) w⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i j hij => funext fun w => h₁ w i j hij, fun i => funext fun w => h₂ w i⟩

/-- The parabolic radical consists of block upper triangular similitudes with identity
diagonal blocks. -/
theorem mem_parabolicRadical_iff (g : C.G) :
    g ∈ C.parabolicRadical P ↔
      P.IsBlockUpper (C.matrixUnit g).val ∧ P.blockDiag (C.matrixUnit g).val = 1 := by
  have hpar := C.mem_standardParabolic_iff P g
  change (∀ w ∈ Set.univ, MulEquiv.piUnits (C.matrixUnit g) w ∈
    (P.blocks w).parabolic (C.unitary.B w)) ↔ _ at hpar
  change (∀ w ∈ Set.univ, MulEquiv.piUnits (C.matrixUnit g) w ∈
    (P.blocks w).unipotentSubgroup (C.unitary.B w)) ↔ _
  simp only [Set.mem_univ, true_implies] at hpar ⊢
  simp only [BlockShape.mem_unipotentSubgroup_iff, forall_and]
  rw [hpar, P.blockDiag_eq_one_iff]
  rfl

theorem N_le_standardParabolic : C.N ≤ C.standardParabolic P := by
  intro g hg
  rw [C.mem_standardParabolic_iff]
  intro w i j h
  exact ((C.mem_N_iff g).mp hg).1 w i j ((P.blocks w).lt_of_coordinateBlock_lt h)

theorem parabolicRadical_le_N : C.parabolicRadical P ≤ C.N := by
  intro g hg
  obtain ⟨hup, hdiag⟩ := (C.mem_parabolicRadical_iff P g).mp hg
  have hentry (w : C.unitary.W) (i j : Fin n) (h : P.blockOf w i = P.blockOf w j) :
      (C.matrixUnit g).val w i j = (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j := by
    have he := congrFun (congrFun (congrFun hdiag w) i) j
    rwa [StandardLeviShape.blockDiag_apply, ite_eq_left h] at he
  rw [C.mem_N_iff]
  refine ⟨fun w i j hij => ?_, fun w i => ?_⟩
  · by_cases h : P.blockOf w i = P.blockOf w j
    · rw [hentry w i j h, Matrix.one_apply_ne (ne_of_gt hij)]
    · exact hup w i j (lt_of_le_of_ne ((P.blocks w).coordinateBlock_mono hij.le) (Ne.symm h))
  · rw [hentry w i i rfl, Matrix.one_apply_eq]

theorem parabolicLevi_mem_N (g : C.standardParabolic P) (hg : g.val ∈ C.N) :
    (C.parabolicLevi P g).val ∈ C.N := by
  obtain ⟨h₁, h₂⟩ := (C.mem_N_iff g.val).mp hg
  rw [C.mem_N_iff, C.matrixUnit_parabolicLevi]
  refine ⟨fun w i j hij => ?_, fun w i => ?_⟩
  · rw [StandardLeviShape.blockDiag_apply]
    split_ifs
    · exact h₁ w i j hij
    · rfl
  · rw [StandardLeviShape.blockDiag_apply, ite_eq_left rfl, h₂ w i]

theorem leviBorelRadical_le_N : C.leviBorelRadical P ≤ C.N := inf_le_left

theorem leviBorelRadical_le_standardLevi : C.leviBorelRadical P ≤ C.standardLevi P :=
  inf_le_right

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem parabolicLevi_eq_one_iff (g : C.standardParabolic P) :
    C.parabolicLevi P g = 1 ↔ P.blockDiag (C.matrixUnit g.val).val = 1 := by
  constructor
  · intro h
    rw [← C.matrixUnit_parabolicLevi, h]
    rfl
  · intro h
    apply Subtype.ext
    apply C.matrixUnit_injective
    apply Units.ext
    rw [C.matrixUnit_parabolicLevi, h]
    rfl

/-- The parabolic radical is the kernel of the Levi projection. -/
theorem mem_parabolicRadical_iff_parabolicLevi (g : C.G) :
    g ∈ C.parabolicRadical P ↔
      ∃ hg : g ∈ C.standardParabolic P, C.parabolicLevi P ⟨g, hg⟩ = 1 := by
  rw [C.mem_parabolicRadical_iff]
  constructor
  · rintro ⟨hup, hdiag⟩
    exact ⟨(C.mem_standardParabolic_iff P g).mpr hup, (C.parabolicLevi_eq_one_iff P _).mpr hdiag⟩
  · rintro ⟨hg, h⟩
    exact ⟨C.isBlockUpper_of_mem P hg, (C.parabolicLevi_eq_one_iff P _).mp h⟩

theorem parabolicRadical_le_standardParabolic :
    C.parabolicRadical P ≤ C.standardParabolic P := fun _ hg =>
  ((C.mem_parabolicRadical_iff_parabolicLevi P _).mp hg).1

theorem parabolicLevi_of_mem_parabolicRadical {g : C.G} (hg : g ∈ C.parabolicRadical P) :
    C.parabolicLevi P ⟨g, C.parabolicRadical_le_standardParabolic P hg⟩ = 1 :=
  ((C.mem_parabolicRadical_iff_parabolicLevi P g).mp hg).2

/-- The Levi projection of a product of a Levi element and a radical element. -/
theorem parabolicLevi_mul_radical {m g : C.G} (hm : m ∈ C.standardLevi P)
    (hg : g ∈ C.parabolicRadical P) :
    C.parabolicLevi P ⟨m * g, (C.standardParabolic P).mul_mem
      (C.standardLevi_le_standardParabolic P hm)
      (C.parabolicRadical_le_standardParabolic P hg)⟩ = ⟨m, hm⟩ := by
  have he : (⟨m * g, (C.standardParabolic P).mul_mem
      (C.standardLevi_le_standardParabolic P hm)
      (C.parabolicRadical_le_standardParabolic P hg)⟩ : C.standardParabolic P) =
      ⟨m, C.standardLevi_le_standardParabolic P hm⟩ *
        ⟨g, C.parabolicRadical_le_standardParabolic P hg⟩ := rfl
  rw [he, map_mul, C.parabolicLevi_of_mem_parabolicRadical P hg, mul_one]
  exact C.parabolicLevi_of_mem_standardLevi P ⟨m, hm⟩

/-- The Levi part of an upper unitriangular similitude. -/
def radicalLeviPart (x : C.N) : C.leviBorelRadical P :=
  ⟨(C.parabolicLevi P ⟨x.val, C.N_le_standardParabolic P x.property⟩).val,
    C.parabolicLevi_mem_N P _ x.property, (C.parabolicLevi P _).property⟩

theorem radicalLeviPart_inv_mul_mem (x : C.N) :
    ((C.radicalLeviPart P x).val)⁻¹ * x.val ∈ C.parabolicRadical P := by
  rw [C.mem_parabolicRadical_iff_parabolicLevi]
  have hl : (C.radicalLeviPart P x).val ∈ C.standardParabolic P :=
    C.standardLevi_le_standardParabolic P (C.radicalLeviPart P x).property.2
  have hx : x.val ∈ C.standardParabolic P := C.N_le_standardParabolic P x.property
  refine ⟨(C.standardParabolic P).mul_mem (inv_mem hl) hx, ?_⟩
  have he : (⟨((C.radicalLeviPart P x).val)⁻¹ * x.val,
      (C.standardParabolic P).mul_mem (inv_mem hl) hx⟩ : C.standardParabolic P) =
      (⟨(C.radicalLeviPart P x).val, hl⟩)⁻¹ * ⟨x.val, hx⟩ := rfl
  rw [he, map_mul, map_inv]
  have hidem : C.parabolicLevi P ⟨(C.radicalLeviPart P x).val, hl⟩ =
      C.parabolicLevi P ⟨x.val, hx⟩ :=
    C.parabolicLevi_of_mem_standardLevi P ⟨_, (C.radicalLeviPart P x).property.2⟩
  rw [hidem, inv_mul_cancel]

/-- Multiplication identifies the product of the Levi Borel radical and the parabolic
radical with the upper unitriangular similitudes. -/
def radicalEquiv : C.leviBorelRadical P × C.parabolicRadical P ≃ₜ C.N where
  toFun p := ⟨p.1.val * p.2.val,
    C.N.mul_mem (C.leviBorelRadical_le_N P p.1.property)
      (C.parabolicRadical_le_N P p.2.property)⟩
  invFun x := (C.radicalLeviPart P x, ⟨_, C.radicalLeviPart_inv_mul_mem P x⟩)
  left_inv p := by
    have h := C.parabolicLevi_mul_radical P (C.leviBorelRadical_le_standardLevi P p.1.property)
      p.2.property
    have h₁ : C.radicalLeviPart P ⟨p.1.val * p.2.val,
        C.N.mul_mem (C.leviBorelRadical_le_N P p.1.property)
          (C.parabolicRadical_le_N P p.2.property)⟩ = p.1 :=
      Subtype.ext (congrArg (fun m : C.standardLevi P => m.val) h)
    refine Prod.ext h₁ (Subtype.ext ?_)
    change ((C.radicalLeviPart P _).val)⁻¹ * (p.1.val * p.2.val) = p.2.val
    rw [h₁, inv_mul_cancel_left]
  right_inv x := Subtype.ext (mul_inv_cancel_left _ _)
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hl : Continuous fun x : C.N => (C.radicalLeviPart P x).val :=
      (C.continuous_parabolicLevi P).comp
        (continuous_subtype_val.subtype_mk (fun x : C.N => C.N_le_standardParabolic P x.property))
    refine (hl.subtype_mk _).prodMk ?_
    exact (hl.inv.mul continuous_subtype_val).subtype_mk _

theorem radicalEquiv_apply (p : C.leviBorelRadical P × C.parabolicRadical P) :
    (C.radicalEquiv P p).val = p.1.val * p.2.val := rfl

end Radical

end SimilitudeModel

end Langlands.BaseChange.Unitary
