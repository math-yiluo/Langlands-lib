import Langlands.BaseChange.Unitary.SimilitudeIwasawa
import Langlands.Analysis.Local.ModularCharacterRegularityProof
import Langlands.LocalField.RingEquivTransport
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # The modular character of an unramified unitary similitude group -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Topology Langlands.Shimura
open Langlands.GeneralLinear
open scoped NNReal

namespace Langlands.BaseChange.Unitary

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- The modular character is trivial on central elements: right translation by a central
element is a left translation. -/
theorem modularCharacter_eq_one_of_forall_commute {z : G} (hz : ∀ h : G, h * z = z * h) :
    modularCharacter z = 1 := by
  borelize G
  change modularCharacterFun z = 1
  rw [modularCharacterFun_eq_haarScalarFactor (haar : Measure G) z]
  have hf : (fun x : G => x * z) = (fun x => z * x) := funext hz
  have hmap : map (fun x : G => x * z) (haar : Measure G) = haar := by
    rw [hf]
    exact (map_mul_left_eq_self (haar : Measure G) z)
  simp only [hmap, haarScalarFactor_self]

/-- The modular character, a homomorphism to a commutative monoid, is invariant under
conjugation. -/
theorem modularCharacter_conj (a x : G) :
    modularCharacter (a * x * a⁻¹) = modularCharacter x := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

end General

/-- A sequence of units converges when the values and the inverses converge. -/
theorem tendsto_units_of_tendsto {M : Type*} [Monoid M] [TopologicalSpace M] {α : Type*}
    {l : Filter α} {f : α → Mˣ} {a : Mˣ} (h₁ : Tendsto (fun m => (f m : M)) l (𝓝 (a : M)))
    (h₂ : Tendsto (fun m => (((f m)⁻¹ : Mˣ) : M)) l (𝓝 (((a⁻¹ : Mˣ) : M)))) :
    Tendsto f l (𝓝 a) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  exact h₁.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h₂)

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-! ### Entrywise conjugation -/

/-- Entrywise conjugation of the matrix coordinates, `A ↦ (c_w (A_{w̄,ij}))_w`. -/
abbrev conjugationMatrix : C.unitary.R →+* C.unitary.R :=
  C.unitary.mapCoefficients C.unitary C.unitary.coefficientConjugation.toRingHom

theorem conjugationMatrix_apply (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.conjugationMatrix A w i j = C.unitary.c w (A (C.unitary.bar w) i j) := rfl

theorem conjugation_scalar (s : S) :
    C.unitary.coefficientConjugation (C.scalar s) = C.scalar s :=
  (C.fixedCoefficients (C.scalar s)).mpr ⟨s, rfl⟩

theorem c_scalar (s : S) (w : C.unitary.W) :
    C.unitary.c w (C.scalar s (C.unitary.bar w)) = C.scalar s w :=
  congrFun (C.conjugation_scalar s) w

/-- Entrywise conjugation, as an endomorphism of the similitude group. It keeps the
multiplier. -/
def conjugationHom : C.G →* C.G :=
  C.map C C.unitary.coefficientConjugation.toRingHom (RingHom.id S) (fun _ => rfl)
    (fun s => C.conjugation_scalar s)

theorem conjugationHom_val (g : C.G) :
    (C.conjugationHom g).val =
      (Units.map C.conjugationMatrix.toMonoidHom g.val.1, Units.map (RingHom.id S).toMonoidHom g.val.2) :=
  rfl

theorem conjugationHom_conjugationHom (g : C.G) : C.conjugationHom (C.conjugationHom g) = g := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext w i j
    exact C.unitary.c_involutive (fun v => (g.val.1 : C.unitary.R) v i j) w
  · rfl

theorem continuous_conjugationMatrix : Continuous C.conjugationMatrix := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  exact (C.unitary.continuous_c w).comp
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (C.unitary.bar w))))

theorem continuous_conjugationHom : Continuous C.conjugationHom := by
  refine continuous_induced_rng.mpr ?_
  have he : (Subtype.val ∘ C.conjugationHom) = fun g : C.G =>
      (Units.map C.conjugationMatrix.toMonoidHom g.val.1,
        Units.map (RingHom.id S).toMonoidHom g.val.2) :=
    funext C.conjugationHom_val
  rw [he]
  refine Continuous.prodMk ?_ ?_
  · exact (Units.continuous_map (f := C.conjugationMatrix.toMonoidHom)
      C.continuous_conjugationMatrix).comp (continuous_fst.comp continuous_subtype_val)
  · exact (Units.continuous_map (f := (RingHom.id S).toMonoidHom) continuous_id).comp
      (continuous_snd.comp continuous_subtype_val)

/-- Entrywise conjugation as a continuous automorphism of the similitude group. -/
def conjugationEquiv : C.G ≃ₜ* C.G where
  toFun := C.conjugationHom
  invFun := C.conjugationHom
  left_inv := C.conjugationHom_conjugationHom
  right_inv := C.conjugationHom_conjugationHom
  map_mul' := C.conjugationHom.map_mul
  continuous_toFun := C.continuous_conjugationHom
  continuous_invFun := C.continuous_conjugationHom

/-! ### The antidiagonal Weyl element -/

/-- The antidiagonal form matrix, as a unit of the matrix product. -/
def antidiagonalUnit : C.H := MulEquiv.piUnits.symm C.unitary.form

theorem antidiagonalUnit_apply (w : C.unitary.W) (i j : Fin n) :
    (C.antidiagonalUnit : C.unitary.R) w i j = if i.rev = j then 1 else 0 :=
  C.standardForm w i j

theorem adjoint_antidiagonalUnit :
    C.adjoint (C.antidiagonalUnit : C.unitary.R) = C.antidiagonalUnit := by
  funext w i j
  rw [C.adjoint_entry, C.antidiagonalUnit_apply, C.antidiagonalUnit_apply, Fin.rev_rev]
  by_cases h : i.rev = j
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h, map_zero]

theorem antidiagonalUnit_mul_self :
    (C.antidiagonalUnit : C.unitary.R) * C.antidiagonalUnit = 1 := by
  funext w
  ext i j
  rw [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single i.rev]
  · rw [C.antidiagonalUnit_apply, C.antidiagonalUnit_apply, ite_eq_left rfl, one_mul, Fin.rev_rev,
      Pi.one_apply, Matrix.one_apply]
  · intro k hk
    rw [C.antidiagonalUnit_apply, ite_eq_right (Ne.symm hk), zero_mul]

/-- The antidiagonal matrix is a similitude of multiplier one; it represents the longest Weyl
element. -/
def weylElement : C.G :=
  ⟨(C.antidiagonalUnit, 1), by
    rw [AlgebraInvolution.mem_similitudes_iff]
    change (C.antidiagonalUnit : C.unitary.R) * C.adjoint (C.antidiagonalUnit : C.unitary.R) =
      algebraMap S C.unitary.R ((1 : Sˣ) : S)
    rw [C.adjoint_antidiagonalUnit, C.antidiagonalUnit_mul_self, Units.val_one, map_one]⟩

/-- On componentwise diagonal matrices the adjoint is conjugation by the antidiagonal matrix
of the entrywise conjugate. -/
theorem adjoint_eq_of_isDiag {A : C.unitary.R} (hA : ∀ w, (A w).IsDiag) :
    C.adjoint A = (C.antidiagonalUnit : C.unitary.R) * C.conjugationMatrix A *
      ((C.antidiagonalUnit⁻¹ : C.H) : C.unitary.R) := by
  funext w
  change (C.unitary.form w).val * C.unitary.conjugateTranspose A w * ((C.unitary.form w)⁻¹).val =
    (C.unitary.form w).val * C.conjugationMatrix A w * ((C.unitary.form w)⁻¹).val
  congr 2
  ext i j
  rw [C.unitary.conjugateTranspose_apply, C.conjugationMatrix_apply]
  by_cases h : i = j
  · subst h
    rfl
  · rw [hA _ (Ne.symm h), hA _ h]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-! ### The modular character on the compact, central, torus and unipotent parts -/

theorem modularCharacter_eq_one_of_mem_K {k : C.G} (hk : k ∈ C.K.subgroup) :
    modularCharacter k = 1 :=
  Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen C.K.openSubgroup C.K.isCompact hk

/-- The modular character is invariant under entrywise conjugation. -/
theorem modularCharacter_conjugationHom (g : C.G) :
    modularCharacter (C.conjugationHom g) = modularCharacter g :=
  Langlands.Aubert.General.modularCharacter_continuousMulEquiv C.conjugationEquiv g

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- For a diagonal similitude `t`, the product `t · w₀ t̄ w₀⁻¹` is the scalar matrix of the
multiplier of `t`. -/
theorem matrixUnit_mul_weyl_conj {t : C.G} (ht : t ∈ C.T) :
    C.matrixUnit (t * (C.weylElement * C.conjugationHom t * C.weylElement⁻¹)) =
      AlgebraInvolution.scalarUnits (C.multiplier t) := by
  have hdiag : ∀ w, ((C.matrixUnit t : C.unitary.R) w).IsDiag := fun w =>
    (C.mem_T_iff_toPi t).mp ht w
  have hsim := (C.adjoint.mem_similitudes_iff t.val).mp t.property
  apply Units.ext
  rw [map_mul, map_mul, map_mul, map_inv]
  change (C.matrixUnit t : C.unitary.R) *
      ((C.antidiagonalUnit : C.unitary.R) * C.conjugationMatrix (C.matrixUnit t) *
        ((C.antidiagonalUnit⁻¹ : C.H) : C.unitary.R)) = algebraMap S C.unitary.R (C.multiplier t)
  rw [← C.adjoint_eq_of_isDiag hdiag]
  exact hsim

theorem modularCharacter_eq_one_of_mem_T {t : C.G} (ht : t ∈ C.T) : modularCharacter t = 1 := by
  have hcm := C.matrixUnit_mul_weyl_conj ht
  generalize hcdef : t * (C.weylElement * C.conjugationHom t * C.weylElement⁻¹) = c at hcm
  have hcentral : ∀ h : C.G, h * c = c * h := by
    intro h
    apply C.matrixUnit_injective
    rw [map_mul, map_mul, hcm]
    exact (AlgebraInvolution.scalarUnits_commute (C.multiplier t) (C.matrixUnit h)).symm
  have h1 : modularCharacter c = 1 := modularCharacter_eq_one_of_forall_commute hcentral
  rw [← hcdef, map_mul, modularCharacter_conj, C.modularCharacter_conjugationHom] at h1
  have h2 : modularCharacter t ^ 2 = 1 := by rw [sq]; exact h1
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp h2

/-! ### Contraction of the unipotent radical -/

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The diagonal matrix `diag(y^{n-1}, …, y, 1)` of a scalar `y`. -/
def contractionMatrix : S →* C.unitary.R where
  toFun y w := Matrix.diagonal fun i => C.scalar y w ^ (i.rev : ℕ)
  map_one' := by
    funext w
    simp
  map_mul' x y := by
    funext w
    simp [Matrix.diagonal_mul_diagonal, mul_pow]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem contraction_mem (y : Sˣ) :
    (Units.map C.contractionMatrix y, y ^ (n - 1)) ∈ C.adjoint.similitudes := by
  rw [AlgebraInvolution.mem_similitudes_iff]
  funext w
  ext i j
  change (Matrix.diagonal (fun k : Fin n => C.scalar (y : S) w ^ (k.rev : ℕ)) *
      C.adjoint (C.contractionMatrix (y : S)) w) i j = C.scalarMatrix ((y ^ (n - 1) : Sˣ) : S) w i j
  rw [Matrix.diagonal_mul, C.adjoint_entry, C.scalarMatrix_apply]
  change C.scalar (y : S) w ^ (i.rev : ℕ) * C.unitary.c w
      (Matrix.diagonal (fun k : Fin n => C.scalar (y : S) (C.unitary.bar w) ^ (k.rev : ℕ)) j.rev i.rev) = _
  rw [Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, map_pow, Fin.rev_rev, C.c_scalar, ← pow_add, Units.val_pow_eq_pow_val,
      map_pow, Pi.pow_apply]
    congr 1
    have := i.isLt
    rw [Fin.val_rev]
    omega
  · rw [ite_eq_right (fun h' => h (Fin.rev_injective h').symm), ite_eq_right h, map_zero, mul_zero]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The diagonal similitudes `diag(y^{n-1}, …, y, 1)` of multiplier `y^{n-1}`. -/
def contraction : Sˣ →* C.G where
  toFun y := ⟨(Units.map C.contractionMatrix y, y ^ (n - 1)), C.contraction_mem y⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (one_pow _))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul _ x y) (mul_pow x y _))

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem contraction_conj_entry (y : Sˣ) (v : C.G) (w : C.unitary.W) (i j : Fin n) :
    (C.toPi (C.contraction y * v * (C.contraction y)⁻¹) w).val i j =
      C.scalar (y : S) w ^ (i.rev : ℕ) * (C.toPi v w).val i j *
        C.scalar ((y⁻¹ : Sˣ) : S) w ^ (j.rev : ℕ) := by
  rw [← map_inv C.contraction, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, Units.val_mul,
    Units.val_mul]
  change (Matrix.diagonal (fun k : Fin n => C.scalar (y : S) w ^ (k.rev : ℕ)) * (C.toPi v w).val *
    Matrix.diagonal (fun k : Fin n => C.scalar ((y⁻¹ : Sˣ) : S) w ^ (k.rev : ℕ))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem tendsto_contraction_conj_val {s : Sˣ}
    (hs : Tendsto (fun m : ℕ => C.scalar (s : S) ^ m) atTop (𝓝 0)) {v : C.G} (hv : v ∈ C.N)
    (w : C.unitary.W) :
    Tendsto (fun m : ℕ =>
      (C.toPi (C.contraction (s ^ m) * v * (C.contraction (s ^ m))⁻¹) w).val) atTop (𝓝 1) := by
  have hvw : C.toPi v w ∈ upperUnipotent n (C.unitary.B w) :=
    (Subgroup.mem_pi _).mp ((C.mem_N_iff_toPi_mem_piUpper v).mp hv) w trivial
  rw [mem_upperUnipotent_iff] at hvw
  have hsw : Tendsto (fun m : ℕ => C.scalar (s : S) w ^ m) atTop (𝓝 0) := by
    have h := tendsto_pi_nhds.mp hs w
    simpa only [Pi.pow_apply, Pi.zero_apply] using h
  have hp (m : ℕ) : C.scalar ((s ^ m : Sˣ) : S) w = C.scalar (s : S) w ^ m := by
    rw [Units.val_pow_eq_pow_val, map_pow, Pi.pow_apply]
  have hpq (m : ℕ) (k : ℕ) : C.scalar ((s ^ m : Sˣ) : S) w ^ k *
      C.scalar (((s ^ m)⁻¹ : Sˣ) : S) w ^ k = 1 := by
    rw [← mul_pow, ← Pi.mul_apply, ← map_mul, Units.mul_inv, map_one, Pi.one_apply, one_pow]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [C.contraction_conj_entry]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have he (m : ℕ) : C.scalar ((s ^ m : Sˣ) : S) w ^ (i.rev : ℕ) * (C.toPi v w).val i j *
        C.scalar (((s ^ m)⁻¹ : Sˣ) : S) w ^ (j.rev : ℕ) =
          (C.scalar (s : S) w ^ m) ^ ((j : ℕ) - i) * (C.toPi v w).val i j := by
      have hrev : (i.rev : ℕ) = ((j : ℕ) - i) + j.rev := by
        rw [Fin.val_rev, Fin.val_rev]
        have := j.isLt
        have : (i : ℕ) < j := hij
        omega
      rw [hrev, pow_add, ← hp m]
      calc
        C.scalar ((s ^ m : Sˣ) : S) w ^ ((j : ℕ) - i) * C.scalar ((s ^ m : Sˣ) : S) w ^ (j.rev : ℕ) *
            (C.toPi v w).val i j * C.scalar (((s ^ m)⁻¹ : Sˣ) : S) w ^ (j.rev : ℕ)
            = C.scalar ((s ^ m : Sˣ) : S) w ^ ((j : ℕ) - i) * (C.toPi v w).val i j *
              (C.scalar ((s ^ m : Sˣ) : S) w ^ (j.rev : ℕ) *
                C.scalar (((s ^ m)⁻¹ : Sˣ) : S) w ^ (j.rev : ℕ)) := by ring
        _ = _ := by rw [hpq, mul_one]
    simp only [he]
    have hne : (j : ℕ) - i ≠ 0 := by
      have : (i : ℕ) < j := hij
      omega
    have hlim := ((hsw.pow ((j : ℕ) - i)).mul_const ((C.toPi v w).val i j))
    rw [zero_pow hne, zero_mul] at hlim
    rwa [Matrix.one_apply_ne hij.ne]
  · have he (m : ℕ) : C.scalar ((s ^ m : Sˣ) : S) w ^ (i.rev : ℕ) * (C.toPi v w).val i i *
        C.scalar (((s ^ m)⁻¹ : Sˣ) : S) w ^ (i.rev : ℕ) = 1 := by
      rw [show (C.toPi v w).val i i = 1 from hvw.2 i, mul_one, hpq]
    simp only [he, Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · have he (m : ℕ) : C.scalar ((s ^ m : Sˣ) : S) w ^ (i.rev : ℕ) * (C.toPi v w).val i j *
        C.scalar (((s ^ m)⁻¹ : Sˣ) : S) w ^ (j.rev : ℕ) = 0 := by
      rw [show (C.toPi v w).val i j = 0 from hvw.1 i j hij, mul_zero, zero_mul]
    simp only [he, Matrix.one_apply_ne hij.ne']
    exact tendsto_const_nhds

theorem tendsto_contraction_conj {s : Sˣ}
    (hs : Tendsto (fun m : ℕ => C.scalar (s : S) ^ m) atTop (𝓝 0)) {v : C.G} (hv : v ∈ C.N) :
    Tendsto (fun m : ℕ => C.contraction (s ^ m) * v * (C.contraction (s ^ m))⁻¹) atTop
      (𝓝 1) := by
  rw [C.isClosedEmbedding_toPi.isInducing.tendsto_nhds_iff, map_one]
  refine tendsto_pi_nhds.mpr fun w => ?_
  refine tendsto_units_of_tendsto ?_ ?_
  · exact C.tendsto_contraction_conj_val hs hv w
  · have h := C.tendsto_contraction_conj_val hs (inv_mem hv) w
    simp only [Pi.one_apply, inv_one, Units.val_one]
    refine h.congr fun m => ?_
    have e : C.contraction (s ^ m) * v⁻¹ * (C.contraction (s ^ m))⁻¹ =
        (C.contraction (s ^ m) * v * (C.contraction (s ^ m))⁻¹)⁻¹ := by group
    rw [e, map_inv, Pi.inv_apply]
    rfl

theorem modularCharacter_eq_one_of_mem_N {s : Sˣ}
    (hs : Tendsto (fun m : ℕ => C.scalar (s : S) ^ m) atTop (𝓝 0)) {v : C.G} (hv : v ∈ C.N) :
    modularCharacter v = 1 := by
  have hK : ∀ᶠ m : ℕ in atTop, C.contraction (s ^ m) * v * (C.contraction (s ^ m))⁻¹ ∈
      (C.K.openSubgroup : Set C.G) :=
    (C.tendsto_contraction_conj hs hv).eventually_mem
      (C.K.openSubgroup.isOpen.mem_nhds C.K.openSubgroup.one_mem)
  obtain ⟨m, hm⟩ := hK.exists
  rw [← modularCharacter_conj (C.contraction (s ^ m)) v]
  exact Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen C.K.openSubgroup C.K.isCompact hm

/-! ### Unimodularity -/

/-- The modular character of the similitude group is trivial, provided the multiplier ring has
a unit whose scalar powers tend to zero. -/
theorem modularCharacter_eq_one_of_scalar_tendsto_zero {s : Sˣ}
    (hs : Tendsto (fun m : ℕ => C.scalar (s : S) ^ m) atTop (𝓝 0)) (g : C.G) :
    modularCharacter g = 1 := by
  obtain ⟨k, hk, hgk⟩ := C.exists_mul_mem_B g
  obtain ⟨t, u, htu⟩ := (C.mem_B_iff _).mp hgk
  have h : modularCharacter (g * k) = 1 := by
    rw [← htu, map_mul, C.modularCharacter_eq_one_of_mem_T t.property,
      C.modularCharacter_eq_one_of_mem_N hs u.property, one_mul]
  rwa [map_mul, C.modularCharacter_eq_one_of_mem_K hk, mul_one] at h

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- The volume-one Haar measure of the similitude group is right invariant. -/
theorem normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero {s : Sˣ}
    (hs : Tendsto (fun m : ℕ => C.scalar (s : S) ^ m) atTop (𝓝 0)) :
    C.normalizedHaar.IsMulRightInvariant := by
  have : C.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar
    infer_instance
  have : C.normalizedHaar.Regular := by
    unfold SimilitudeModel.normalizedHaar
    infer_instance
  constructor
  intro g
  have : (C.normalizedHaar.map (· * g)).Regular := Regular.map (Homeomorph.mulRight g)
  rw [isMulLeftInvariant_eq_smul_of_regular (C.normalizedHaar.map (· * g)) C.normalizedHaar,
    ← modularCharacterFun_eq_haarScalarFactor C.normalizedHaar g,
    show modularCharacterFun g = 1 from C.modularCharacter_eq_one_of_scalar_tendsto_zero hs g, one_smul]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- A unit of `F` of valuation less than one has scalar powers tending to zero in the base
coefficient algebra. -/
theorem exists_tendsto_base_scalar_pow :
    ∃ s : Fˣ, Tendsto (fun m : ℕ => D.base.scalar (s : F) ^ m) atTop (𝓝 0) := by
  obtain ⟨x, hx, hx1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation F)
  refine ⟨Units.mk0 x hx, ?_⟩
  have h := (Langlands.LocalField.valuation_lt_one_iff_tendsto_pow x).mp hx1
  have hc := (D.base.scalar_closedEmbedding.continuous.tendsto 0).comp h
  simpa [Function.comp_def, map_pow] using hc

/-- Its image in the cyclic algebra has scalar powers tending to zero in the extended
coefficient algebra. -/
theorem exists_tendsto_upper_scalar_pow :
    ∃ s : D.extension.Lˣ,
      Tendsto (fun m : ℕ => D.upper.scalar (s : D.extension.L) ^ m) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := D.exists_tendsto_base_scalar_pow
  refine ⟨Units.map (algebraMap F D.extension.L).toMonoidHom s, ?_⟩
  have hc := (D.coefficientExtend_closed.continuous.tendsto 0).comp hs
  rw [map_zero] at hc
  refine hc.congr fun m => ?_
  simp only [Function.comp_apply, map_pow, Units.coe_map, D.coefficientExtend_scalar]
  rfl

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
