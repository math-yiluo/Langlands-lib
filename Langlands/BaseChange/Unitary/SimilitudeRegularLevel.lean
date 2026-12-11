import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Group.GL.LeviCongruenceSubgroup
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Jacquet.ElementaryTrace
import Langlands.Representation.Jacquet.ContractingDoubleCoset

/-! # Regular elementary levels for unitary similitude groups -/

noncomputable section

set_option autoImplicit false

open Topology
open Langlands.Shimura (CompactOpenLevel)
open Langlands.Conductor

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear (BlockShape)

variable {S : Type*} [CommRing S] [TopologicalSpace S] {r : ℕ} (C : SimilitudeModel S (r + 1))

/-- The matrix of a similitude in one coefficient factor. -/
def component (w : C.unitary.W) : C.G →* GeneralLinear (r + 1) (C.unitary.B w) :=
  (Pi.evalMonoidHom (fun w => (Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w))ˣ) w).comp
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

@[simp] theorem component_apply (g : C.G) (w : C.unitary.W) (i j : Fin (r + 1)) :
    C.component w g i j = (C.matrixUnit g).val w i j := rfl

theorem component_inv_apply (g : C.G) (w : C.unitary.W) (i j : Fin (r + 1)) :
    (C.component w g)⁻¹ i j = ((C.matrixUnit g)⁻¹).val w i j := rfl

/-- The principal congruence level `a` in every coefficient factor. -/
def principalLevel (a : ℕ) : Subgroup C.G :=
  ⨅ w, (principalLevelSubgroup (C.unitary.B w) r a).comap (C.component w)

theorem mem_principalLevel_iff (a : ℕ) (g : C.G) :
    g ∈ C.principalLevel a ↔ ∀ w, C.component w g ∈ principalLevelSubgroup (C.unitary.B w) r a := by
  simp [principalLevel, Subgroup.mem_iInf]

/-- Integral similitudes whose reduction is diagonal in every coefficient factor. -/
def regularLevel : Subgroup C.G :=
  ⨅ w, ((BlockShape.singletons (r + 1)).leviCongruenceSubgroup (C.unitary.B w)).comap
    (C.component w)

theorem mem_regularLevel_iff (g : C.G) :
    g ∈ C.regularLevel ↔ ∀ w, C.component w g ∈
      (BlockShape.singletons (r + 1)).leviCongruenceSubgroup (C.unitary.B w) := by
  simp [regularLevel, Subgroup.mem_iInf]

theorem principalLevel_antitone : Antitone C.principalLevel := fun _ _ h g hg =>
  (C.mem_principalLevel_iff _ g).mpr fun w =>
    principalLevelSubgroup_antitone _ r h ((C.mem_principalLevel_iff _ g).mp hg w)

theorem principalLevel_one_le_regularLevel : C.principalLevel 1 ≤ C.regularLevel := fun g hg =>
  (C.mem_regularLevel_iff g).mpr fun w =>
    (BlockShape.singletons (r + 1)).principalLevel_le_leviCongruenceSubgroup _
      ((C.mem_principalLevel_iff 1 g).mp hg w)

theorem regularLevel_le_principalLevel_zero : C.regularLevel ≤ C.principalLevel 0 := fun g hg =>
  (C.mem_principalLevel_iff 0 g).mpr fun w =>
    (BlockShape.singletons (r + 1)).leviCongruenceSubgroup_le_integral _
      ((C.mem_regularLevel_iff g).mp hg w)

section Topological

variable [IsTopologicalRing S] [T2Space S]

theorem mem_K_iff_mem_principalLevel_zero (g : C.G) : g ∈ C.K.subgroup ↔ g ∈ C.principalLevel 0 := by
  rw [C.mem_principalLevel_iff]
  simp only [principalLevelSubgroup_zero, mem_integralSubgroup]
  change C.matrixUnit g ∈ C.unitary.order.toSubmonoid.units ↔ _
  rw [Submonoid.mem_units_iff]
  change (∀ w i j, (C.matrixUnit g).val w i j ∈ (C.unitary.localData w).Integers) ∧
      (∀ w i j, ((C.matrixUnit g)⁻¹).val w i j ∈ (C.unitary.localData w).Integers) ↔ _
  rw [← forall_and]
  rfl

theorem K_subgroup_eq : C.K.subgroup = C.principalLevel 0 := by
  ext g
  exact C.mem_K_iff_mem_principalLevel_zero g

end Topological

section GLFactors

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The opposite radical of the singleton shape is the lower unipotent group. -/
theorem singletons_opposite_eq_lowerUnipotent :
    (BlockShape.singletons m).oppositeUnipotentSubgroup R = GeneralLinear.lowerUnipotent m R := by
  ext g
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff, BlockShape.mem_oppositeParabolic_iff,
    GeneralLinear.mem_lowerUnipotent_iff]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hg := h i j 0 0 hij
      rwa [BlockShape.singletons_index, BlockShape.singletons_index] at hg
    · have hg := hd i 0 0
      rwa [BlockShape.singletons_index, ite_eq_left rfl] at hg
  · rintro ⟨h, hd⟩
    refine ⟨fun i j a b hij => ?_, fun i a b => ?_⟩
    · rw [BlockShape.singletons_index, BlockShape.singletons_index]
      exact h i j hij
    · obtain rfl : a = b := Subsingleton.elim a b
      rw [BlockShape.singletons_index, ite_eq_left rfl]
      exact hd i

/-- The Levi subgroup of the singleton shape consists of the diagonal matrices. -/
theorem mem_singletonsLevi_iff (g : GeneralLinear m R) :
    g ∈ (BlockShape.singletons m).leviSubgroup R ↔
      Matrix.IsDiag (g : Matrix (Fin m) (Fin m) R) := by
  constructor
  · rintro ⟨d, rfl⟩
    intro i j hij
    have h := (BlockShape.singletons m).leviEmbedding_apply_ne R d (i := i) (j := j) 0 0 hij
    rwa [BlockShape.singletons_index, BlockShape.singletons_index] at h
  · intro hg
    have hunit (i : Fin m) : IsUnit (g i i) := by
      refine ⟨⟨g i i, (g⁻¹) i i, ?_, ?_⟩, rfl⟩
      · have he := congrArg (fun A : Matrix (Fin m) (Fin m) R => A i i) g.val_inv
        rwa [← hg.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at he
      · have he := congrArg (fun A : Matrix (Fin m) (Fin m) R => A i i) g.inv_val
        rwa [← hg.diagonal_diag, Matrix.mul_diagonal, Matrix.one_apply_eq] at he
    choose a ha using hunit
    refine ⟨BlockShape.singletonLevi R a, Units.ext ?_⟩
    rw [BlockShape.leviEmbedding_singletonLevi_val, ← hg.diagonal_diag]
    exact congrArg Matrix.diagonal (funext ha)

/-- Lower unitriangular, diagonal and upper unitriangular factors are unique. -/
theorem singletons_factor_unique {l₁ l₂ d₁ d₂ u₁ u₂ : GeneralLinear m R}
    (hl₁ : l₁ ∈ GeneralLinear.lowerUnipotent m R) (hl₂ : l₂ ∈ GeneralLinear.lowerUnipotent m R)
    (hd₁ : d₁ ∈ (BlockShape.singletons m).leviSubgroup R)
    (hd₂ : d₂ ∈ (BlockShape.singletons m).leviSubgroup R)
    (hu₁ : u₁ ∈ GeneralLinear.upperUnipotent m R) (hu₂ : u₂ ∈ GeneralLinear.upperUnipotent m R)
    (h : l₁ * d₁ * u₁ = l₂ * d₂ * u₂) : l₁ = l₂ ∧ d₁ = d₂ ∧ u₁ = u₂ := by
  rw [← singletons_opposite_eq_lowerUnipotent] at hl₁ hl₂
  rw [← BlockShape.singletons_unipotentSubgroup] at hu₁ hu₂
  have key := (BlockShape.singletons m).iwahoriProduct_injective R ⊤
    (a₁ := (⟨l₁, trivial, hl₁⟩, ⟨d₁, trivial, hd₁⟩, ⟨u₁, trivial, hu₁⟩))
    (a₂ := (⟨l₂, trivial, hl₂⟩, ⟨d₂, trivial, hd₂⟩, ⟨u₂, trivial, hu₂⟩)) (Subtype.ext h)
  simp only [Prod.mk.injEq] at key
  exact ⟨congrArg Subtype.val key.1, congrArg Subtype.val key.2.1, congrArg Subtype.val key.2.2⟩

end GLFactors

/-- An invertible element of the matrix product, as a matrix over the coefficient product. -/
def ambientLinear : C.H →* GeneralLinear (r + 1) C.M :=
  Units.map C.unitary.matrixCoordinates.symm.toMonoidHom

@[simp] theorem ambientLinear_apply (x : C.H) (i j : Fin (r + 1)) (w : C.unitary.W) :
    C.ambientLinear x i j w = x.val w i j := rfl

theorem linearMatrix_eq_ambientLinear (g : C.G) :
    C.linearMatrix g = C.ambientLinear (C.matrixUnit g) := rfl

theorem ambientLinear_injective : Function.Injective C.ambientLinear := by
  intro x y h
  apply Units.ext
  funext w
  ext i j
  have := congrArg (fun z : GeneralLinear (r + 1) C.M => z.val i j w) h
  exact this

theorem adjoint_entry_succ (A : C.unitary.R) (w : C.unitary.W) (i j : Fin (r + 1)) :
    C.adjoint A w i j = C.unitary.c w (A (C.unitary.bar w) j.rev i.rev) := by
  let J := C.unitary.form w
  have hJ (a b : Fin (r + 1)) : J.val a b = if a.rev = b then 1 else 0 := C.standardForm w a b
  have hleft (X : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) (a b : Fin (r + 1)) :
      (J.val * X) a b = X a.rev b := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single a.rev]
    · rw [hJ, ite_eq_left rfl, one_mul]
    · intro k hk
      rw [hJ, ite_eq_right (Ne.symm hk), zero_mul]
  have hright (X : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) (a b : Fin (r + 1)) :
      (X * J.val) a b = X a b.rev := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single b.rev]
    · rw [hJ, Fin.rev_rev, ite_eq_left rfl, mul_one]
    · intro k hk
      have hkb : k.rev ≠ b := fun he => hk (by rw [← he, Fin.rev_rev])
      rw [hJ, ite_eq_right hkb, mul_zero]
  have hsq : J * J = 1 := by
    apply Units.ext
    ext a b
    change (J.val * J.val) a b = (1 : Matrix _ _ (C.unitary.B w)) a b
    rw [hleft, hJ, Fin.rev_rev, Matrix.one_apply]
  have hinv : (J⁻¹).val = J.val := by
    have he : J⁻¹ = J := by
      calc
        J⁻¹ = J⁻¹ * (J * J) := by rw [hsq, mul_one]
        _ = J := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg Units.val he
  change ((J.val * C.unitary.conjugateTranspose A w) * (J⁻¹).val) i j = _
  rw [hinv, hright, hleft, C.unitary.conjugateTranspose_apply]

theorem ambientLinear_inverseUnits_apply (x : C.H) (i j : Fin (r + 1)) (w : C.unitary.W) :
    C.ambientLinear (C.adjoint.inverseUnits x) i j w =
      C.unitary.c w (C.ambientLinear x⁻¹ j.rev i.rev (C.unitary.bar w)) :=
  C.adjoint_entry_succ (x⁻¹).val w i j

theorem inverseUnits_mem_lowerUnipotent {x : C.H}
    (hx : C.ambientLinear x ∈ GeneralLinear.lowerUnipotent (r + 1) C.M) :
    C.ambientLinear (C.adjoint.inverseUnits x) ∈ GeneralLinear.lowerUnipotent (r + 1) C.M := by
  have hinv : C.ambientLinear x⁻¹ ∈ GeneralLinear.lowerUnipotent (r + 1) C.M := by
    rw [map_inv]
    exact inv_mem hx
  rw [GeneralLinear.mem_lowerUnipotent_iff] at hinv ⊢
  refine ⟨fun i j hij => funext fun w => ?_, fun i => funext fun w => ?_⟩
  · rw [C.ambientLinear_inverseUnits_apply, hinv.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij)]
    simp
  · rw [C.ambientLinear_inverseUnits_apply, hinv.2 i.rev]
    simp

theorem inverseUnits_mem_upperUnipotent {x : C.H}
    (hx : C.ambientLinear x ∈ GeneralLinear.upperUnipotent (r + 1) C.M) :
    C.ambientLinear (C.adjoint.inverseUnits x) ∈ GeneralLinear.upperUnipotent (r + 1) C.M := by
  have hinv : C.ambientLinear x⁻¹ ∈ GeneralLinear.upperUnipotent (r + 1) C.M := by
    rw [map_inv]
    exact inv_mem hx
  rw [GeneralLinear.mem_upperUnipotent_iff] at hinv ⊢
  refine ⟨fun i j hij => funext fun w => ?_, fun i => funext fun w => ?_⟩
  · rw [C.ambientLinear_inverseUnits_apply, hinv.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij)]
    simp
  · rw [C.ambientLinear_inverseUnits_apply, hinv.2 i.rev]
    simp

theorem inverseUnits_mem_levi {x : C.H}
    (hx : C.ambientLinear x ∈ (BlockShape.singletons (r + 1)).leviSubgroup C.M) :
    C.ambientLinear (C.adjoint.inverseUnits x) ∈
      (BlockShape.singletons (r + 1)).leviSubgroup C.M := by
  have hinv : C.ambientLinear x⁻¹ ∈ (BlockShape.singletons (r + 1)).leviSubgroup C.M := by
    rw [map_inv]
    exact inv_mem hx
  rw [mem_singletonsLevi_iff] at hinv ⊢
  intro i j hij
  funext w
  rw [C.ambientLinear_inverseUnits_apply,
    hinv (fun h => hij (Fin.rev_injective h).symm)]
  simp

theorem ambientLinear_scalarUnits_mem_levi (c : Sˣ) :
    C.ambientLinear (Shimura.AlgebraInvolution.scalarUnits c) ∈
      (BlockShape.singletons (r + 1)).leviSubgroup C.M := by
  rw [mem_singletonsLevi_iff]
  intro i j hij
  funext w
  change C.scalarMatrix (c : S) w i j = 0
  simp [C.scalarMatrix_apply, hij]

/-- A factorization of the matrix of a similitude into lower unitriangular, diagonal and upper
unitriangular invertible matrices comes from a factorization in the similitude group. -/
theorem exists_similitude_factor (g : C.G) {L D U : C.H}
    (hL : C.ambientLinear L ∈ GeneralLinear.lowerUnipotent (r + 1) C.M)
    (hD : C.ambientLinear D ∈ (BlockShape.singletons (r + 1)).leviSubgroup C.M)
    (hU : C.ambientLinear U ∈ GeneralLinear.upperUnipotent (r + 1) C.M)
    (hg : C.matrixUnit g = L * D * U) :
    ∃ l ∈ C.oppositeRadical, ∃ d ∈ C.T, ∃ u ∈ C.N, g = l * d * u ∧
      C.matrixUnit l = L ∧ C.matrixUnit d = D ∧ C.matrixUnit u = U := by
  let θ := C.adjoint.inverseUnits
  let s : C.H := Shimura.AlgebraInvolution.scalarUnits (C.multiplier g)
  have hmem : C.matrixUnit g = s * θ (C.matrixUnit g) := g.property
  have hfac : L * D * U = θ L * (s * θ D) * θ U := by
    rw [← hg, hmem, hg, map_mul, map_mul, ← mul_assoc, ← mul_assoc,
      (Shimura.AlgebraInvolution.scalarUnits_commute (C.multiplier g) (θ L)).eq,
      mul_assoc (θ L)]
  have hsD : C.ambientLinear (s * θ D) ∈ (BlockShape.singletons (r + 1)).leviSubgroup C.M := by
    rw [map_mul]
    exact mul_mem (C.ambientLinear_scalarUnits_mem_levi _) (C.inverseUnits_mem_levi hD)
  have huniq := singletons_factor_unique hL (C.inverseUnits_mem_lowerUnipotent hL) hD hsD hU
    (C.inverseUnits_mem_upperUnipotent hU) (by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hfac])
  obtain ⟨hL', hD', hU'⟩ := huniq
  have hL'' : L = θ L := C.ambientLinear_injective hL'
  have hD'' : D = s * θ D := C.ambientLinear_injective hD'
  have hU'' : U = θ U := C.ambientLinear_injective hU'
  refine ⟨⟨(L, 1), ?_⟩, hL, ⟨(D, C.multiplier g), ?_⟩, hD, ⟨(U, 1), ?_⟩, hU, ?_, rfl, rfl, rfl⟩
  · change L = Shimura.AlgebraInvolution.scalarUnits 1 * θ L
    rw [map_one, one_mul]
    exact hL''
  · exact hD''
  · change U = Shimura.AlgebraInvolution.scalarUnits 1 * θ U
    rw [map_one, one_mul]
    exact hU''
  · apply Subtype.ext
    apply Prod.ext
    · exact hg
    · change C.multiplier g = 1 * C.multiplier g * 1
      rw [one_mul, mul_one]

/-- Factorizations in every coefficient factor glue to a factorization in the similitude
group. -/
theorem exists_similitude_factor_of_components (g : C.G)
    (l d u : ∀ w, GeneralLinear (r + 1) (C.unitary.B w))
    (hl : ∀ w, l w ∈ GeneralLinear.lowerUnipotent (r + 1) (C.unitary.B w))
    (hd : ∀ w, d w ∈ (BlockShape.singletons (r + 1)).leviSubgroup (C.unitary.B w))
    (hu : ∀ w, u w ∈ GeneralLinear.upperUnipotent (r + 1) (C.unitary.B w))
    (hg : ∀ w, C.component w g = l w * d w * u w) :
    ∃ l' ∈ C.oppositeRadical, ∃ d' ∈ C.T, ∃ u' ∈ C.N, g = l' * d' * u' ∧
      (∀ w, C.component w l' = l w) ∧ (∀ w, C.component w d' = d w) ∧
        (∀ w, C.component w u' = u w) := by
  let L : C.H := MulEquiv.piUnits.symm l
  let D : C.H := MulEquiv.piUnits.symm d
  let U : C.H := MulEquiv.piUnits.symm u
  have hL : C.ambientLinear L ∈ GeneralLinear.lowerUnipotent (r + 1) C.M := by
    rw [GeneralLinear.mem_lowerUnipotent_iff]
    refine ⟨fun i j hij => funext fun w => ?_, fun i => funext fun w => ?_⟩
    · exact ((GeneralLinear.mem_lowerUnipotent_iff _ _ _).mp (hl w)).1 i j hij
    · exact ((GeneralLinear.mem_lowerUnipotent_iff _ _ _).mp (hl w)).2 i
  have hU : C.ambientLinear U ∈ GeneralLinear.upperUnipotent (r + 1) C.M := by
    rw [GeneralLinear.mem_upperUnipotent_iff]
    refine ⟨fun i j hij => funext fun w => ?_, fun i => funext fun w => ?_⟩
    · exact ((GeneralLinear.mem_upperUnipotent_iff _ _ _).mp (hu w)).1 i j hij
    · exact ((GeneralLinear.mem_upperUnipotent_iff _ _ _).mp (hu w)).2 i
  have hD : C.ambientLinear D ∈ (BlockShape.singletons (r + 1)).leviSubgroup C.M := by
    rw [mem_singletonsLevi_iff]
    intro i j hij
    funext w
    exact (mem_singletonsLevi_iff _).mp (hd w) hij
  have hcomp (x : C.G) (X : C.H) (hx : C.matrixUnit x = X) (w : C.unitary.W) :
      C.component w x = MulEquiv.piUnits X w := by
    rw [← hx]
    rfl
  have hLDU : C.matrixUnit g = L * D * U := by
    apply MulEquiv.piUnits.injective
    funext w
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, ← hcomp g _ rfl w, hg w]
    simp [L, D, U]
  obtain ⟨l', hl', d', hd', u', hu', he, hlL, hdD, huU⟩ := C.exists_similitude_factor g hL hD hU hLDU
  refine ⟨l', hl', d', hd', u', hu', he, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [hcomp l' L hlL]
    simp [L]
  · rw [hcomp d' D hdD]
    simp [D]
  · rw [hcomp u' U huU]
    simp [U]

section FieldConjugation

variable {E : Type*} [Field E]

/-- An invertible diagonal matrix is the diagonal matrix of its diagonal units. -/
theorem exists_eq_diagonalUnits {m : ℕ} {g : GL (Fin m) E}
    (hg : (g : Matrix (Fin m) (Fin m) E).IsDiag) :
    ∃ μ : Fin m → Eˣ, g = GeneralLinear.Iwasawa.diagonalUnits μ ∧ ∀ i, (μ i : E) = g i i := by
  have hunit (i : Fin m) : IsUnit (g i i) := by
    refine ⟨⟨g i i, (g⁻¹) i i, ?_, ?_⟩, rfl⟩
    · have he := congrArg (fun A : Matrix (Fin m) (Fin m) E => A i i) g.val_inv
      rwa [← hg.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at he
    · have he := congrArg (fun A : Matrix (Fin m) (Fin m) E => A i i) g.inv_val
      rwa [← hg.diagonal_diag, Matrix.mul_diagonal, Matrix.one_apply_eq] at he
  choose μ hμ using hunit
  refine ⟨μ, Units.ext ?_, hμ⟩
  rw [← hg.diagonal_diag]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  exact (hμ i).symm

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

local notation "𝒱" => ValuativeRel.valuation E

/-- Conjugation by a diagonal matrix raises the principal level by one when it strictly
contracts every entry where the element or its inverse deviates from the identity. -/
theorem diagonalUnits_conj_mem_succ {m b : ℕ} (μ : Fin (m + 1) → Eˣ)
    {y : GL (Fin (m + 1)) E} (hy : y ∈ principalLevelSubgroup E m b)
    (P : Fin (m + 1) → Fin (m + 1) → Prop)
    (hP : ∀ x z, y x z - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z ≠ 0 → P x z)
    (hP' : ∀ x z, (y⁻¹ : GL (Fin (m + 1)) E) x z -
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) E) x z ≠ 0 → P x z)
    (hμ : ∀ x z, P x z → 𝒱 (μ x : E) < 𝒱 (μ z : E)) :
    GeneralLinear.Iwasawa.diagonalUnits μ * y * (GeneralLinear.Iwasawa.diagonalUnits μ)⁻¹ ∈
      principalLevelSubgroup E m (b + 1) := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement E
  apply Jacquet.diagonalUnits_conj_mem_of_support hϖ μ hy P hP hP'
  intro x z hxz
  have h1 : 𝒱 ((μ x : E) * ((μ z)⁻¹ : Eˣ)) < 1 :=
    Jacquet.valuation_mul_inv_lt_one.mpr (hμ x z hxz)
  have h2 := (SphericalCyclicity.val_lt_one_iff_le_uniformizer hϖ _).mp h1
  calc 𝒱 ((μ x : E) * ((μ z)⁻¹ : Eˣ)) * 𝒱 (ϖ : E) ^ b ≤ 𝒱 (ϖ : E) * 𝒱 (ϖ : E) ^ b :=
        by gcongr
    _ = 𝒱 (ϖ : E) ^ (b + 1) := by rw [pow_succ']

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- Entries of a fixed matrix scaled by a power of a strictly contracting ratio eventually have
valuation at most that of a uniformizer. -/
theorem eventually_ratio_pow_mul_le {ϖ : Eˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement 𝒱 ϖ)
    {ι' : Type*} (μ : ι' → Eˣ) (x z : ι') (y : E) (h : y ≠ 0 → 𝒱 (μ x : E) < 𝒱 (μ z : E)) :
    ∀ᶠ n in Filter.atTop, 𝒱 (((μ ^ n) x : E) * (((μ ^ n) z)⁻¹ : Eˣ)) * 𝒱 y ≤ 𝒱 (ϖ : E) ^ 1 := by
  by_cases hy : y = 0
  · exact Filter.Eventually.of_forall fun n => by rw [hy, map_zero, mul_zero]; exact zero_le
  · have h1 := Jacquet.valuation_mul_inv_lt_one.mpr (h hy)
    have h2 := (SphericalCyclicity.val_lt_one_iff_le_uniformizer hϖ _).mp h1
    filter_upwards [Jacquet.eventually_pow_mul_le hϖ h2 y 1] with n hn
    rw [Jacquet.valuation_ratio_pow]
    exact hn

end FieldConjugation

section FieldDiagonal

variable {E : Type*} [Field E]

/-- If `A T X = X (A' T)` with `A`, `T`, `A'` diagonal, then `X` vanishes at `(i, j)` unless
`A i i * T i i = A' j j * T j j`. -/
theorem apply_eq_zero_of_diag_transporter {m : ℕ} {A T A' X : Matrix (Fin m) (Fin m) E}
    (hA : A.IsDiag) (hT : T.IsDiag) (hA' : A'.IsDiag) (h : A * T * X = X * (A' * T))
    {i j : Fin m} (hne : A i i * T i i ≠ A' j j * T j j) : X i j = 0 := by
  have he := congrArg (fun B : Matrix (Fin m) (Fin m) E => B i j) h
  rw [← hA.diagonal_diag, ← hT.diagonal_diag, ← hA'.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  simp only [Matrix.diag] at he
  have hz : (A i i * T i i - A' j j * T j j) * X i j = 0 := by linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

variable [ValuativeRel E]

/-- The diagonal entries of an integral invertible diagonal matrix are units of valuation one. -/
theorem valuation_diag_eq_one {m : ℕ} {g : GL (Fin (m + 1)) E}
    (hg : g ∈ principalLevelSubgroup E m 0) (hd : Matrix.IsDiag g.val) (i : Fin (m + 1)) :
    ValuativeRel.valuation E (g i i) = 1 := by
  rw [principalLevelSubgroup_zero, mem_integralSubgroup] at hg
  have h1 : ValuativeRel.valuation E (g i i) ≤ 1 := (Valuation.mem_integer_iff _ _).mp (hg.1 i i)
  have h2 : ValuativeRel.valuation E ((g⁻¹ : GL (Fin (m + 1)) E) i i) ≤ 1 :=
    (Valuation.mem_integer_iff _ _).mp (hg.2 i i)
  have hprod : g i i * (g⁻¹ : GL (Fin (m + 1)) E) i i = 1 := by
    have he := congrArg (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) E => A i i) g.val_inv
    rwa [← hd.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at he
  have hv : ValuativeRel.valuation E (g i i) *
      ValuativeRel.valuation E ((g⁻¹ : GL (Fin (m + 1)) E) i i) = 1 := by
    rw [← map_mul, hprod, map_one]
  refine le_antisymm h1 ?_
  calc (1 : ValuativeRel.ValueGroupWithZero E) = _ := hv.symm
    _ ≤ ValuativeRel.valuation E (g i i) * 1 := by gcongr
    _ = _ := mul_one _

end FieldDiagonal

theorem component_isDiag {g : C.G} (hg : g ∈ C.T) (w : C.unitary.W) :
    Matrix.IsDiag (C.component w g).val :=
  fun _ _ hij => congrFun ((C.mem_T_iff g).mp hg hij) w

theorem component_one_sub_apply_eq_zero_of_mem_N {g : C.G} (hg : g ∈ C.N) (w : C.unitary.W)
    {i j : Fin (r + 1)} (hij : ¬ i < j) :
    C.component w g i j - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) i j = 0 := by
  have hg' := (GeneralLinear.mem_upperUnipotent_iff _ _ _).mp (show C.linearMatrix g ∈ _ from hg)
  rcases lt_or_eq_of_le (not_lt.mp hij) with h | rfl
  · rw [Matrix.one_apply_ne h.ne', sub_zero]
    exact congrFun (hg'.1 i j h) w
  · rw [Matrix.one_apply_eq, sub_eq_zero]
    exact congrFun (hg'.2 _) w

theorem component_one_sub_apply_eq_zero_of_mem_oppositeRadical {g : C.G}
    (hg : g ∈ C.oppositeRadical) (w : C.unitary.W) {i j : Fin (r + 1)} (hij : ¬ j < i) :
    C.component w g i j - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) i j = 0 := by
  have hg' := (GeneralLinear.mem_lowerUnipotent_iff _ _ _).mp
    (show C.linearMatrix g ∈ _ from hg)
  rcases lt_or_eq_of_le (not_lt.mp hij) with h | rfl
  · rw [Matrix.one_apply_ne h.ne, sub_zero]
    exact congrFun (hg'.1 i j h) w
  · rw [Matrix.one_apply_eq, sub_eq_zero]
    exact congrFun (hg'.2 _) w

theorem component_mem_upperUnipotent {g : C.G} (hg : g ∈ C.N) (w : C.unitary.W) :
    C.component w g ∈ GeneralLinear.upperUnipotent (r + 1) (C.unitary.B w) := by
  have hg' := (GeneralLinear.mem_upperUnipotent_iff _ _ _).mp (show C.linearMatrix g ∈ _ from hg)
  exact (GeneralLinear.mem_upperUnipotent_iff _ _ _).mpr
    ⟨fun i j h => congrFun (hg'.1 i j h) w, fun i => congrFun (hg'.2 i) w⟩

theorem component_mem_lowerUnipotent {g : C.G} (hg : g ∈ C.oppositeRadical) (w : C.unitary.W) :
    C.component w g ∈ GeneralLinear.lowerUnipotent (r + 1) (C.unitary.B w) := by
  have hg' := (GeneralLinear.mem_lowerUnipotent_iff _ _ _).mp (show C.linearMatrix g ∈ _ from hg)
  exact (GeneralLinear.mem_lowerUnipotent_iff _ _ _).mpr
    ⟨fun i j h => congrFun (hg'.1 i j h) w, fun i => congrFun (hg'.2 i) w⟩

/-- Factorizations in every coefficient factor inside prescribed subgroups glue to a
factorization in the similitude group whose factors have components in the same subgroups. -/
theorem exists_factor_of_forall_component
    (Λ : ∀ w, Subgroup (GeneralLinear (r + 1) (C.unitary.B w)))
    (hΛ : ∀ w, ∀ x ∈ Λ w,
      ∃ l ∈ Λ w ⊓ (BlockShape.singletons (r + 1)).oppositeUnipotentSubgroup (C.unitary.B w),
      ∃ d ∈ Λ w ⊓ (BlockShape.singletons (r + 1)).leviSubgroup (C.unitary.B w),
      ∃ u ∈ Λ w ⊓ (BlockShape.singletons (r + 1)).unipotentSubgroup (C.unitary.B w),
        x = l * d * u)
    {g : C.G} (hg : ∀ w, C.component w g ∈ Λ w) :
    ∃ l ∈ C.oppositeRadical, ∃ d ∈ C.T, ∃ u ∈ C.N, g = l * d * u ∧
      (∀ w, C.component w l ∈ Λ w) ∧ (∀ w, C.component w d ∈ Λ w) ∧
        (∀ w, C.component w u ∈ Λ w) := by
  choose l hl d hd u hu he using fun w => hΛ w _ (hg w)
  obtain ⟨l', hl', d', hd', u', hu', hg', hll, hdd, huu⟩ :=
    C.exists_similitude_factor_of_components g l d u
      (fun w => by rw [← singletons_opposite_eq_lowerUnipotent]; exact (hl w).2)
      (fun w => (hd w).2)
      (fun w => by rw [← BlockShape.singletons_unipotentSubgroup]; exact (hu w).2) he
  refine ⟨l', hl', d', hd', u', hu', hg', fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [hll w]; exact (hl w).1
  · rw [hdd w]; exact (hd w).1
  · rw [huu w]; exact (hu w).1

/-- The regular level followed by the positive principal levels. -/
def regularFiltration : ℕ → Subgroup C.G
  | 0 => C.regularLevel
  | j + 1 => C.principalLevel (j + 1)

/-- The regular filtration in one coefficient factor. -/
def regularFiltrationComponent (w : C.unitary.W) :
    ℕ → Subgroup (GeneralLinear (r + 1) (C.unitary.B w))
  | 0 => (BlockShape.singletons (r + 1)).leviCongruenceSubgroup (C.unitary.B w)
  | j + 1 => principalLevelSubgroup (C.unitary.B w) r (j + 1)

theorem mem_regularFiltration_iff (j : ℕ) (g : C.G) :
    g ∈ C.regularFiltration j ↔ ∀ w, C.component w g ∈ C.regularFiltrationComponent w j := by
  cases j with
  | zero => exact C.mem_regularLevel_iff g
  | succ j => exact C.mem_principalLevel_iff (j + 1) g

theorem regularFiltration_zero : C.regularFiltration 0 = C.regularLevel := rfl

theorem regularFiltration_le_regularLevel (j : ℕ) : C.regularFiltration j ≤ C.regularLevel := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    have h : C.principalLevel (j + 1) ≤ C.principalLevel 1 := C.principalLevel_antitone (by omega)
    exact h.trans C.principalLevel_one_le_regularLevel

theorem regularFiltrationComponent_factor (w : C.unitary.W) (j : ℕ) :
    ∀ x ∈ C.regularFiltrationComponent w j,
      ∃ l ∈ C.regularFiltrationComponent w j ⊓
        (BlockShape.singletons (r + 1)).oppositeUnipotentSubgroup (C.unitary.B w),
      ∃ d ∈ C.regularFiltrationComponent w j ⊓
        (BlockShape.singletons (r + 1)).leviSubgroup (C.unitary.B w),
      ∃ u ∈ C.regularFiltrationComponent w j ⊓
        (BlockShape.singletons (r + 1)).unipotentSubgroup (C.unitary.B w), x = l * d * u := by
  cases j with
  | zero =>
    intro x hx
    exact (BlockShape.singletons (r + 1)).exists_leviCongruence_factor _ hx
  | succ j =>
    intro x hx
    exact (BlockShape.singletons (r + 1)).exists_principalLevel_factor _ (j + 1) j.succ_pos hx

theorem exists_factor_of_mem_regularFiltration (j : ℕ) {g : C.G}
    (hg : g ∈ C.regularFiltration j) :
    ∃ l ∈ C.oppositeRadical, ∃ d ∈ C.T, ∃ u ∈ C.N, g = l * d * u ∧
      l ∈ C.regularFiltration j ∧ d ∈ C.regularFiltration j ∧ u ∈ C.regularFiltration j := by
  obtain ⟨l, hl, d, hd, u, hu, he, hl', hd', hu'⟩ := C.exists_factor_of_forall_component
    (fun w => C.regularFiltrationComponent w j) (fun w => C.regularFiltrationComponent_factor w j)
    ((C.mem_regularFiltration_iff j g).mp hg)
  exact ⟨l, hl, d, hd, u, hu, he, (C.mem_regularFiltration_iff j l).mpr hl',
    (C.mem_regularFiltration_iff j d).mpr hd', (C.mem_regularFiltration_iff j u).mpr hu'⟩

/-- Upper unitriangular elements of the regular filtration lie in a positive principal level. -/
theorem regularFiltration_inf_N_le (j : ℕ) :
    C.regularFiltration j ⊓ C.N ≤ C.principalLevel (max j 1) := by
  cases j with
  | zero =>
    rintro g ⟨hg, hgN⟩
    rw [mem_principalLevel_iff]
    intro w
    have hw : C.component w g ∈
        (BlockShape.singletons (r + 1)).leviCongruenceSubgroup (C.unitary.B w) ⊓
          (BlockShape.singletons (r + 1)).unipotentSubgroup (C.unitary.B w) := by
      refine ⟨(C.mem_regularLevel_iff g).mp hg w, ?_⟩
      rw [BlockShape.singletons_unipotentSubgroup]
      exact C.component_mem_upperUnipotent hgN w
    rw [BlockShape.leviCongruenceSubgroup_inf_upper] at hw
    exact hw.1
  | succ j =>
    rintro g ⟨hg, -⟩
    rw [show max (j + 1) 1 = j + 1 by omega]
    exact hg

/-- Lower unitriangular elements of the regular filtration lie in a positive principal level. -/
theorem regularFiltration_inf_oppositeRadical_le (j : ℕ) :
    C.regularFiltration j ⊓ C.oppositeRadical ≤ C.principalLevel (max j 1) := by
  cases j with
  | zero =>
    rintro g ⟨hg, hgN⟩
    rw [mem_principalLevel_iff]
    intro w
    have hw : C.component w g ∈
        (BlockShape.singletons (r + 1)).leviCongruenceSubgroup (C.unitary.B w) ⊓
          (BlockShape.singletons (r + 1)).oppositeUnipotentSubgroup (C.unitary.B w) := by
      refine ⟨(C.mem_regularLevel_iff g).mp hg w, ?_⟩
      rw [singletons_opposite_eq_lowerUnipotent]
      exact C.component_mem_lowerUnipotent hgN w
    rw [BlockShape.leviCongruenceSubgroup_inf_lower] at hw
    exact hw.1
  | succ j =>
    rintro g ⟨hg, -⟩
    rw [show max (j + 1) 1 = j + 1 by omega]
    exact hg

theorem principalLevel_max_succ_le (j : ℕ) :
    C.principalLevel (max j 1 + 1) ≤ C.regularFiltration (j + 1) :=
  C.principalLevel_antitone (by omega)

theorem regularFiltration_antitone : Antitone C.regularFiltration := by
  intro j k hjk
  cases j with
  | zero => exact C.regularFiltration_le_regularLevel k
  | succ j =>
    cases k with
    | zero => omega
    | succ k => exact C.principalLevel_antitone hjk

/-- The integral regular level normalizes every level of the regular filtration. -/
theorem regularLevel_le_normalizer (j : ℕ) :
    C.regularLevel ≤ Subgroup.normalizer (C.regularFiltration j : Set C.G) := by
  cases j with
  | zero => exact Subgroup.le_normalizer
  | succ j =>
    intro k hk
    have hk0 := C.regularLevel_le_principalLevel_zero hk
    rw [Subgroup.mem_normalizer_iff]
    intro x
    change x ∈ C.principalLevel (j + 1) ↔ k * x * k⁻¹ ∈ C.principalLevel (j + 1)
    rw [mem_principalLevel_iff, mem_principalLevel_iff]
    refine forall_congr' fun w => ?_
    have hw := BlockShape.integral_le_normalizer_principalLevel (C.unitary.B w) (j + 1)
      ((C.mem_principalLevel_iff 0 k).mp hk0 w)
    rw [map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp hw _

/-- An integral similitude that is diagonal in every coefficient factor lies in the regular
level. -/
theorem mem_regularLevel_of_isDiag {g : C.G} (hK : g ∈ C.principalLevel 0)
    (hd : ∀ w, Matrix.IsDiag (C.component w g).val) : g ∈ C.regularLevel := by
  rw [mem_regularLevel_iff]
  intro w
  have h : C.component w g ∈ principalLevelSubgroup (C.unitary.B w) r 0 ⊓
      (BlockShape.singletons (r + 1)).leviSubgroup (C.unitary.B w) :=
    ⟨(C.mem_principalLevel_iff 0 g).mp hK w, (mem_singletonsLevi_iff _).mpr (hd w)⟩
  rw [← BlockShape.leviCongruenceSubgroup_inf_levi] at h
  exact h.1

section TopologicalLevels

variable [IsTopologicalRing S] [T2Space S]

omit [IsTopologicalRing S] [T2Space S] in
theorem continuous_component (w : C.unitary.W) : Continuous (C.component w) :=
  (continuous_apply w).comp (ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit)

omit [IsTopologicalRing S] [T2Space S] in
theorem isOpen_principalLevel (a : ℕ) : IsOpen (C.principalLevel a : Set C.G) := by
  rw [principalLevel, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun w =>
    (principalLevelOpenSubgroup (C.unitary.B w) r a).isOpen.preimage (C.continuous_component w)

omit [T2Space S] in
theorem isOpen_regularLevel : IsOpen (C.regularLevel : Set C.G) :=
  Subgroup.isOpen_mono C.principalLevel_one_le_regularLevel (C.isOpen_principalLevel 1)

omit [T2Space S] in
theorem isOpen_regularFiltration (j : ℕ) : IsOpen (C.regularFiltration j : Set C.G) := by
  cases j with
  | zero => exact C.isOpen_regularLevel
  | succ j => exact C.isOpen_principalLevel (j + 1)

theorem regularFiltration_le_K (j : ℕ) : C.regularFiltration j ≤ C.K.subgroup := by
  rw [C.K_subgroup_eq]
  exact (C.regularFiltration_le_regularLevel j).trans C.regularLevel_le_principalLevel_zero

theorem isCompact_regularFiltration (j : ℕ) : IsCompact (C.regularFiltration j : Set C.G) :=
  C.K.isCompact.of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (C.isOpen_regularFiltration j)) (C.regularFiltration_le_K j)

/-- The positive principal levels intersect in the identity. -/
theorem eq_one_of_forall_mem_principalLevel {g : C.G}
    (hg : ∀ a, g ∈ C.principalLevel (a + 1)) : g = 1 := by
  apply C.matrixUnit_injective
  rw [map_one]
  apply MulEquiv.piUnits.injective
  funext w
  rw [map_one, Pi.one_apply]
  exact eq_one_of_forall_mem_principalLevelSubgroup (k := C.unitary.B w) (n := r)
    (hg := fun a => (C.mem_principalLevel_iff _ g).mp (hg a) w)

theorem conj_mem_N_of_mem_T {t u : C.G} (ht : t ∈ C.T) (hu : u ∈ C.N) : t * u * t⁻¹ ∈ C.N :=
  (Subgroup.mem_normalizer_iff.mp (C.principalSeriesBorel.borel.normalizes ht) u).mp hu

omit [IsTopologicalRing S] [T2Space S] in
theorem conj_mem_oppositeRadical_of_mem_T {t l : C.G} (ht : t ∈ C.T)
    (hl : l ∈ C.oppositeRadical) : t * l * t⁻¹ ∈ C.oppositeRadical := by
  obtain ⟨m, hm⟩ : C.linearMatrix t ∈ (BlockShape.singletons (r + 1)).leviSubgroup C.M := ht
  change C.linearMatrix (t * l * t⁻¹) ∈ GeneralLinear.lowerUnipotent (r + 1) C.M
  rw [← singletons_opposite_eq_lowerUnipotent, map_mul, map_mul, map_inv, ← hm]
  apply (BlockShape.singletons (r + 1)).levi_conj_mem_oppositeUnipotentSubgroup C.M m
  rw [singletons_opposite_eq_lowerUnipotent]
  exact hl

end TopologicalLevels

section Embedded

variable {G' : Type*} [Group G'] (ι : G' →* C.G)
  (E : C.unitary.W → Fin (r + 1) → Fin (r + 1) → Prop)

/-- The off-diagonal entries of the embedded group vanish outside `E`. -/
def IsEntrySupported : Prop :=
  ∀ y w i j, i ≠ j → ¬ E w i j → C.component w (ι y) i j = 0

/-- A diagonal similitude is regular for `E`: in every coefficient factor, the valuations of its
diagonal entries strictly increase along every entry of `E` above the diagonal. -/
def IsRegularFor (t : C.G) : Prop :=
  ∀ w i j, E w i j → i < j →
    ValuativeRel.valuation (C.unitary.B w) (C.component w t i i) <
      ValuativeRel.valuation (C.unitary.B w) (C.component w t j j)

variable {ι E}

theorem one_sub_apply_ne_zero_imp (hE : C.IsEntrySupported ι E) (y : G') (w : C.unitary.W)
    {i j : Fin (r + 1)}
    (h : C.component w (ι y) i j -
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) i j ≠ 0) (hij : i ≠ j) :
    E w i j := by
  by_contra hE'
  apply h
  rw [hE y w i j hij hE', Matrix.one_apply_ne hij, sub_zero]

/-- Conjugation by a regular diagonal element raises the principal level of the upper
unitriangular elements of the embedded group. -/
theorem conj_mem_principalLevel_succ_of_mem_N (hE : C.IsEntrySupported ι E) {t : G'}
    (ht : ι t ∈ C.T) (hreg : C.IsRegularFor E (ι t)) {b : ℕ} {a : G'}
    (ha : ι a ∈ C.principalLevel b) (haN : ι a ∈ C.N) :
    ι (t * a * t⁻¹) ∈ C.principalLevel (b + 1) := by
  rw [mem_principalLevel_iff] at ha ⊢
  intro w
  obtain ⟨μ, hμ, hμv⟩ := exists_eq_diagonalUnits (C.component_isDiag ht w)
  have he : C.component w (ι (t * a * t⁻¹)) =
      GeneralLinear.Iwasawa.diagonalUnits μ * C.component w (ι a) *
        (GeneralLinear.Iwasawa.diagonalUnits μ)⁻¹ := by
    rw [← hμ, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  rw [he]
  have haN' : ι a⁻¹ ∈ C.N := by rw [map_inv]; exact inv_mem haN
  refine diagonalUnits_conj_mem_succ μ (ha w) (fun x z => x < z ∧ E w x z) ?_ ?_ ?_
  · intro x z h
    have hxz : x < z := by
      by_contra hn
      exact h (C.component_one_sub_apply_eq_zero_of_mem_N haN w hn)
    exact ⟨hxz, C.one_sub_apply_ne_zero_imp hE a w h hxz.ne⟩
  · intro x z h
    rw [← map_inv, ← map_inv] at h
    have hxz : x < z := by
      by_contra hn
      exact h (C.component_one_sub_apply_eq_zero_of_mem_N haN' w hn)
    exact ⟨hxz, C.one_sub_apply_ne_zero_imp hE a⁻¹ w h hxz.ne⟩
  · rintro x z ⟨hxz, hE'⟩
    rw [hμv, hμv]
    exact hreg w x z hE' hxz

/-- Conjugation by the inverse of a regular diagonal element raises the principal level of the
lower unitriangular elements of the embedded group. -/
theorem inv_conj_mem_principalLevel_succ_of_mem_oppositeRadical (hE : C.IsEntrySupported ι E)
    (hsymm : ∀ w i j, E w i j → E w j i) {t : G'}
    (ht : ι t ∈ C.T) (hreg : C.IsRegularFor E (ι t)) {b : ℕ} {l : G'}
    (hl : ι l ∈ C.principalLevel b) (hlN : ι l ∈ C.oppositeRadical) :
    ι (t⁻¹ * l * t) ∈ C.principalLevel (b + 1) := by
  rw [mem_principalLevel_iff] at hl ⊢
  intro w
  obtain ⟨μ, hμ, hμv⟩ := exists_eq_diagonalUnits (C.component_isDiag ht w)
  have he : C.component w (ι (t⁻¹ * l * t)) =
      GeneralLinear.Iwasawa.diagonalUnits μ⁻¹ * C.component w (ι l) *
        (GeneralLinear.Iwasawa.diagonalUnits μ⁻¹)⁻¹ := by
    rw [map_inv GeneralLinear.Iwasawa.diagonalUnits μ, inv_inv, ← hμ]
    simp only [map_mul, map_inv]
  rw [he]
  have hlN' : ι l⁻¹ ∈ C.oppositeRadical := by rw [map_inv]; exact inv_mem hlN
  refine diagonalUnits_conj_mem_succ μ⁻¹ (hl w) (fun x z => z < x ∧ E w x z) ?_ ?_ ?_
  · intro x z h
    have hxz : z < x := by
      by_contra hn
      exact h (C.component_one_sub_apply_eq_zero_of_mem_oppositeRadical hlN w hn)
    exact ⟨hxz, C.one_sub_apply_ne_zero_imp hE l w h hxz.ne'⟩
  · intro x z h
    rw [← map_inv, ← map_inv] at h
    have hxz : z < x := by
      by_contra hn
      exact h (C.component_one_sub_apply_eq_zero_of_mem_oppositeRadical hlN' w hn)
    exact ⟨hxz, C.one_sub_apply_ne_zero_imp hE l⁻¹ w h hxz.ne'⟩
  · rintro x z ⟨hxz, hE'⟩
    rw [Pi.inv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      map_inv₀, map_inv₀, hμv, hμv]
    have hlt := hreg w z x (hsymm w x z hE') hxz
    have hpos : 0 < ValuativeRel.valuation (C.unitary.B w) (C.component w (ι t) z z) := by
      rw [← hμv]
      exact (Valuation.pos_iff _).2 (μ z).ne_zero
    exact inv_strictAnti₀ hpos hlt

theorem IsRegularFor.valuation_ne {t : C.G} (hreg : C.IsRegularFor E t)
    (hsymm : ∀ w i j, E w i j → E w j i) {w : C.unitary.W} {i j : Fin (r + 1)} (hE : E w i j)
    (hij : i ≠ j) :
    ValuativeRel.valuation (C.unitary.B w) (C.component w t i i) ≠
      ValuativeRel.valuation (C.unitary.B w) (C.component w t j j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hreg w i j hE h).ne
  · exact (hreg w j i (hsymm w i j hE) h).ne'

/-- Large powers of a regular diagonal element conjugate an upper unitriangular element of the
embedded group into the first principal level. -/
theorem exists_pow_conj_mem_principalLevel_one (hE : C.IsEntrySupported ι E) {t : G'}
    (ht : ι t ∈ C.T) (hreg : C.IsRegularFor E (ι t)) {x : G'} (hx : ι x ∈ C.N) :
    ∃ n : ℕ, ι (t ^ n * x * (t ^ n)⁻¹) ∈ C.principalLevel 1 := by
  have hx' : ι x⁻¹ ∈ C.N := by rw [map_inv]; exact inv_mem hx
  have hsupp (y : G') (hy : ι y ∈ C.N) (w : C.unitary.W) (μ : Fin (r + 1) → (C.unitary.B w)ˣ)
      (hμv : ∀ i, (μ i : C.unitary.B w) = C.component w (ι t) i i) (a b : Fin (r + 1)) :
      C.component w (ι y) a b - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) a b ≠ 0 →
        ValuativeRel.valuation (C.unitary.B w) (μ a : C.unitary.B w) <
          ValuativeRel.valuation (C.unitary.B w) (μ b : C.unitary.B w) := by
    intro hne
    have hab : a < b := by
      by_contra hn
      exact hne (C.component_one_sub_apply_eq_zero_of_mem_N hy w hn)
    rw [hμv, hμv]
    exact hreg w a b (C.one_sub_apply_ne_zero_imp hE y w hne hab.ne) hab
  have hev : ∀ᶠ n in Filter.atTop, ∀ w, C.component w (ι (t ^ n * x * (t ^ n)⁻¹)) ∈
      principalLevelSubgroup (C.unitary.B w) r 1 := by
    rw [Filter.eventually_all]
    intro w
    obtain ⟨μ, hμ, hμv⟩ := exists_eq_diagonalUnits (C.component_isDiag ht w)
    obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement (C.unitary.B w)
    have key : ∀ᶠ n in Filter.atTop, ∀ a b : Fin (r + 1),
        ValuativeRel.valuation (C.unitary.B w)
            (((μ ^ n) a : C.unitary.B w) * (((μ ^ n) b)⁻¹ : (C.unitary.B w)ˣ)) *
          ValuativeRel.valuation (C.unitary.B w) (C.component w (ι x) a b -
            (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) a b) ≤
          ValuativeRel.valuation (C.unitary.B w) (ϖ : C.unitary.B w) ^ 1 ∧
        ValuativeRel.valuation (C.unitary.B w)
            (((μ ^ n) a : C.unitary.B w) * (((μ ^ n) b)⁻¹ : (C.unitary.B w)ˣ)) *
          ValuativeRel.valuation (C.unitary.B w) (C.component w (ι x⁻¹) a b -
            (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (C.unitary.B w)) a b) ≤
          ValuativeRel.valuation (C.unitary.B w) (ϖ : C.unitary.B w) ^ 1 := by
      rw [Filter.eventually_all]
      intro a
      rw [Filter.eventually_all]
      intro b
      exact (eventually_ratio_pow_mul_le hϖ μ a b _ (hsupp x hx w μ hμv a b)).and
        (eventually_ratio_pow_mul_le hϖ μ a b _ (hsupp x⁻¹ hx' w μ hμv a b))
    filter_upwards [key] with n hn
    have he : C.component w (ι (t ^ n * x * (t ^ n)⁻¹)) =
        GeneralLinear.Iwasawa.diagonalUnits (μ ^ n) * C.component w (ι x) *
          (GeneralLinear.Iwasawa.diagonalUnits (μ ^ n))⁻¹ := by
      rw [map_pow GeneralLinear.Iwasawa.diagonalUnits, ← hμ]
      simp only [map_mul, map_inv, map_pow]
    rw [he]
    refine Jacquet.diagonalUnits_conj_mem_principalLevelSubgroup hϖ (μ ^ n) _
      (fun a b => (hn a b).1) (fun a b => ?_)
    have h2 := (hn a b).2
    rwa [map_inv, map_inv] at h2
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n, (C.mem_principalLevel_iff 1 _).mpr hn⟩

end Embedded

section EmbeddedLevels

variable [IsTopologicalRing S] [T2Space S]
variable {G' : Type*} [Group G'] [TopologicalSpace G'] {ι : G' →* C.G}
  {E : C.unitary.W → Fin (r + 1) → Fin (r + 1) → Prop}

/-- The pulled back regular filtration is cofinal among the identity neighbourhoods. -/
theorem exists_regularFiltration_comap_subset [T2Space G'] (hι : IsClosedEmbedding ι)
    {U : Set G'} (hU : U ∈ 𝓝 (1 : G')) :
    ∃ j, ((C.regularFiltration j).comap ι : Set G') ⊆ U := by
  let V : ℕ → Set G' := fun j => ((C.regularFiltration j).comap ι : Set G')
  have hanti : Antitone V := fun j k hjk =>
    Subgroup.comap_mono (f := ι) (C.regularFiltration_antitone hjk)
  have hV : Directed (· ⊇ ·) V := hanti.directed_ge
  have hinter : (⋂ j, V j) = {1} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hx
      apply hι.injective
      rw [map_one]
      exact C.eq_one_of_forall_mem_principalLevel fun a => hx (a + 1)
    · rintro rfl j
      exact Subgroup.one_mem _
  obtain ⟨j, hj⟩ := exists_subset_nhds_of_isCompact hV
    (fun j => hι.isCompact_preimage (C.isCompact_regularFiltration j))
    (by rw [hinter, nhdsSet_singleton]; exact hU)
  exact ⟨j, hj⟩

variable (ι E) in
/-- Factors of embedded elements stay in the embedded group. -/
def IsFactorClosed : Prop :=
  ∀ y l d u, l ∈ C.oppositeRadical → d ∈ C.T → u ∈ C.N → ι y = l * d * u →
    l ∈ ι.range ∧ d ∈ ι.range ∧ u ∈ ι.range

/-- The regular filtration of an embedded group is a strict Iwahori filtration for a regular
diagonal element. -/
def strictIwahoriFiltration [T2Space G'] (hι : IsClosedEmbedding ι)
    (hE : C.IsEntrySupported ι E) (hsymm : ∀ w i j, E w i j → E w j i)
    (hfac : C.IsFactorClosed ι) {t : G'} (ht : ι t ∈ C.T) (hreg : C.IsRegularFor E (ι t)) :
    Jacquet.StrictIwahoriFiltration (C.regularLevel.comap ι) (C.N.comap ι) (C.T.comap ι)
      (C.oppositeRadical.comap ι) t (MulEquiv.refl G') where
  level j := (C.regularFiltration j).comap ι
  level_zero := rfl
  level_le j := Subgroup.comap_mono (C.regularFiltration_le_regularLevel j)
  normalizes j := by
    intro k hk
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have h := Subgroup.mem_normalizer_iff.mp (C.regularLevel_le_normalizer j hk) (ι x)
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using h
  stable _ _ := Iff.rfl
  cofinal _ hU := C.exists_regularFiltration_comap_subset hι hU
  factor j x hx := by
    obtain ⟨l, hl, d, hd, u, hu, he, hlj, hdj, huj⟩ :=
      C.exists_factor_of_mem_regularFiltration j (show ι x ∈ _ from hx)
    obtain ⟨⟨l', rfl⟩, ⟨d', rfl⟩, ⟨u', rfl⟩⟩ := hfac x l d u hl hd hu he
    refine ⟨l', ⟨hlj, hl⟩, d', ⟨hdj, hd⟩, u', ⟨huj, hu⟩, hι.injective ?_⟩
    rw [he, map_mul, map_mul]
  upper j a ha := by
    have h1 := C.regularFiltration_inf_N_le j ⟨ha.1, ha.2⟩
    exact C.principalLevel_max_succ_le j
      (C.conj_mem_principalLevel_succ_of_mem_N hE ht hreg h1 ha.2)
  lower j l hl := by
    have h1 := C.regularFiltration_inf_oppositeRadical_le j ⟨hl.1, hl.2⟩
    exact C.principalLevel_max_succ_le j
      (C.inv_conj_mem_principalLevel_succ_of_mem_oppositeRadical hE hsymm ht hreg h1 hl.2)

/-- The regular level of an embedded group, as a compact open level. -/
def regularCompactOpenLevel (hι : IsClosedEmbedding ι) : CompactOpenLevel G' where
  openSubgroup :=
    { toSubgroup := C.regularLevel.comap ι
      isOpen' := C.isOpen_regularLevel.preimage hι.continuous }
  isCompact := hι.isCompact_preimage (C.isCompact_regularFiltration 0)

@[simp] theorem regularCompactOpenLevel_subgroup (hι : IsClosedEmbedding ι) :
    (C.regularCompactOpenLevel hι).subgroup = C.regularLevel.comap ι := rfl

/-- The regular level of an embedded group satisfies the hypotheses of the elementary trace
formula for a regular diagonal element. -/
theorem isElementaryTraceLevel [IsTopologicalGroup G'] [T2Space G'] (hι : IsClosedEmbedding ι)
    (hE : C.IsEntrySupported ι E) (hsymm : ∀ w i j, E w i j → E w j i)
    (hfac : C.IsFactorClosed ι) (K : CompactOpenLevel G')
    (hK : K.subgroup = C.K.subgroup.comap ι) {t : G'} (ht : ι t ∈ C.T)
    (hreg : C.IsRegularFor E (ι t)) :
    Jacquet.IsElementaryTraceLevel K (C.regularCompactOpenLevel hι) (C.N.comap ι)
      (C.T.comap ι) (C.oppositeRadical.comap ι) t 1 := by
  let F := C.strictIwahoriFiltration hι hE hsymm hfac ht hreg
  have hcomm (m : G') (hm : ι m ∈ C.T) : t * m = m * t := by
    apply hι.injective
    rw [map_mul, map_mul]
    exact C.torus_commute ⟨ι t, ht⟩ ⟨ι m, hm⟩
  have hlevel1 : F.level 1 ≤ C.regularLevel.comap ι :=
    Subgroup.comap_mono (C.regularFiltration_le_regularLevel 1)
  have hJK : C.regularLevel.comap ι ≤ K.subgroup := by
    rw [hK, C.K_subgroup_eq]
    exact Subgroup.comap_mono C.regularLevel_le_principalLevel_zero
  have hlower (s : ℕ) : ∀ l ∈ F.level 0 ⊓ C.oppositeRadical.comap ι,
      (t ^ s)⁻¹ * l * t ^ s ∈ F.level s ⊓ C.oppositeRadical.comap ι := by
    induction s with
    | zero => intro l hl; simpa using hl
    | succ s ih =>
      intro l hl
      have h := ih l hl
      have he : (t ^ (s + 1))⁻¹ * l * t ^ (s + 1) = t⁻¹ * ((t ^ s)⁻¹ * l * t ^ s) * t := by
        group
      rw [he]
      refine ⟨F.lower s _ h, ?_⟩
      have hti : ι t⁻¹ ∈ C.T := by rw [map_inv]; exact inv_mem ht
      have h2 := C.conj_mem_oppositeRadical_of_mem_T hti h.2
      have he' : ι (t⁻¹ * ((t ^ s)⁻¹ * l * t ^ s) * t) =
          ι t⁻¹ * ι ((t ^ s)⁻¹ * l * t ^ s) * (ι t⁻¹)⁻¹ := by
        simp only [map_mul, map_inv, inv_inv]
      show ι _ ∈ C.oppositeRadical
      rw [he']
      exact h2
  refine ⟨hJK, ?_, ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- levi_eq
    apply le_antisymm (inf_le_inf_right _ hJK)
    rintro x ⟨hxK, hxT⟩
    refine ⟨?_, hxT⟩
    rw [hK, C.K_subgroup_eq] at hxK
    exact C.mem_regularLevel_of_isDiag hxK fun w => C.component_isDiag hxT w
  · -- factor
    intro k hk
    exact F.factor 0 k hk
  · -- upper
    intro u hu
    refine ⟨hlevel1 (F.upper 0 u hu), ?_⟩
    show ι (t * u * t⁻¹) ∈ C.N
    rw [map_mul, map_mul, map_inv]
    exact C.conj_mem_N_of_mem_T ht hu.2
  · -- levi
    intro m hm
    have he : t⁻¹ * m * t = m := by rw [mul_assoc, ← hcomm m hm.2, inv_mul_cancel_left]
    rw [he]
    exact hm
  · -- lower
    intro l hl
    have h := hlower 1 l hl
    rw [pow_one] at h
    exact ⟨hlevel1 h.1, h.2⟩
  · -- exhaust
    intro x hx
    obtain ⟨n, hn⟩ := C.exists_pow_conj_mem_principalLevel_one hE ht hreg hx
    exact ⟨n, C.principalLevel_one_le_regularLevel hn⟩
  · -- contract
    intro L
    obtain ⟨j, hj⟩ := F.cofinal L (L.isOpen.mem_nhds L.one_mem)
    exact ⟨j, fun l hl => hj (hlower j l hl).1⟩
  · -- doubleCoset
    have hMN : C.T.comap ι ≤ Subgroup.normalizer (C.N.comap ι : Set G') := by
      intro m hm
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have h : ι x ∈ C.N ↔ ι m * ι x * (ι m)⁻¹ ∈ C.N :=
        Subgroup.mem_normalizer_iff.mp (C.principalSeriesBorel.borel.normalizes hm) (ι x)
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using h
    have hTc : IsClosed (C.T.comap ι : Set G') :=
      C.principalSeriesBorel.borel.closed_M.preimage hι.continuous
    have hI : IsCompact (C.regularLevel.comap ι : Set G') := (C.regularCompactOpenLevel hι).isCompact
    have hM : IsCompact ((C.regularLevel.comap ι ⊓ C.T.comap ι : Subgroup G') : Set G') := by
      rw [Subgroup.coe_inf]
      exact hI.inter_right hTc
    have hD := F.doubleCoset_eq_twistedLeviSaturation hMN hI hM continuous_id
    change Langlands.BaseChange.elementarySupport _ _ _ _ = DoubleCoset.doubleCoset t
      (C.regularLevel.comap ι : Set G') (C.regularLevel.comap ι : Set G')
    rw [hD]
    ext x
    constructor
    · rintro ⟨k, hk, m, hm, rfl⟩
      refine ⟨k, hk, m, hm, ?_⟩
      rw [mul_assoc k⁻¹ t m, hcomm m hm.2, ← mul_assoc]
      rfl
    · rintro ⟨k, hk, m, hm, rfl⟩
      refine ⟨k, hk, m, hm, ?_⟩
      rw [mul_assoc k⁻¹ t m, hcomm m hm.2, ← mul_assoc]
      rfl
  · -- transporter
    intro k hk m hm m' hm' h
    have h' : m * t * k = k * (m' * t) := by
      rw [← h, MulAut.one_apply]
      group
    change ι k ∈ C.regularLevel
    rw [hK, C.K_subgroup_eq] at hk hm hm'
    refine C.mem_regularLevel_of_isDiag hk fun w i j hij => ?_
    by_cases hEij : E w i j
    · have hw := congrArg (fun g => (C.component w (ι g)).val) h'
      simp only [map_mul, Units.val_mul] at hw
      refine apply_eq_zero_of_diag_transporter (C.component_isDiag hm.2 w)
        (C.component_isDiag ht w) (C.component_isDiag hm'.2 w) hw ?_
      intro heq
      apply IsRegularFor.valuation_ne C hreg hsymm hEij hij
      have hv := congrArg (ValuativeRel.valuation (C.unitary.B w)) heq
      rw [map_mul, map_mul,
        valuation_diag_eq_one ((C.mem_principalLevel_iff 0 _).mp hm.1 w)
          (C.component_isDiag hm.2 w),
        valuation_diag_eq_one ((C.mem_principalLevel_iff 0 _).mp hm'.1 w)
          (C.component_isDiag hm'.2 w), one_mul, one_mul] at hv
      exact hv
    · exact hE k w i j hij hEij

/-- The full similitude group: its regular level satisfies the hypotheses of the elementary
trace formula for a diagonal element whose diagonal valuations strictly increase in every
coefficient factor. -/
theorem isElementaryTraceLevel_self {t : C.G} (ht : t ∈ C.T)
    (hreg : C.IsRegularFor (fun _ _ _ => True) t) :
    Jacquet.IsElementaryTraceLevel C.K
      (C.regularCompactOpenLevel (ι := MonoidHom.id C.G) IsClosedEmbedding.id)
      C.N C.T C.oppositeRadical t 1 := by
  have h := C.isElementaryTraceLevel (ι := MonoidHom.id C.G) (E := fun _ _ _ => True)
    IsClosedEmbedding.id (fun _ _ _ _ _ hE => absurd trivial hE) (fun _ _ _ _ => trivial)
    (fun _ l d u _ _ _ _ => ⟨⟨l, rfl⟩, ⟨d, rfl⟩, ⟨u, rfl⟩⟩) C.K
    (Subgroup.comap_id _).symm ht hreg
  simpa only [Subgroup.comap_id] using h

end EmbeddedLevels

end Langlands.BaseChange.Unitary.SimilitudeModel

namespace Langlands.Jacquet.IsElementaryTraceLevel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The support of an elementary function is open once a factorized level computes it: it is
the union of the twisted `K`-conjugates of the open double coset `J t J`. -/
theorem isOpen_elementarySupport {K J : CompactOpenLevel G} {N M Nbar : Subgroup G} {t : G}
    {σ : MulAut G} (h : IsElementaryTraceLevel K J N M Nbar t σ) :
    IsOpen (BaseChange.elementarySupport K M t σ) := by
  set D := BaseChange.elementarySupport J M t σ with hD
  have hDopen : IsOpen D := by
    rw [hD, h.doubleCoset, DoubleCoset.doubleCoset]
    exact (J.openSubgroup.isOpen.mul_right).mul_right
  have heq : BaseChange.elementarySupport K M t σ =
      ⋃ k ∈ K.subgroup, (fun x => k⁻¹ * x * σ k) '' D := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨k, hk, m, hm, rfl⟩
      refine ⟨k, hk, 1⁻¹ * m * t * σ 1, ⟨1, J.subgroup.one_mem, m, ?_, rfl⟩, ?_⟩
      · rw [h.levi_eq]
        exact hm
      · simp [mul_assoc]
    · rintro ⟨k, hk, _, ⟨j, hj, m, hm, rfl⟩, rfl⟩
      refine ⟨j * k, K.subgroup.mul_mem (h.le hj) hk, m, ?_, ?_⟩
      · rw [← h.levi_eq]
        exact hm
      · simp only [map_mul, mul_inv_rev, mul_assoc]
  rw [heq]
  refine isOpen_biUnion fun k _ => ?_
  exact ((isOpenMap_mul_right (σ k)).comp (isOpenMap_mul_left k⁻¹)) D hDopen

end Langlands.Jacquet.IsElementaryTraceLevel
