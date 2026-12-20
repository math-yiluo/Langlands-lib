import Langlands.Endoscopy.Weighted.DiagramCartan
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Evaluating the inverse diagram map on characters: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection Langlands.Ngo.Nonstandard
open scoped TensorProduct

namespace DiagramCartanProof

/-! ### Evaluation of scalar extensions on characters -/

section Evaluation

variable (K : Type) [Field K]

theorem toralPoint_tmul (D : BasedDatum.{0,0,0}) (r : K) (y : D.Y) (χ : D.X) :
    diagramToralPoint D K (r ⊗ₜ[ℤ] y) χ = r * (D.datum.toLinearMap χ y : K) := by
  change r • (algebraMap ℤ K (D.datum.toLinearMap χ y)) = _
  rw [algebraMap_int_eq, eq_intCast, smul_eq_mul]

theorem centerPoint_tmul (G : BasedDatum.{0,0,0}) (r : K) (b : centralLattice G)
    (ξ : Module.Dual ℤ (centralLattice G)) :
    diagramCenterPoint G K (r ⊗ₜ[ℤ] b) ξ = r * (ξ b : K) := by
  change r • (algebraMap ℤ K (ξ b)) = _
  rw [algebraMap_int_eq, eq_intCast, smul_eq_mul]

end Evaluation

/-! ### The transpose on characters -/

section Transpose

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

/-- The perfect pairing identifies characters with integral linear forms on cocharacters. -/
def charEquiv (H : BasedDatum.{0,0,0}) : H.X ≃ₗ[ℤ] Module.Dual ℤ H.Y :=
  LinearEquiv.ofBijective H.datum.toLinearMap (LinearMap.IsPerfPair.bijective_left _)

theorem charEquiv_apply (H : BasedDatum.{0,0,0}) (x : H.X) :
    charEquiv H x = H.datum.toLinearMap x := rfl

/-- The integral map `a ↦ π (f (h a))` from the barred endoscopic torus. -/
def barredMap (C : DiagramAmbient P H G) : H.Y →ₗ[ℤ] D'.Y :=
  T.π.toIntLinearMap ∘ₗ T.f.toIntLinearMap ∘ₗ C.h.toLinearMap

/-- The integral map `b ↦ π (g b)` from the connected centre of the ambient barred group. -/
def centralMap (C : DiagramAmbient P H G) : centralLattice G →ₗ[ℤ] D'.Y :=
  T.π.toIntLinearMap ∘ₗ C.g ∘ₗ (centralLattice G).subtype

/-- The transpose of `(a, b) ↦ π (f (h a) + g b)` on characters. -/
def transpose (C : DiagramAmbient P H G) :
    D'.X →+ H.X × Module.Dual ℤ (centralLattice G) :=
  AddMonoidHom.mk' (fun χ => ((charEquiv H).symm ((D'.datum.toLinearMap χ).comp (barredMap C)),
      (D'.datum.toLinearMap χ).comp (centralMap C))) (by
    intro χ χ'
    simp only [map_add, LinearMap.add_comp, Prod.mk_add_mk])

theorem transpose_spec (C : DiagramAmbient P H G) : IsDiagramTranspose C (transpose C) := by
  intro χ a b
  have h := (charEquiv H).apply_symm_apply ((D'.datum.toLinearMap χ).comp (barredMap C))
  rw [charEquiv_apply] at h
  simp only [transpose, AddMonoidHom.mk'_apply, h]
  simp [barredMap, centralMap, map_add]

theorem transpose_unique {C : DiagramAmbient P H G}
    {φ φ' : D'.X →+ H.X × Module.Dual ℤ (centralLattice G)}
    (h : IsDiagramTranspose C φ) (h' : IsDiagramTranspose C φ') : φ = φ' := by
  refine AddMonoidHom.ext fun χ => Prod.ext ?_ ?_
  · refine (LinearMap.IsPerfPair.bijective_left H.datum.toLinearMap).injective
      (LinearMap.ext fun a => ?_)
    have e := h χ a 0
    have e' := h' χ a 0
    simp only [ZeroMemClass.coe_zero, map_zero, add_zero] at e e'
    rw [← e, ← e']
  · refine LinearMap.ext fun b => ?_
    have e := h χ 0 b
    have e' := h' χ 0 b
    simp only [map_zero, zero_add] at e e'
    rw [← e, ← e']

theorem existsUnique_transpose (C : DiagramAmbient P H G) :
    ∃! φ, IsDiagramTranspose C φ :=
  ⟨transpose C, transpose_spec C, fun _ hφ => transpose_unique hφ (transpose_spec C)⟩

end Transpose

/-! ### The character form of the diagram identity -/

section Character

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (K : Type) [Field K]

theorem second_eq (C : DiagramAmbient P H G) (x : K ⊗[ℤ] B.Y)
    (w : DiagramCenter K H × DiagramCenter K G) :
    T.π.toIntLinearMap.baseChange K (C.g.baseChange K (diagramSecondCoordinates K C (x, w))) =
      (barredMap C).baseChange K (diagramBarredCoordinates K C (x, w.1)) +
        (centralMap C).baseChange K w.2 := by
  obtain ⟨u, v⟩ := w
  have h₁ : ∀ x : K ⊗[ℤ] B.Y,
      T.π.toIntLinearMap.baseChange K (C.g.baseChange K
        ((C.e.comp T.e₂.toIntLinearMap).baseChange K x)) =
      (barredMap C).baseChange K
        ((C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap).baseChange K x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r y => simp [LinearMap.baseChange_tmul, barredMap, C.lift]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h₂ : ∀ u : DiagramCenter K H,
      T.π.toIntLinearMap.baseChange K (C.g.baseChange K
        ((C.e.comp (C.h.toLinearMap.comp (centralLattice H).subtype)).baseChange K u)) =
      (barredMap C).baseChange K ((centralLattice H).subtype.baseChange K u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul r y => simp [LinearMap.baseChange_tmul, barredMap, C.lift]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h₃ : ∀ v : DiagramCenter K G,
      T.π.toIntLinearMap.baseChange K (C.g.baseChange K
        ((centralLattice G).subtype.baseChange K v)) = (centralMap C).baseChange K v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul r y => simp [LinearMap.baseChange_tmul, centralMap]
    | add a b ha hb => simp only [map_add, ha, hb]
  simp only [diagramSecondCoordinates, diagramCentralSum, diagramBarredCoordinates,
    LinearMap.coprod_apply, map_add, h₁, h₂, h₃, add_assoc]

variable {K}

theorem eval_barred {C : DiagramAmbient P H G}
    {φ : D'.X →+ H.X × Module.Dual ℤ (centralLattice G)} (hφ : IsDiagramTranspose C φ)
    (a : K ⊗[ℤ] H.Y) (χ : D'.X) :
    diagramToralPoint D' K ((barredMap C).baseChange K a) χ =
      diagramToralPoint H K a (φ χ).1 := by
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
    have e := hφ χ a 0
    simp only [ZeroMemClass.coe_zero, map_zero, add_zero] at e
    rw [LinearMap.baseChange_tmul, toralPoint_tmul, toralPoint_tmul, ← e]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem eval_central {C : DiagramAmbient P H G}
    {φ : D'.X →+ H.X × Module.Dual ℤ (centralLattice G)} (hφ : IsDiagramTranspose C φ)
    (v : DiagramCenter K G) (χ : D'.X) :
    diagramToralPoint D' K ((centralMap C).baseChange K v) χ =
      diagramCenterPoint G K v (φ χ).2 := by
  induction v using TensorProduct.inductionOn with
  | tmul r b =>
    have e := hφ χ 0 b
    simp only [map_zero, zero_add] at e
    rw [LinearMap.baseChange_tmul, toralPoint_tmul, centerPoint_tmul, ← e]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem character_eq {C : DiagramAmbient P H G} {s : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z)
    {φ : D'.X →+ H.X × Module.Dual ℤ (centralLattice G)} (hφ : IsDiagramTranspose C φ)
    (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D') :
    diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) =
      ((diagramToralPoint H K (diagramBarredCoordinates K C (s x, (z y).1))).coprod
        (diagramCenterPoint G K (z y).2)).comp φ.toIntLinearMap := by
  rw [← hs x y, second_eq]
  refine LinearMap.ext fun χ => ?_
  rw [map_add, LinearMap.add_apply, eval_barred hφ, eval_central hφ]
  rfl

end Character

/-! ### The two character indices -/

section Indices

/-- Every rational vector has a nonzero integral multiple in the integral lattice. -/
theorem exists_den {N : Type*} [AddCommGroup N] (v : ℚ ⊗[ℤ] N) :
    ∃ d : ℕ, d ≠ 0 ∧ d • v ∈ LinearMap.range (ratMap N) := by
  induction v using TensorProduct.inductionOn with
  | tmul q y =>
    refine ⟨q.den, q.den_nz, q.num • y, ?_⟩
    change (1 : ℚ) ⊗ₜ[ℤ] (q.num • y) = q.den • (q ⊗ₜ[ℤ] y)
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one,
      nsmul_eq_mul, Rat.den_mul_eq_num]
  | add v w hv hw =>
    obtain ⟨d, hd, hv⟩ := hv
    obtain ⟨d', hd', hw⟩ := hw
    refine ⟨d * d', mul_ne_zero hd hd', ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact nsmul_mem hv _
    · rw [mul_smul]
      exact nsmul_mem hw _

/-- A rational linear map between rationalized lattices becomes integral after
multiplication by a nonzero integer. -/
theorem exists_multiple {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
    (e : ℚ ⊗[ℤ] M →ₗ[ℚ] ℚ ⊗[ℤ] N) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ m, n • e (ratMap M m) ∈ LinearMap.range (ratMap N) := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ M).FG)
  choose d hd hdm using fun x : S => exists_den (e (ratMap M x))
  refine ⟨∏ x, d x, Finset.prod_ne_zero_iff.mpr fun x _ => hd x, fun m => ?_⟩
  let F : M →ₗ[ℤ] ℚ ⊗[ℤ] N := (∏ x, d x) • ((e.restrictScalars ℤ).comp (ratMap M))
  have hle : Submodule.span ℤ (S : Set M) ≤ (LinearMap.range (ratMap N)).comap F := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨k, hk⟩ : d ⟨x, hx⟩ ∣ ∏ t, d t := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
    change (∏ t, d t) • e (ratMap M x) ∈ LinearMap.range (ratMap N)
    rw [hk, mul_comm, mul_smul]
    exact nsmul_mem (hdm ⟨x, hx⟩) k
  have hm : m ∈ Submodule.span ℤ (S : Set M) := by
    rw [hS]
    exact Submodule.mem_top
  exact hle hm

theorem range_fg {M V : Type*} [AddCommGroup M] [Module.Finite ℤ M] [AddCommGroup V]
    (f : M →+ V) : f.range.FG := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  exact (AddGroup.fg_iff_addSubgroup_fg f.range).mp inferInstance

theorem relIndex_ne_zero_of_nsmul {V : Type*} [AddCommGroup V] {L L' : AddSubgroup V}
    (hL : L.FG) {n : ℕ} (hn : n ≠ 0) (h : ∀ v ∈ L, n • v ∈ L') : L'.relIndex L ≠ 0 := by
  have := AddSubgroup.isFiniteRelIndex_map_nsmulAddMonoidHom_of_fg hL hn
  have := AddSubgroup.isFiniteRelIndex_of_le_left (H := L.map (nsmulAddMonoidHom n)) (K := L') L
    (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)
  exact AddSubgroup.relIndex_ne_zero

variable {A B : BasedDatum}

theorem firstIndex_ne_zero (ψ : Isogeny A B) : firstIndex ψ ≠ 0 := by
  obtain ⟨n, hn, h⟩ := exists_multiple ψ.pull.symm.toLinearMap
  unfold firstIndex firstLattice secondLattice
  refine relIndex_ne_zero_of_nsmul (range_fg _) hn ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := h y
  refine ⟨x, ?_⟩
  change ψ.pull (ratMap B.X x) = n • ratMap A.X y
  rw [hx]
  simp

theorem secondIndex_ne_zero (ψ : Isogeny A B) : secondIndex ψ ≠ 0 := by
  obtain ⟨n, hn, h⟩ := exists_multiple ψ.pull.toLinearMap
  unfold secondIndex firstLattice secondLattice
  refine relIndex_ne_zero_of_nsmul (range_fg _) hn ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h x
  exact ⟨y, hy⟩

/-- Both character indices and two are invertible in a field of characteristic zero. -/
theorem toralUnits (ψ : Isogeny A B) (K : Type*) [Field K] [CharZero K] : ToralUnits ψ K :=
  ⟨isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (firstIndex_ne_zero ψ)),
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (secondIndex_ne_zero ψ)),
    isUnit_iff_ne_zero.mpr two_ne_zero⟩

end Indices

/-! ### Weyl orbits under the toral transport -/

section Orbits

variable {A B : BasedDatum} {ψ : Isogeny A B} {K : Type*} [Field K]

/-- The rational pullback intertwines an automorphism of each character lattice. -/
def Intertwines (ψ : Isogeny A B) (a : A.X ≃ₗ[ℤ] A.X) (b : B.X ≃ₗ[ℤ] B.X) : Prop :=
  ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x)

theorem intertwines_one (ψ : Isogeny A B) : Intertwines ψ 1 1 := by
  intro x
  rw [LinearEquiv.baseChange_one, LinearEquiv.baseChange_one]
  rfl

theorem Intertwines.mul {a c : A.X ≃ₗ[ℤ] A.X} {b d : B.X ≃ₗ[ℤ] B.X}
    (h : Intertwines ψ a b) (k : Intertwines ψ c d) : Intertwines ψ (a * c) (b * d) := by
  intro x
  rw [LinearEquiv.baseChange_mul, LinearEquiv.baseChange_mul,
    LinearEquiv.mul_apply, LinearEquiv.mul_apply, k, h]

theorem Intertwines.inv {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (h : Intertwines ψ a b) : Intertwines ψ a⁻¹ b⁻¹ := by
  intro x
  rw [LinearEquiv.baseChange_inv, LinearEquiv.baseChange_inv]
  apply (a.baseChange ℤ ℚ _ _).injective
  rw [h, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, mul_inv_cancel]
  rfl

theorem partner_closure {G H : Type*} [Group G] [Group H]
    (S : Set G) (T : Set H) (R : G → H → Prop)
    (hone : R 1 1)
    (hmul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d))
    (hinv : ∀ {a b}, R a b → R a⁻¹ b⁻¹)
    (hgen : ∀ a ∈ S, ∃ b ∈ T, R a b)
    (a : G) (ha : a ∈ Subgroup.closure S) : ∃ b ∈ Subgroup.closure T, R a b := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b, hb, h⟩ := hgen a ha
    exact ⟨b, Subgroup.subset_closure hb, h⟩
  | one => exact ⟨1, one_mem _, hone⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨b, hb, hr⟩ := hx
    obtain ⟨d, hd, hs⟩ := hy
    exact ⟨b * d, mul_mem hb hd, hmul hr hs⟩
  | inv _ _ hx =>
    obtain ⟨b, hb, hr⟩ := hx
    exact ⟨b⁻¹, inv_mem hb, hinv hr⟩

variable (σ : B.I ≃ A.I) (hσ : ∀ j, MatchesRootLine ψ (σ j) j)
include hσ

theorem partner_first (a : A.X ≃ₗ[ℤ] A.X) (ha : a ∈ leviWeyl A Set.univ) :
    ∃ b ∈ leviWeyl B Set.univ, Intertwines ψ a b := by
  unfold leviWeyl at ha ⊢
  refine partner_closure _ _ (Intertwines ψ) (intertwines_one ψ) Intertwines.mul
    Intertwines.inv ?_ a ha
  rintro _ ⟨i, -, rfl⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  exact ⟨_, ⟨j, Set.mem_univ _, rfl⟩, reflectionComparison ψ _ _ (hσ j)⟩

theorem partner_second (b : B.X ≃ₗ[ℤ] B.X) (hb : b ∈ leviWeyl B Set.univ) :
    ∃ a ∈ leviWeyl A Set.univ, Intertwines ψ a b := by
  unfold leviWeyl at hb ⊢
  refine partner_closure _ _ (fun b a => Intertwines ψ a b) (intertwines_one ψ)
    (fun h k => Intertwines.mul h k) (fun h => Intertwines.inv h) ?_ b hb
  rintro _ ⟨j, -, rfl⟩
  exact ⟨_, ⟨σ j, Set.mem_univ _, rfl⟩, reflectionComparison ψ _ _ (hσ j)⟩

omit hσ in
theorem transport_weylPoint (h : ToralUnits ψ K) (X : ToralPoint A K)
    {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X} (hab : Intertwines ψ a b) :
    toralTransport ψ K h (weylPoint a X) = weylPoint b (toralTransport ψ K h X) :=
  toralTransport_comp h X a⁻¹ b⁻¹ hab.inv

theorem transport_orbit_iff (h : ToralUnits ψ K) (X X' : ToralPoint A K) :
    toralOrbit Set.univ X = toralOrbit Set.univ X' ↔
      toralOrbit Set.univ (toralTransport ψ K h X) =
        toralOrbit Set.univ (toralTransport ψ K h X') := by
  rw [toralOrbit_eq_iff, toralOrbit_eq_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := partner_first σ hσ a ha
    exact ⟨b, hb, (transport_weylPoint h X hab).symm⟩
  · rintro ⟨b, hb, hbe⟩
    obtain ⟨a, ha, hab⟩ := partner_second σ hσ b hb
    refine ⟨a, ha, (toralTransport ψ K h).injective ?_⟩
    rw [transport_weylPoint h X hab, hbe]

end Orbits

/-! ### The semisimple block -/

section Semisimple

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- The splitting at `y = 0` inverts the integral comparison on the semisimple summands. -/
theorem split_zero {C : DiagramAmbient P H G} {s : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z) (x : K ⊗[ℤ] A.Y) :
    (T.π.comp (T.f.comp T.e₂)).toIntLinearMap.baseChange K (s x) =
      T.e₁.toIntLinearMap.baseChange K x := by
  have h := hs x 0
  simp only [diagramSecondCoordinates, diagramFirstCoordinates, LinearMap.coprod_apply,
    map_zero, add_zero] at h
  rw [← h]
  generalize s x = w
  induction w using TensorProduct.inductionOn with
  | tmul r y => simp [LinearMap.baseChange_tmul, C.lift]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem s_coroot {C : DiagramAmbient P H G} {s : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z) (i : A.I) :
    s ((1 : K) ⊗ₜ[ℤ] A.datum.coroot i) =
      (P.multiplier i : K)⁻¹ • ((1 : K) ⊗ₜ[ℤ] B.datum.coroot (P.matchRoot i)) := by
  have hinj := DiagramCentersProof.baseChange_injective K
    (T.π.comp (T.f.comp T.e₂)).toIntLinearMap (DiagramIsogeny.second_injective T)
  apply hinj
  have hm : (P.multiplier i : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (DiagramCentersProof.multiplier_pos P i).ne'
  rw [split_zero hs, map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  have hc := DiagramCentersProof.coroot_image T P i
  change (1 : K) ⊗ₜ[ℤ] T.e₁ (A.datum.coroot i) =
    (P.multiplier i : K)⁻¹ • (1 : K) ⊗ₜ[ℤ] T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i))))
  rw [hc, DiagramCentersProof.one_tmul_nsmul, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- The integral form of the comparison of pairings on a coroot. -/
theorem pairing_coroot {ψ : Isogeny A B} (hψ : IsDiagramIsogeny P ψ) {n : ℕ}
    {f : B.X →ₗ[ℤ] A.X} (hf : ∀ x, ratMap A.X (f x) = n • ψ.pull (ratMap B.X x))
    (i : A.I) (χ : B.X) :
    (A.datum.toLinearMap (f χ) (A.datum.coroot i) : K) =
      n * ((P.multiplier i : K)⁻¹ *
        (B.datum.toLinearMap χ (B.datum.coroot (P.matchRoot i)) : K)) := by
  have hQ : (A.datum.toLinearMap (f χ) (A.datum.coroot i) : ℚ) =
      n * ((P.multiplier i : ℚ)⁻¹ *
        (B.datum.toLinearMap χ (B.datum.coroot (P.matchRoot i)) : ℚ)) := by
    rw [← DiagramIsogeny.pairing_ratMap, hf, map_nsmul, LinearMap.smul_apply, ψ.transpose,
      hψ.push, map_smul, smul_eq_mul, DiagramIsogeny.pairing_ratMap, nsmul_eq_mul]
  have hK := congrArg (fun q : ℚ => (q : K)) hQ
  push_cast at hK
  exact hK

/-- After evaluation on characters, the splitting is the toral transport. -/
theorem toralPoint_s {C : DiagramAmbient P H G} {s : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z) (hA : DiagramSemisimple A)
    {ψ : Isogeny A B} (hψ : IsDiagramIsogeny P ψ) (h : ToralUnits ψ K) (x : K ⊗[ℤ] A.Y) :
    diagramToralPoint B K (s x) = toralTransport ψ K h (diagramToralPoint A K x) := by
  have hlin : (diagramToralPoint B K).comp s.toLinearMap =
      (toralTransport ψ K h).toLinearMap.comp (diagramToralPoint A K) := by
    refine LinearMap.ext_on_range (v := fun i => (1 : K) ⊗ₜ[ℤ] A.datum.coroot i)
      (Submodule.eq_top_iff'.mpr (DiagramCentersProof.mem_span_coroots K hA)) fun i => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [s_coroot hs i]
    refine LinearMap.ext fun χ => ?_
    obtain ⟨f, _, hf, _⟩ := clearedCharacterMaps ψ
    have hn : ((firstIndex ψ * secondIndex ψ : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_mul]
      exact (h.1.mul h.2.1).ne_zero
    have he : (firstIndex ψ * secondIndex ψ) • toralTransport ψ K h
        (diagramToralPoint A K ((1 : K) ⊗ₜ[ℤ] A.datum.coroot i)) χ =
        diagramToralPoint A K ((1 : K) ⊗ₜ[ℤ] A.datum.coroot i) (f χ) := by
      rw [← map_nsmul]
      exact toralTransport_eval h _ (by rw [map_nsmul, map_nsmul, hf])
    rw [toralPoint_tmul, one_mul, pairing_coroot (K := K) hψ hf i χ, nsmul_eq_mul] at he
    rw [map_smul, LinearMap.smul_apply, toralPoint_tmul, one_mul, smul_eq_mul]
    exact (mul_left_cancel₀ hn he).symm
  exact LinearMap.congr_fun hlin x

end Semisimple

end DiagramCartanProof

open DiagramCartanProof in
/-- Evaluation of the inverse diagram map on characters, and the comparison of
regularity and Weyl orbits on the semisimple summands. -/
theorem diagramCartan : DiagramCartanStatement := by
  intro D D' E A B H G T P C hA hB ψ hψ K _ _ s z hs
  have hU : ToralUnits ψ K := toralUnits ψ K
  have hT := fun h => toralPoint_s hs hA hψ h
  have hR : ∀ i x, diagramToralPoint B K (s x) (B.datum.root (P.matchRoot i)) =
      (P.multiplier i : K)⁻¹ * diagramToralPoint A K x (A.datum.root i) := by
    intro i x
    have hm : (P.multiplier i : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (DiagramCentersProof.multiplier_pos P i).ne'
    have hmq : (P.multiplier i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (DiagramCentersProof.multiplier_pos P i).ne'
    have he := toralTransport_eval hU (diagramToralPoint A K x)
      (x := P.multiplier i • B.datum.root (P.matchRoot i)) (y := A.datum.root i)
      (by rw [map_nsmul, map_nsmul, hψ.pull i, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        mul_inv_cancel₀ hmq, one_smul])
    rw [map_nsmul, nsmul_eq_mul, ← hT hU] at he
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  refine ⟨existsUnique_transpose C, fun φ hφ x y => character_eq hs hφ x y, hU, hT, hR,
    fun x => ?_, fun x x' => ?_⟩
  · unfold ToralRegular
    rw [P.matchRoot.surjective.forall]
    refine forall_congr' fun i => ?_
    rw [hR, mul_ne_zero_iff, and_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr
      (DiagramCentersProof.multiplier_pos P i).ne'))]
  · obtain ⟨σ, hσ⟩ := exists_matching_lines ψ
    rw [hT hU, hT hU]
    exact transport_orbit_iff σ hσ hU _ _

end Langlands.Endoscopy.Weighted
