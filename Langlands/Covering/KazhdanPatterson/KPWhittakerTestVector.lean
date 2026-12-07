import Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPSimpleTestVector
import Langlands.Covering.KazhdanPatterson.KPRankOneComparison

/-! # Test vectors separating the Jacquet integrals -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Topology

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent weylLong permutation)
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Functions supported on a double coset -/

section Cell

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (P : Subgroup G) (ρ : Representation ℂ P V) (x₀ : G) (L : Subgroup G) (v : V)

open Classical in
/-- The function on the double coset `P x₀ L` taking `p x₀ l` to `ρ(p) v`, extended by zero. -/
def parabolicCellFunction (y : G) : V :=
  if h : ∃ p : P, ∃ l ∈ L, y = p * x₀ * l then ρ h.choose v else 0

variable {P ρ x₀ L v}

/-- On the double coset the cell function takes the value `ρ(p) v` at `p x₀ l`, provided `v` is
fixed by the elements of `P ∩ x₀ L x₀⁻¹`. -/
theorem parabolicCellFunction_eq (hv : ∀ p : P, x₀⁻¹ * p * x₀ ∈ L → ρ p v = v) (p : P) {l : G}
    (hl : l ∈ L) : parabolicCellFunction P ρ x₀ L v (p * x₀ * l) = ρ p v := by
  have h : ∃ p' : P, ∃ l' ∈ L, (p : G) * x₀ * l = p' * x₀ * l' := ⟨p, l, hl, rfl⟩
  rw [parabolicCellFunction, dite_eq_left h]
  have hspec := h.choose_spec
  generalize h.choose = q at hspec ⊢
  obtain ⟨l', hl', he⟩ := hspec
  have hmem : x₀⁻¹ * ((q⁻¹ * p : P) : G) * x₀ ∈ L := by
    have heq : x₀⁻¹ * ((q⁻¹ * p : P) : G) * x₀ = l' * l⁻¹ := by
      calc x₀⁻¹ * ((q⁻¹ * p : P) : G) * x₀
          = x₀⁻¹ * (q : G)⁻¹ * ((p : G) * x₀ * l) * l⁻¹ := by
            rw [Subgroup.coe_mul, Subgroup.coe_inv]; group
        _ = x₀⁻¹ * (q : G)⁻¹ * ((q : G) * x₀ * l') * l⁻¹ := by rw [he]
        _ = l' * l⁻¹ := by group
    rw [heq]
    exact L.mul_mem hl' (L.inv_mem hl)
  calc ρ q v = ρ q (ρ (q⁻¹ * p) v) := by rw [hv _ hmem]
    _ = ρ p v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- Off the double coset the cell function vanishes. -/
theorem parabolicCellFunction_eq_zero {y : G} (hy : ¬∃ p : P, ∃ l ∈ L, y = p * x₀ * l) :
    parabolicCellFunction P ρ x₀ L v y = 0 := by
  rw [parabolicCellFunction, dite_eq_right hy]

/-- The cell function is covariant under left translation by `P`. -/
theorem parabolicCellFunction_mul (hv : ∀ p : P, x₀⁻¹ * p * x₀ ∈ L → ρ p v = v) (p : P) (y : G) :
    parabolicCellFunction P ρ x₀ L v (p * y) = ρ p (parabolicCellFunction P ρ x₀ L v y) := by
  by_cases h : ∃ p' : P, ∃ l ∈ L, y = p' * x₀ * l
  · obtain ⟨p', l, hl, rfl⟩ := h
    rw [show (p : G) * (p' * x₀ * l) = ((p * p' : P) : G) * x₀ * l by
        rw [Subgroup.coe_mul]; group,
      parabolicCellFunction_eq hv _ hl, parabolicCellFunction_eq hv _ hl, map_mul, Module.End.mul_apply]
  · have h' : ¬∃ p' : P, ∃ l ∈ L, (p : G) * y = p' * x₀ * l := by
      rintro ⟨p', l, hl, he⟩
      refine h ⟨p⁻¹ * p', l, hl, ?_⟩
      calc y = (p : G)⁻¹ * ((p : G) * y) := by group
        _ = ((p⁻¹ * p' : P) : G) * x₀ * l := by
          rw [he, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [parabolicCellFunction_eq_zero h', parabolicCellFunction_eq_zero h, map_zero]

/-- The cell function is invariant under right translation by `L`. -/
theorem parabolicCellFunction_mul_right (hv : ∀ p : P, x₀⁻¹ * p * x₀ ∈ L → ρ p v = v) {k : G}
    (hk : k ∈ L) (y : G) : parabolicCellFunction P ρ x₀ L v (y * k) = parabolicCellFunction P ρ x₀ L v y := by
  by_cases h : ∃ p' : P, ∃ l ∈ L, y = p' * x₀ * l
  · obtain ⟨p', l, hl, rfl⟩ := h
    rw [mul_assoc _ l k, parabolicCellFunction_eq hv _ (L.mul_mem hl hk), parabolicCellFunction_eq hv _ hl]
  · have h' : ¬∃ p' : P, ∃ l ∈ L, y * k = p' * x₀ * l := by
      rintro ⟨p', l, hl, he⟩
      refine h ⟨p', l * k⁻¹, L.mul_mem hl (L.inv_mem hk), ?_⟩
      calc y = y * k * k⁻¹ := by group
        _ = (p' : G) * x₀ * (l * k⁻¹) := by rw [he]; group
    rw [parabolicCellFunction_eq_zero h', parabolicCellFunction_eq_zero h]

end Cell

/-! ### The opposite big cell -/

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by the long Weyl element takes lower triangular matrices to upper triangular
ones. -/
theorem weylLong_conj_mem_parabolic {x : GeneralLinear (m + 1) F}
    (hx : x ∈ (singletons (m + 1)).oppositeParabolic F) :
    weylLong (m + 1) F * x * weylLong (m + 1) F ∈ (singletons (m + 1)).parabolic F := by
  rw [BlockShape.singletons_mem_parabolic_iff]
  intro i j hij
  rw [BlockShape.mem_oppositeParabolic_iff] at hx
  have h := hx i.rev j.rev 0 0 (Fin.rev_lt_rev.mpr hij)
  rw [BlockShape.singletons_index, BlockShape.singletons_index] at h
  rw [GeneralLinear.weylLong_conjugate_entry]
  exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating by a lift of the longest permutation matrix conjugates the projection by the long
Weyl element. -/
theorem projection_conj_of_weylLong {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F Fin.revPerm) (x : σ.Extension) :
    projection σ (g⁻¹ * x * g) = weylLong (m + 1) F * projection σ x * weylLong (m + 1) F := by
  rw [map_mul, map_mul, map_inv, hg]
  change (weylLong (m + 1) F)⁻¹ * _ * weylLong (m + 1) F = _
  rw [GeneralLinear.weylLong_inv]

/-- An element of the lifted upper unipotent group whose conjugate by a lift of the longest
permutation matrix lies in the lifted upper triangular group is trivial. -/
theorem eq_one_of_conj_mem_kpBorel {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F Fin.revPerm) {z : σ.Extension}
    (hz : z ∈ kpWhittakerSubgroup σ D hn) (hgz : g⁻¹ * z * g ∈ kpBorel σ) : z = 1 := by
  have hq := kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hz
  have hup := isUpperTriangular_of_mem_kpBorel hgz
  rw [projection_conj_of_weylLong hg] at hup
  obtain ⟨hlow, hdiag⟩ := (GeneralLinear.mem_upperUnipotent_iff (m + 1) F _).mp hq
  have h1 : projection σ z = 1 := by
    apply Units.ext
    rw [Units.val_one]
    refine GeneralLinear.matrix_eq_one_of_triangular (fun i j hij => hlow i j hij)
      (fun i j hij => ?_) hdiag
    have hij' : i < j := hij
    have h := @hup i.rev j.rev (Fin.rev_lt_rev.mpr hij')
    rw [GeneralLinear.weylLong_conjugate_entry, Fin.rev_rev, Fin.rev_rev] at h
    exact h
  have h2 := kpUpperUnipotentLift_projection σ D hn hz hq
  have h3 : (⟨projection σ z, hq⟩ : upperUnipotent (m + 1) F) = 1 := Subtype.ext h1
  rw [← h2, h3, map_one]

/-- The double coset `B̃ g⁻¹ L` of a good level `L` meets `g⁻¹` times the lifted upper unipotent
group only in `g⁻¹ L`: if `g⁻¹ u = p g⁻¹ l` with `u` in the lifted upper unipotent group, `p` in
the lifted upper triangular group and `l ∈ L`, then `u ∈ L`. -/
theorem mem_kpLevelSubgroup_of_eq {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F Fin.revPerm) {a : ℕ}
    (ha : IsKPGoodLevel σ D hn a) {u p l : σ.Extension} (hu : u ∈ kpWhittakerSubgroup σ D hn)
    (hp : p ∈ kpBorel σ) (hl : l ∈ kpLevelSubgroup σ D a) (h : g⁻¹ * u = p * g⁻¹ * l) :
    u ∈ kpLevelSubgroup σ D a := by
  obtain ⟨l₁, ⟨-, hl₁⟩, t, ⟨-, ht⟩, w, ⟨hwL, hw⟩, rfl⟩ := IsKPGoodLevel.factor σ D hn ha ∅ l hl
  rw [kpStandardLevi_empty] at ht
  rw [kpStandardUnipotent_empty] at hw
  obtain ⟨l', rfl⟩ := hl₁
  have hq₁ : projection σ (kpOppositeBlockSplitting σ hn ∅ l') ∈
      (singletons (m + 1)).oppositeParabolic F := by
    rw [projection_kpOppositeBlockSplitting]
    have h' : ∀ x : GeneralLinear (m + 1) F,
        x ∈ (kpRootShape (m + 1) ∅).oppositeUnipotentSubgroup F →
          x ∈ (singletons (m + 1)).oppositeParabolic F := by
      rw [kpRootShape_empty]
      exact fun x hx => BlockShape.oppositeUnipotentSubgroup_le_oppositeParabolic _ _ hx
    exact h' _ l'.property
  have hqt : projection σ t ∈ (singletons (m + 1)).oppositeParabolic F :=
    BlockShape.leviSubgroup_le_oppositeParabolic _ _ ht
  have hB : g⁻¹ * (kpOppositeBlockSplitting σ hn ∅ l' * t) * g ∈ kpBorel σ := by
    rw [kpBorel, Subgroup.mem_comap, projection_conj_of_weylLong hg, map_mul]
    exact weylLong_conj_mem_parabolic (Subgroup.mul_mem _ hq₁ hqt)
  have hz : g⁻¹ * (u * w⁻¹) * g ∈ kpBorel σ := by
    have heq : g⁻¹ * (u * w⁻¹) * g =
        p * (g⁻¹ * (kpOppositeBlockSplitting σ hn ∅ l' * t) * g) := by
      calc g⁻¹ * (u * w⁻¹) * g = (g⁻¹ * u) * w⁻¹ * g := by group
        _ = p * g⁻¹ * (kpOppositeBlockSplitting σ hn ∅ l' * t * w) * w⁻¹ * g := by rw [h]
        _ = _ := by group
    rw [heq]
    exact Subgroup.mul_mem _ hp hB
  have h1 := eq_one_of_conj_mem_kpBorel hn hg
    (Subgroup.mul_mem _ hu (Subgroup.inv_mem _ hw)) hz
  rw [mul_inv_eq_one] at h1
  rw [h1]
  exact hwL

/-! ### A vector of the torus representation supported on one coset -/

variable (P : KPPrincipalSeriesCharacter σ D ε)

open Classical in
/-- The torus function `x ↦ ω(x η⁻¹)` on the coset `Ω η` of the inducing subgroup, zero
elsewhere. -/
def kpTorusTestFunction (η x : leviPreimage (singletons (m + 1)) σ) : ℂ :=
  if h : x * η⁻¹ ∈ P.subgroup then (P.character ⟨x * η⁻¹, h⟩ : ℂ) else 0

theorem kpTorusTestFunction_ne_zero_iff (η x : leviPreimage (singletons (m + 1)) σ) :
    kpTorusTestFunction P η x ≠ 0 ↔ x⁻¹ * η ∈ P.subgroup := by
  have hiff : x * η⁻¹ ∈ P.subgroup ↔ x⁻¹ * η ∈ P.subgroup := by
    have hN := P.subgroup_normal
    constructor
    · intro hx
      have h := hN.conj_mem _ (P.subgroup.inv_mem hx) x⁻¹
      rwa [show x⁻¹ * (x * η⁻¹)⁻¹ * x⁻¹⁻¹ = x⁻¹ * η by group] at h
    · intro hx
      have h := hN.conj_mem _ (P.subgroup.inv_mem hx) x
      rwa [show x * (x⁻¹ * η)⁻¹ * x⁻¹ = x * η⁻¹ by group] at h
  rw [← hiff, kpTorusTestFunction]
  constructor
  · intro h
    by_contra hx
    exact h (dite_eq_right hx)
  · intro hx
    rw [dite_eq_left hx]
    exact Units.ne_zero _

include hn in
/-- The torus function `x ↦ ω(x η⁻¹)` on `Ω η` is a vector of the torus representation. -/
theorem exists_kpTorusTestVector (η : leviPreimage (singletons (m + 1)) σ) :
    ∃ φ : (letI := D.topology; P.torusRepresentation.obj.obj),
      ∀ x, φ.val.val x = kpTorusTestFunction P η x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : P.subgroup.FiniteIndex := finiteIndex_of_isMaximalCommutative σ hn P.subgroup P.maximal
  have hopen : IsOpen (P.subgroup : Set (leviPreimage (singletons (m + 1)) σ)) :=
    isOpen_of_isMaximalCommutative σ D hn P.subgroup P.maximal
  have hker : IsOpen (P.character.ker : Set P.subgroup) :=
    isOpen_ker_of_continuous_complex_character P.character P.continuous_character
  have hsmooth : IsSmooth (characterRepresentation P.character) := fun v => ⟨⟨P.character.ker, hker⟩, by
    rw [fixedVectors, Representation.mem_invariants]
    intro k
    change (P.character k.val : ℂ) • v = v
    rw [MonoidHom.mem_ker.mp k.property, Units.val_one, one_smul]⟩
  have hall : IsSmooth (Representation.coind P.subgroup.subtype
      (characterRepresentation P.character)) :=
    BushnellKutzko.isSmooth_coind_of_finiteIndex (characterRepresentation P.character) hopen hsmooth
  have hcov : ∀ (a : P.subgroup) (x : leviPreimage (singletons (m + 1)) σ),
      kpTorusTestFunction P η (P.subgroup.subtype a * x) =
        characterRepresentation P.character a (kpTorusTestFunction P η x) := by
    intro a x
    change kpTorusTestFunction P η ((a : leviPreimage (singletons (m + 1)) σ) * x) =
      (P.character a : ℂ) * kpTorusTestFunction P η x
    have hiff : (a : leviPreimage (singletons (m + 1)) σ) * x * η⁻¹ ∈ P.subgroup ↔
        x * η⁻¹ ∈ P.subgroup := by
      rw [mul_assoc]
      exact P.subgroup.mul_mem_cancel_left a.property
    unfold kpTorusTestFunction
    by_cases hx : x * η⁻¹ ∈ P.subgroup
    · rw [dite_eq_left (hiff.mpr hx), dite_eq_left hx, ← Units.val_mul, ← map_mul]
      congr 3
      exact Subtype.ext (mul_assoc _ _ _)
    · rw [dite_eq_right (fun h => hx (hiff.mp h)), dite_eq_right hx, mul_zero]
  let φ₀ : Representation.coindV P.subgroup.subtype (characterRepresentation P.character) :=
    ⟨kpTorusTestFunction P η, fun a x => hcov a x⟩
  exact ⟨⟨φ₀, hall φ₀⟩, fun _ => rfl⟩

/-- The covered torus acts through the inducing representation of the lifted Borel subgroup by
the half modulus and right translation: `(ρ(m) w)(l) = δ^{1/2}(m) w(l m)`. -/
theorem kpBorelInducing_torus_apply (m₀ : leviPreimage (singletons (m + 1)) σ)
    (w : (letI := D.topology; P.torusRepresentation.obj.obj))
    (l : leviPreimage (singletons (m + 1)) σ) :
    (kpBorelInducing σ D hn ε P.torusRepresentation
        ⟨m₀.val, leviPreimage_le_kpBorel m₀.property⟩ w).val.val l =
      (((kpTorusHalfModulus σ D hn m₀ : ℝ≥0) : ℝ) : ℂ) * w.val.val (l * m₀) := by
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn (singletons (m + 1))
  let χ := ClosedSemidirect.trivialRadicalCharacter T
  have hinf : χ.inflation (T.sectionM m₀) = 1 := χ.inflation_sectionM m₀
  have hproj : T.projection (T.sectionM m₀) = m₀ := T.projection_sectionM m₀
  change (((χ.inflation (T.sectionM m₀) : ℂ) * (T.halfModulus (T.projection (T.sectionM m₀)) : ℂ)) •
      P.torusRepresentation.obj.representation (T.projection (T.sectionM m₀)) w).val.val l = _
  simp only [hinf, hproj, Units.val_one, one_mul]
  rfl

set_option maxHeartbeats 800000 in
/-- A vector of the genuine principal series supported on the double coset `B̃ x₀ L` of an open
subgroup `L`, whose scalar value at `t x₀ l` is `δ^{1/2}(t) φ(t)` for `t` in the covered torus and
`l ∈ L`, provided `φ` is fixed by the elements `p` of the lifted Borel subgroup with
`x₀⁻¹ p x₀ ∈ L`. It is the vector whose scalar values are `y ↦ C(y)(1)` for the cell function `C`
of `φ`. -/
theorem exists_kpCellVector (x₀ : σ.Extension) (L : Subgroup σ.Extension)
    (hL : @IsOpen σ.Extension D.topology (L : Set σ.Extension))
    (φ : (letI := D.topology; P.torusRepresentation.obj.obj))
    (hv : ∀ p : kpBorel σ, x₀⁻¹ * p * x₀ ∈ L →
      kpBorelInducing σ D hn ε P.torusRepresentation p φ = φ) :
    ∃ f : (letI := D.topology; (P.principalSeries hn).obj),
      (∀ (t : leviPreimage (singletons (m + 1)) σ) {l : σ.Extension}, l ∈ L →
        P.scalarValue hn f (t.val * x₀ * l) =
          (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * φ.val.val t) ∧
      ∀ y : σ.Extension, (¬∃ p : kpBorel σ, ∃ l ∈ L, y = p * x₀ * l) →
        P.scalarValue hn f y = 0 := by
  let ρ := kpBorelInducing σ D hn ε P.torusRepresentation
  let C := parabolicCellFunction (kpBorel σ) ρ x₀ L φ
  have hCmul : ∀ (b : kpBorel σ) (y : σ.Extension), C (b * y) = ρ b (C y) := parabolicCellFunction_mul hv
  have hCright : ∀ (k : L) (y : σ.Extension), C (y * k) = C y :=
    fun k y => parabolicCellFunction_mul_right hv k.property y
  have hU : ∀ u ∈ kpWhittakerSubgroup σ D hn, ∀ y : σ.Extension,
      (C (u * y)).val.val 1 = (C y).val.val 1 := by
    intro u hu y
    have h := hCmul ⟨u, kpWhittakerSubgroup_le_kpBorel σ D hn hu⟩ y
    have h' := kpBorelInducing_apply_of_mem σ D hn ε P.torusRepresentation
      ⟨u, kpWhittakerSubgroup_le_kpBorel σ D hn hu⟩ hu (C y)
    exact congrArg (fun w => w.val.val 1) (h.trans h')
  have hT : ∀ (t : leviPreimage (singletons (m + 1)) σ) (y : σ.Extension),
      (C (t.val * y)).val.val 1 =
        (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * (C y).val.val t := by
    intro t y
    have h := hCmul ⟨t.val, leviPreimage_le_kpBorel t.property⟩ y
    have h' := kpBorelInducing_torus_apply hn P t (C y) 1
    simp only [one_mul] at h'
    exact (congrArg (fun w => w.val.val 1) h).trans h'
  have hΩ : ∀ (a : P.subgroup) (y : σ.Extension),
      (C ((a : leviPreimage (singletons (m + 1)) σ) * y)).val.val 1 =
        (((kpTorusHalfModulus σ D hn a : ℝ≥0) : ℝ) : ℂ) * (P.character a : ℂ) *
          (C y).val.val 1 := by
    intro a y
    have h : (C y).val.val ((a : leviPreimage (singletons (m + 1)) σ) * 1) =
        (P.character a : ℂ) * (C y).val.val 1 := (C y).val.property a 1
    simp only [mul_one] at h
    exact (hT a y).trans ((congrArg
      (fun z => (((kpTorusHalfModulus σ D hn a : ℝ≥0) : ℝ) : ℂ) * z) h).trans
        (mul_assoc _ _ _).symm)
  obtain ⟨K, hKL⟩ : ∃ K : (letI := D.topology; OpenSubgroup σ.Extension),
      letI := D.topology; ∀ k : K, (k : σ.Extension) ∈ L :=
    letI := D.topology; ⟨⟨L, hL⟩, fun k => k.property⟩
  have hK : letI := D.topology;
      ∀ (k : K) (y : σ.Extension), (C (y * k)).val.val 1 = (C y).val.val 1 :=
    fun k y => congrArg (fun w => w.val.val 1) (parabolicCellFunction_mul_right hv (hKL k) y)
  have hex := P.exists_scalarValue_eq hn (fun y => (C y).val.val 1) hU hΩ K hK
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, fun t l hl => ?_, fun y hy => ?_⟩
  · have hC : C (x₀ * l) = φ := by
      have h := parabolicCellFunction_eq hv (1 : kpBorel σ) hl
      rw [OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] at h
      exact h
    refine (congrFun hf _).trans ?_
    refine (congrArg (fun y => (C y).val.val 1) (mul_assoc t.val x₀ l)).trans
      ((hT t (x₀ * l)).trans ?_)
    exact congrArg (fun w => (((kpTorusHalfModulus σ D hn t : ℝ≥0) : ℝ) : ℂ) * w.val.val t) hC
  · have hz : C y = 0 := parabolicCellFunction_eq_zero hy
    exact (congrFun hf y).trans ((congrArg (fun w => w.val.val 1) hz).trans rfl)

/-! ### The test vector of Lemma I.3.1 -/

/-- Kazhdan–Patterson, Lemma I.3.1: for every `η` in the covered torus there is a vector `f` of the
genuine principal series whose Jacquet integral at `η'` is nonzero exactly when `η'⁻¹ η` lies in the
inducing subgroup. The vector is supported on the double coset `B̃ g⁻¹ L` of a small good level
`L` and takes the value `δ^{1/2}(b) τ(b) φ_η` at `b g⁻¹ l`, where `φ_η` is the torus function
`x ↦ ω(x η⁻¹)` on `Ω η`; its Jacquet integral at `η'` is `vol(L ∩ Ũ) δ^{1/2}(η') φ_η(η')`. -/
theorem exists_kpWhittakerTestVector (ψ : UnitaryAdditiveCharacter F) {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F Fin.revPerm)
    (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (hμ : letI := D.topology; letI := kpWhittakerBorel σ D hn; μ.IsHaarMeasure)
    (η : leviPreimage (singletons (m + 1)) σ) :
    ∃ f : (letI := D.topology; (P.principalSeries hn).obj),
      ∀ η' : leviPreimage (singletons (m + 1)) σ,
        (letI := kpWhittakerBorel σ D hn; ∫ u, kpWhittakerIntegrand hn P ψ η'.val g f u ∂μ) ≠ 0 ↔
          η'⁻¹ * η ∈ P.subgroup := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let U := kpWhittakerSubgroup σ D hn
  let : MeasurableSpace U := kpWhittakerBorel σ D hn
  let : BorelSpace U := ⟨rfl⟩
  let : μ.IsHaarMeasure := hμ
  obtain ⟨φ, hφ⟩ := exists_kpTorusTestVector hn P η
  let ρ := kpBorelInducing σ D hn ε P.torusRepresentation
  -- an open subgroup of the lifted Borel subgroup fixing `φ`, cut out by an open set `O`
  obtain ⟨K, hK⟩ := isSmooth_kpBorelInducing σ D hn ε P.torusRepresentation φ
  rw [fixedVectors, Representation.mem_invariants] at hK
  obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.mp K.isOpen
  -- the kernel of the Whittaker character, cut out by an open set `Oθ`
  obtain ⟨Oθ, hOθ, hOθk⟩ := isOpen_induced_iff.mp (isOpen_ker_kpWhittakerCharacter σ D hn ψ)
  have h1O : (1 : σ.Extension) ∈ O := by
    have h : (1 : kpBorel σ) ∈ (K : Set (kpBorel σ)) := K.one_mem
    rw [← hOK] at h
    exact h
  have h1θ : (1 : σ.Extension) ∈ Oθ := by
    have h : (1 : U) ∈ ((kpWhittakerCharacter σ D hn ψ).ker : Set U) := one_mem _
    rw [← hOθk] at h
    exact h
  have hV : {l : σ.Extension | g⁻¹ * l * g ∈ O} ∩ Oθ ∈ 𝓝 (1 : σ.Extension) := by
    refine Filter.inter_mem ?_ (hOθ.mem_nhds h1θ)
    have hc : Continuous fun l : σ.Extension => g⁻¹ * l * g :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (hO.preimage hc).mem_nhds (by simpa using h1O)
  obtain ⟨a, ha, hsub⟩ := exists_isKPGoodLevel_subset σ D hn hV
  have hv : ∀ p : kpBorel σ, (g⁻¹)⁻¹ * (p : σ.Extension) * g⁻¹ ∈ kpLevelSubgroup σ D a →
      ρ p φ = φ := by
    intro p hp
    have hpO : g⁻¹ * ((g⁻¹)⁻¹ * (p : σ.Extension) * g⁻¹) * g ∈ O := (hsub hp).1
    rw [show g⁻¹ * ((g⁻¹)⁻¹ * (p : σ.Extension) * g⁻¹) * g = p by group] at hpO
    have hpK : p ∈ (K : Set (kpBorel σ)) := by
      rw [← hOK]
      exact hpO
    exact hK ⟨p, hpK⟩
  obtain ⟨f, hfL, hf0⟩ :=
    exists_kpCellVector hn P g⁻¹ (kpLevelSubgroup σ D a) (isOpen_kpLevelSubgroup σ D a) φ hv
  refine ⟨f, fun η' => ?_⟩
  let L' : Set U := Subtype.val ⁻¹' (kpLevelSubgroup σ D a : Set σ.Extension)
  have hL'open : IsOpen L' := (isOpen_kpLevelSubgroup σ D a).preimage continuous_subtype_val
  have hL'compact : IsCompact L' :=
    (kpParabolicTriple σ D hn (singletons (m + 1))).closed_U.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_kpLevelSubgroup σ D a)
  obtain ⟨c, hc⟩ : ∃ c : ℂ,
      c = (((kpTorusHalfModulus σ D hn η' : ℝ≥0) : ℝ) : ℂ) * kpTorusTestFunction P η η' :=
    ⟨_, rfl⟩
  have hpt : ∀ u : U, kpWhittakerIntegrand hn P ψ η'.val g f u = L'.indicator (fun _ => c) u := by
    intro u
    show starRingEnd ℂ (kpWhittakerCharacter σ D hn ψ u : ℂ) *
      P.scalarValue hn f (η'.val * g⁻¹ * u.val) = _
    by_cases hu : (u : σ.Extension) ∈ kpLevelSubgroup σ D a
    · have hθ : kpWhittakerCharacter σ D hn ψ u = 1 := by
        have h : u ∈ Subtype.val ⁻¹' Oθ := (hsub hu).2
        rw [hOθk] at h
        exact h
      rw [Set.indicator_of_mem (show u ∈ L' from hu), hθ, hfL η' hu, hφ, ← hc]
      simp only [Units.val_one, map_one, one_mul]
    · have hz : P.scalarValue hn f (η'.val * g⁻¹ * u.val) = 0 := by
        apply hf0
        rintro ⟨p, l, hl, he⟩
        apply hu
        refine mem_kpLevelSubgroup_of_eq hn hg ha u.property (p := η'.val⁻¹ * p)
          (Subgroup.mul_mem _ (Subgroup.inv_mem _ (leviPreimage_le_kpBorel η'.property))
            p.property) hl ?_
        calc g⁻¹ * u.val = η'.val⁻¹ * (η'.val * g⁻¹ * u.val) := by group
          _ = _ := by rw [he]; group
      rw [Set.indicator_of_notMem (show u ∉ L' from hu), hz, mul_zero]
  have hint : ∫ u, kpWhittakerIntegrand hn P ψ η'.val g f u ∂μ = μ.real L' • c := by
    calc ∫ u, kpWhittakerIntegrand hn P ψ η'.val g f u ∂μ
        = ∫ u, L'.indicator (fun _ => c) u ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = μ.real L' • c := integral_indicator_const c hL'open.measurableSet
  have hpos : μ.real L' ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr
      ⟨hL'open.measure_ne_zero μ ⟨1, (kpLevelSubgroup σ D a).one_mem⟩,
        hL'compact.measure_lt_top.ne⟩
  have hδ : (((kpTorusHalfModulus σ D hn η' : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero]
    exact Units.ne_zero _
  have hint' : (letI := kpWhittakerBorel σ D hn; ∫ u, kpWhittakerIntegrand hn P ψ η'.val g f u ∂μ) =
      μ.real L' • c := hint
  rw [hint', smul_ne_zero_iff, hc, mul_ne_zero_iff, kpTorusTestFunction_ne_zero_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hpos, hδ, h⟩⟩

end Cover

end Langlands.KazhdanPatterson
