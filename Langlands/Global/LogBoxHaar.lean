import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Order.Floor.Ring

/-! # Haar measures normalized by logarithmic boxes

Let `X` be an abelian group and let `L : P → (X →+ ℝ)` identify a topological
group `P` with the real dual of `X`, multiplicatively and homeomorphically for
the topology of pointwise convergence. A family `χ : Fin n → X` is a basis
modulo torsion when `(b, t) ↦ ∑ j, b j • χ j + t` is a bijection
`(Fin n → ℤ) × torsion X → X`. For each such basis the half-open box
`{a | ∀ j, L a (χ j) ∈ [0, 1)}` is a fundamental domain of the lattice
`{a | ∀ x, L a x ∈ ℤ}`, which does not depend on the basis. Hence all boxes have
the same mass for a Haar measure, and for every `c ∈ (0, ∞)` exactly one Haar
measure on `P` gives every box mass `c`. -/

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Langlands.Global.LogBox

universe u v w

variable {X : Type u} [AddCommGroup X]

/-- The additive map `(b, t) ↦ ∑ j, b j • χ j + t`. -/
def basisMap {n : ℕ} (χ : Fin n → X) : ((Fin n → ℤ) × AddCommGroup.torsion X) →+ X where
  toFun b := (∑ j : Fin n, b.1 j • χ j) + b.2.val
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      AddSubgroup.coe_add]
    abel

/-- `χ` lifts a basis of `X` modulo its torsion subgroup. -/
def IsBasis {n : ℕ} (χ : Fin n → X) : Prop :=
  Function.Bijective (fun b : (Fin n → ℤ) × AddCommGroup.torsion X =>
    (∑ j : Fin n, b.1 j • χ j) + b.2.val)

section Basis

variable {n : ℕ} {χ : Fin n → X}

/-- The integral coordinates relative to a basis modulo torsion. -/
def coord (h : IsBasis χ) : X →+ (Fin n → ℤ) :=
  (AddMonoidHom.fst _ _).comp (AddEquiv.ofBijective (basisMap χ) h).symm.toAddMonoidHom

theorem decompose (h : IsBasis χ) (x : X) :
    ∃ t : AddCommGroup.torsion X, x = (∑ j, coord h x j • χ j) + t.val :=
  ⟨((AddEquiv.ofBijective (basisMap χ) h).symm x).2,
    ((AddEquiv.ofBijective (basisMap χ) h).apply_symm_apply x).symm⟩

theorem coord_basis (h : IsBasis χ) (j : Fin n) : coord h (χ j) = Pi.single j 1 := by
  have hj : (AddEquiv.ofBijective (basisMap χ) h) (Pi.single j 1, 0) = χ j := by
    change (∑ k, (Pi.single j (1 : ℤ) : Fin n → ℤ) k • χ k) +
      ((0 : AddCommGroup.torsion X) : X) = χ j
    simp [Pi.single_apply]
  change ((AddEquiv.ofBijective (basisMap χ) h).symm (χ j)).1 = _
  rw [← hj, AddEquiv.symm_apply_apply]

/-- A real-valued additive map vanishes on torsion. -/
theorem map_torsion (ℓ : X →+ ℝ) (t : AddCommGroup.torsion X) : ℓ t.val = 0 := by
  obtain ⟨m, hm, hmt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion t.val).mp t.2)
  have hmul : (m : ℝ) * ℓ t.val = 0 := by rw [← nsmul_eq_mul, ← map_nsmul, hmt, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hm.ne')

theorem apply_eq_sum (h : IsBasis χ) (ℓ : X →+ ℝ) (x : X) :
    ℓ x = ∑ j, (coord h x j : ℝ) * ℓ (χ j) := by
  obtain ⟨t, ht⟩ := decompose h x
  calc ℓ x = ℓ ((∑ j, coord h x j • χ j) + t.val) := congrArg ℓ ht
    _ = ∑ j, (coord h x j : ℝ) * ℓ (χ j) := by
      simp [map_sum, map_zsmul, zsmul_eq_mul, map_torsion ℓ t]

/-- The real functional with prescribed values `v` on a basis modulo torsion. -/
def coordFunctional (h : IsBasis χ) (v : Fin n → ℝ) : X →+ ℝ where
  toFun x := ∑ j, (coord h x j : ℝ) * v j
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem coordFunctional_basis (h : IsBasis χ) (v : Fin n → ℝ) (j : Fin n) :
    coordFunctional h v (χ j) = v j := by
  simp [coordFunctional, coord_basis, Pi.single_apply]

end Basis

section Chart

variable {P : Type v} [Group P] [TopologicalSpace P]

/-- `L` identifies `P` with the real dual of `X`: it is bijective, carries
multiplication to addition, and `P` has the topology of pointwise convergence. -/
structure IsLogChart (L : P → X →+ ℝ) : Prop where
  map_mul : ∀ a b, L (a * b) = L a + L b
  bijective : Function.Bijective L
  isInducing : IsInducing (fun a (x : X) => L a x)

/-- The half-open box of `a` with `L a (χ j) ∈ [0, 1)` for all `j`. -/
def box (L : P → X →+ ℝ) {n : ℕ} (χ : Fin n → X) : Set P :=
  {a | ∀ j, L a (χ j) ∈ Ico (0 : ℝ) 1}

variable {L : P → X →+ ℝ}

theorem IsLogChart.map_one (hL : IsLogChart L) : L 1 = 0 := by
  have h := hL.map_mul 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

theorem IsLogChart.map_inv (hL : IsLogChart L) (a : P) : L a⁻¹ = -L a := by
  have h := hL.map_mul a⁻¹ a
  rw [inv_mul_cancel, hL.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem IsLogChart.continuous_apply (hL : IsLogChart L) (x : X) :
    Continuous fun a => L a x :=
  (_root_.continuous_apply x).comp hL.isInducing.continuous

variable {n : ℕ} {χ : Fin n → X}

/-- Logarithmic coordinates relative to a basis modulo torsion. -/
def chart (hL : IsLogChart L) (h : IsBasis χ) : P ≃ₜ (Fin n → ℝ) where
  toFun a j := L a (χ j)
  invFun v := (Equiv.ofBijective L hL.bijective).symm (coordFunctional h v)
  left_inv a := by
    apply hL.bijective.1
    rw [Equiv.ofBijective_apply_symm_apply L hL.bijective]
    ext x
    exact (apply_eq_sum h (L a) x).symm
  right_inv v := by
    funext j
    simp only [Equiv.ofBijective_apply_symm_apply L hL.bijective]
    exact coordFunctional_basis h v j
  continuous_toFun := continuous_pi fun j => hL.continuous_apply (χ j)
  continuous_invFun := by
    rw [hL.isInducing.continuous_iff]
    refine continuous_pi fun x => ?_
    simp only [Function.comp_def, Equiv.ofBijective_apply_symm_apply L hL.bijective]
    change Continuous fun v : Fin n → ℝ => ∑ j, (coord h x j : ℝ) * v j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (_root_.continuous_apply j)

theorem chart_apply (hL : IsLogChart L) (h : IsBasis χ) (a : P) (j : Fin n) :
    chart hL h a j = L a (χ j) := rfl

theorem chart_mul (hL : IsLogChart L) (h : IsBasis χ) (a b : P) :
    chart hL h (a * b) = chart hL h a + chart hL h b := by
  funext j
  simp [chart_apply, hL.map_mul]

theorem apply_chart_symm (hL : IsLogChart L) (h : IsBasis χ) (v : Fin n → ℝ) (j : Fin n) :
    L ((chart hL h).symm v) (χ j) = v j :=
  congrFun ((chart hL h).apply_symm_apply v) j

theorem preimage_box (hL : IsLogChart L) (h : IsBasis χ) :
    (chart hL h).symm ⁻¹' box L χ = Set.pi univ fun _ => Ico (0 : ℝ) 1 := by
  ext v
  simp [box, apply_chart_symm]

/-- The lattice of `a` with `L a` integral; it does not depend on a basis. -/
def lattice (hL : IsLogChart L) : Subgroup P where
  carrier := {a | ∀ x, ∃ k : ℤ, L a x = k}
  mul_mem' {a b} ha hb x := by
    obtain ⟨k, hk⟩ := ha x
    obtain ⟨m, hm⟩ := hb x
    exact ⟨k + m, by rw [hL.map_mul, AddMonoidHom.add_apply, hk, hm]; push_cast; ring⟩
  one_mem' x := ⟨0, by rw [hL.map_one]; simp⟩
  inv_mem' {a} ha x := by
    obtain ⟨k, hk⟩ := ha x
    exact ⟨-k, by rw [hL.map_inv, AddMonoidHom.neg_apply, hk]; push_cast; ring⟩

theorem countable_lattice (hL : IsLogChart L) (h : IsBasis χ) : Countable (lattice hL) := by
  have hsub : (lattice hL : Set P) ⊆
      chart hL h ⁻¹' range (fun k : Fin n → ℤ => fun j => (k j : ℝ)) := by
    intro a ha
    exact ⟨fun j => (ha (χ j)).choose, funext fun j => (ha (χ j)).choose_spec.symm⟩
  exact (((countable_range _).preimage (chart hL h).injective).mono hsub).to_subtype

/-- A logarithmic chart with a basis makes `P` a topological group. -/
theorem IsLogChart.isTopologicalGroup (hL : IsLogChart L) (h : IsBasis χ) :
    IsTopologicalGroup P := by
  let e := chart hL h
  have he1 : e 1 = 0 := funext fun j => by simp [e, chart_apply, hL.map_one]
  have hmul : (fun p : P × P => p.1 * p.2) = fun p => e.symm (e p.1 + e p.2) :=
    funext fun p => by rw [← chart_mul, Homeomorph.symm_apply_apply]
  have hinv : (fun a : P => a⁻¹) = fun a => e.symm (-e a) := by
    funext a
    apply e.injective
    rw [Homeomorph.apply_symm_apply, eq_neg_iff_add_eq_zero, ← chart_mul, inv_mul_cancel]
    exact he1
  exact
    { continuous_mul := by
        rw [hmul]
        exact e.symm.continuous.comp
          ((e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))
      continuous_inv := by
        rw [hinv]
        exact e.symm.continuous.comp e.continuous.neg }

variable [MeasurableSpace P] [BorelSpace P]

theorem measurableSet_box (hL : IsLogChart L) (χ : Fin n → X) : MeasurableSet (box L χ) := by
  have hbox : box L χ = ⋂ j, (fun a => L a (χ j)) ⁻¹' Ico (0 : ℝ) 1 := by
    ext a
    simp [box]
  rw [hbox]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage (hL.continuous_apply _).measurable

theorem isFundamentalDomain_box (hL : IsLogChart L) (h : IsBasis χ) (μ : Measure P) :
    IsFundamentalDomain (lattice hL) (box L χ) μ := by
  refine IsFundamentalDomain.mk' (measurableSet_box hL χ).nullMeasurableSet fun a => ?_
  let w : Fin n → ℤ := fun j => -⌊L a (χ j)⌋
  let g := (chart hL h).symm (fun j => (w j : ℝ))
  have hg : ∀ j, L g (χ j) = w j := fun j => apply_chart_symm hL h _ j
  have hgΛ : g ∈ lattice hL := fun x =>
    ⟨∑ j, coord h x j * w j, by rw [apply_eq_sum h (L g) x]; simp [hg]⟩
  refine ⟨⟨g, hgΛ⟩, ?_, ?_⟩
  · intro j
    change L (g * a) (χ j) ∈ Ico (0 : ℝ) 1
    rw [hL.map_mul, AddMonoidHom.add_apply, hg]
    have hf : ((w j : ℤ) : ℝ) + L a (χ j) = Int.fract (L a (χ j)) := by
      simp only [w, Int.fract, Int.cast_neg]
      ring
    rw [hf]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rintro ⟨g', hg'Λ⟩ hg'
    apply Subtype.ext
    apply (chart hL h).injective
    funext j
    obtain ⟨k, hk⟩ := hg'Λ (χ j)
    have h1 : L (g' * a) (χ j) ∈ Ico (0 : ℝ) 1 := hg' j
    rw [hL.map_mul, AddMonoidHom.add_apply, hk] at h1
    have hfl : ⌊L a (χ j)⌋ = -k := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [h1.1, h1.2]
    change L g' (χ j) = L g (χ j)
    rw [hk, hg]
    simp only [w, hfl, neg_neg]

theorem map_chart_symm_apply (hL : IsLogChart L) (h : IsBasis χ) (S : Set P) :
    Measure.map (chart hL h).symm volume S = volume ((chart hL h).symm ⁻¹' S) := by
  have := MeasurableEquiv.map_apply (chart hL h).symm.toMeasurableEquiv (μ := volume) S
  simpa using this

/-- All boxes of bases modulo torsion have the same mass for a left-invariant measure. -/
theorem measure_box_eq (hL : IsLogChart L) (μ : Measure P) [μ.IsMulLeftInvariant]
    {m : ℕ} {ψ : Fin m → X} (h : IsBasis χ) (h' : IsBasis ψ) :
    μ (box L χ) = μ (box L ψ) := by
  have := hL.isTopologicalGroup h
  have := countable_lattice hL h
  have : MeasurableConstSMul (lattice hL) P :=
    ⟨fun g => measurable_const_mul (g : P)⟩
  have : SMulInvariantMeasure (lattice hL) P μ :=
    ⟨fun g s _ => measure_preimage_mul μ (g : P) s⟩
  exact (isFundamentalDomain_box hL h μ).measure_eq (isFundamentalDomain_box hL h' μ)

theorem isMulLeftInvariant_map_chart_symm (hL : IsLogChart L) (h : IsBasis χ) :
    (Measure.map (chart hL h).symm volume).IsMulLeftInvariant := by
  have := hL.isTopologicalGroup h
  constructor
  intro g
  rw [Measure.map_map (measurable_const_mul g) (chart hL h).symm.continuous.measurable]
  have hcomp : (fun x => g * x) ∘ (chart hL h).symm =
      (chart hL h).symm ∘ (fun v => chart hL h g + v) := by
    funext v
    apply (chart hL h).injective
    simp [chart_mul]
  rw [hcomp, ← Measure.map_map (chart hL h).symm.continuous.measurable
    (measurable_const_add _), map_add_left_eq_self]

theorem map_chart_symm_box (hL : IsLogChart L) (h : IsBasis χ) :
    Measure.map (chart hL h).symm volume (box L χ) = 1 := by
  rw [map_chart_symm_apply, preimage_box, volume_pi_pi]
  simp [Real.volume_Ico]

theorem isHaarMeasure_map_chart_symm (hL : IsLogChart L) (h : IsBasis χ) :
    (Measure.map (chart hL h).symm volume).IsHaarMeasure := by
  have := hL.isTopologicalGroup h
  have := isMulLeftInvariant_map_chart_symm hL h
  let K : Set P := (chart hL h).symm '' Set.pi univ fun _ => Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image
    (chart hL h).symm.continuous
  have hint : (interior K).Nonempty := by
    refine ⟨(chart hL h).symm fun _ => 1 / 2, ?_⟩
    have hopen : IsOpen ((chart hL h).symm '' Set.pi univ fun _ => Ioo (0 : ℝ) 1) :=
      (chart hL h).symm.isOpenMap _ (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
    refine interior_maximal (image_mono (pi_mono fun _ _ => Ioo_subset_Icc_self)) hopen ?_
    exact ⟨fun _ => 1 / 2, by simp only [mem_pi, mem_univ, mem_Ioo, forall_const]; norm_num,
      rfl⟩
  have hKmass : Measure.map (chart hL h).symm volume K = 1 := by
    rw [map_chart_symm_apply, (chart hL h).symm.preimage_image, volume_pi_pi]
    simp [Real.volume_Icc]
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK hint (by simp [hKmass])
    (by simp [hKmass])

/-- For every `c ∈ (0, ∞)` exactly one Haar measure gives each box of a basis
modulo torsion mass `c`. -/
theorem existsUnique_haar (hL : IsLogChart L) (h : IsBasis χ) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ∞) :
    ∃! μ : Measure P, μ.IsHaarMeasure ∧
      ∀ (m : ℕ) (ψ : Fin m → X), IsBasis ψ → μ (box L ψ) = c := by
  have := hL.isTopologicalGroup h
  let e := chart hL h
  have : LocallyCompactSpace P := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology P := e.isEmbedding.secondCountableTopology
  have := isHaarMeasure_map_chart_symm hL h
  let μ : Measure P := c • Measure.map e.symm volume
  have hμ : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul _ hc0 hc
  have hbox : μ (box L χ) = c := by
    simp [μ, e, map_chart_symm_box hL h]
  refine ⟨μ, ⟨hμ, fun m ψ hψ => (measure_box_eq hL μ h hψ).symm.trans hbox⟩, ?_⟩
  rintro ν ⟨hν, hνbox⟩
  have hνμ := Measure.isMulLeftInvariant_eq_smul ν μ
  have hscalar : (Measure.haarScalarFactor ν μ : ℝ≥0∞) * c = 1 * c := by
    have hb := hνbox n χ h
    rw [hνμ, Measure.smul_apply, hbox, ENNReal.smul_def, smul_eq_mul] at hb
    rw [one_mul]
    exact hb
  have hone : (Measure.haarScalarFactor ν μ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hc0 hc).mp hscalar
  rw [hνμ, show Measure.haarScalarFactor ν μ = 1 by exact_mod_cast hone, one_smul]

end Chart

section Transport

variable {Y : Type w} [AddCommGroup Y]

/-- An additive isomorphism restricts to an equivalence of torsion subgroups. -/
def torsionEquiv (φ : X ≃+ Y) : AddCommGroup.torsion X ≃ AddCommGroup.torsion Y where
  toFun t := ⟨φ t.val, φ.toAddMonoidHom.isOfFinAddOrder t.property⟩
  invFun t := ⟨φ.symm t.val, φ.symm.toAddMonoidHom.isOfFinAddOrder t.property⟩
  left_inv t := Subtype.ext (φ.symm_apply_apply t.val)
  right_inv t := Subtype.ext (φ.apply_symm_apply t.val)

/-- An additive isomorphism carries bases modulo torsion to bases modulo torsion. -/
theorem IsBasis.map {n : ℕ} {χ : Fin n → X} (h : IsBasis χ) (φ : X ≃+ Y) :
    IsBasis (fun j => φ (χ j)) := by
  have key : (fun b : (Fin n → ℤ) × AddCommGroup.torsion Y =>
      (∑ j : Fin n, b.1 j • φ (χ j)) + b.2.val) =
      φ ∘ (fun b : (Fin n → ℤ) × AddCommGroup.torsion X =>
        (∑ j : Fin n, b.1 j • χ j) + b.2.val) ∘ Prod.map id (torsionEquiv φ).symm := by
    funext b
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, map_add, map_sum, map_zsmul]
    congr 1
    exact (φ.apply_symm_apply b.2.val).symm
  unfold IsBasis
  rw [key]
  exact φ.bijective.comp (h.comp (Function.bijective_id.prodMap (torsionEquiv φ).symm.bijective))

/-- Boxes correspond under maps compatible with the logarithms. -/
theorem preimage_box_of_log {P : Type v} [Group P] [TopologicalSpace P] {Q : Type w} [Group Q]
    [TopologicalSpace Q] {L : P → X →+ ℝ} {L' : Q → Y →+ ℝ} (ψ : Q → P) (φ : X →+ Y)
    (h : ∀ q x, L (ψ q) x = L' q (φ x)) {n : ℕ} (χ : Fin n → X) :
    ψ ⁻¹' box L χ = box L' (fun j => φ (χ j)) := by
  ext q
  simp only [Set.mem_preimage, box, Set.mem_setOf_eq, h]

end Transport

section FiniteType

variable [Module.Finite ℤ X]

theorem finite_torsion : Finite (AddCommGroup.torsion X) := by
  have : Finite (Submodule.torsion ℤ X) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  rw [← Submodule.torsion_int]
  exact this

theorem exists_isBasis : ∃ (n : ℕ) (χ : Fin n → X), IsBasis χ := by
  obtain ⟨n, g⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := X ⧸ Submodule.torsion ℤ X)
  let q := (Submodule.torsion ℤ X).mkQ
  have hq : ∀ y, q (Function.surjInv (Submodule.mkQ_surjective _) y) = y :=
    Function.surjInv_eq _
  let χ : Fin n → X := fun j => Function.surjInv (Submodule.mkQ_surjective _) (g j)
  have hmem : ∀ x : X, x ∈ AddCommGroup.torsion X ↔ q x = 0 := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← Submodule.torsion_int]
    rfl
  refine ⟨n, χ, ?_, ?_⟩
  · rw [show (fun b : (Fin n → ℤ) × AddCommGroup.torsion X =>
        (∑ j : Fin n, b.1 j • χ j) + b.2.val) = basisMap χ from rfl]
    rw [injective_iff_map_eq_zero]
    rintro ⟨b, t⟩ hb
    change (∑ j : Fin n, b j • χ j) + t.val = 0 at hb
    have hqb : ∑ j, b j • g j = 0 := by
      have := congrArg q hb
      rw [map_add, map_sum, (hmem t.val).mp t.2, add_zero, map_zero] at this
      simpa [map_zsmul, χ, hq] using this
    have hb0 : b = 0 := funext fun j =>
      (Fintype.linearIndependent_iff.mp g.linearIndependent) b hqb j
    subst hb0
    have ht : t.val = 0 := by simpa using hb
    exact Prod.ext rfl (Subtype.ext ht)
  · intro x
    let b : Fin n → ℤ := fun j => g.repr (q x) j
    have hsum : q (∑ j, b j • χ j) = q x := by
      rw [map_sum]
      simp only [map_zsmul, χ, hq, b]
      exact g.sum_repr (q x)
    have ht : x - ∑ j, b j • χ j ∈ AddCommGroup.torsion X := by
      rw [hmem, map_sub, hsum, sub_self]
    exact ⟨(b, ⟨_, ht⟩), by simp⟩

end FiniteType

end Langlands.Global.LogBox
