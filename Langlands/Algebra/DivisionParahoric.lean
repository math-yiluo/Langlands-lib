import Langlands.Algebra.DivisionTraceDual

/-! # Parahoric orders and their unit groups in `M_m(D)`

For a finite set `t` of integers, the parahoric order `𝔄_t` of `M_m(D)` is the ring of matrices
mapping every standard lattice `Λ_s` (`s ∈ t`) into itself, and the parahoric subgroup `P_t` is
the group of units fixing every `Λ_s` (`s ∈ t`). This module describes `𝔄_t` entrywise, shows
that `P_t` consists of the units `g` with `g, g⁻¹ ∈ 𝔄_t`, and proves that `𝔄_t` is open, closed
and (for nonempty `t`) compact, and that `P_t` is open and (for nonempty `t`) compact in the unit
group.
-/

noncomputable section

open Matrix

namespace Langlands.CentralDivision

universe u

variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] (m : ℕ)

variable {K D m}

/-- A matrix maps `Λ_s` into itself iff its `(a, b)` entry lies in `𝔭_D^{e_s(a) - e_s(b)}`,
where `e_s(a) = ⌊(s + a)/m⌋` is the exponent of the `a`-th coordinate of `Λ_s`. -/
theorem latMap_le_stdLattice_iff (X : Matrix (Fin m) (Fin m) D) (s : ℤ) :
    latMap m X (stdLattice K D m s) ≤ stdLattice K D m s ↔
      ∀ a b, X a b ∈ lattice K D (stdExp m s a - stdExp m s b) := by
  rw [latMap, AddSubgroup.map_le_iff_le_comap]
  constructor
  · intro h a b
    have hv : Pi.single b (uniformizer K D ^ stdExp m s b) ∈ stdLattice K D m s := by
      rw [mem_stdLattice]
      intro c
      rw [Pi.single_apply]
      split_ifs with hc
      · rw [hc, mem_lattice_iff_of_ne_zero (zpow_ne_zero _ (uniformizer_ne_zero K D)),
          ordD_uniformizer_zpow]
      · exact zero_mem _
    have h1 := mem_stdLattice.mp (AddSubgroup.mem_comap.mp (h hv)) a
    simp only [mulVecHom_apply, mulVec_single] at h1
    have h2 := (mul_uniformizer_zpow_mem_lattice_iff (K := K) (D := D) (stdExp m s b)
      (stdExp m s a - stdExp m s b) (X a b)).mp
    rw [sub_add_cancel] at h2
    exact h2 h1
  · intro h v hv
    rw [AddSubgroup.mem_comap, mulVecHom_apply, mem_stdLattice]
    intro a
    rw [mulVec, dotProduct]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    have := mul_mem_lattice (h a b) (mem_stdLattice.mp hv b)
    rwa [sub_add_cancel] at this

variable (K D m) in
/-- The parahoric order `𝔄_t = {X | X Λ_s ⊆ Λ_s for all s ∈ t}` of a finite set `t` of indices. -/
def parahoricOrder (t : Finset ℤ) : Subring (Matrix (Fin m) (Fin m) D) where
  carrier := {X | ∀ s ∈ t, latMap m X (stdLattice K D m s) ≤ stdLattice K D m s}
  mul_mem' {X Y} hX hY s hs := by
    rw [latMap_mul]
    exact (latMap_mono X (hY s hs)).trans (hX s hs)
  one_mem' s _ := by rw [latMap_one]
  add_mem' {X Y} hX hY s hs := by
    rw [latMap_le_stdLattice_iff]
    intro a b
    exact add_mem ((latMap_le_stdLattice_iff X s).mp (hX s hs) a b)
      ((latMap_le_stdLattice_iff Y s).mp (hY s hs) a b)
  zero_mem' s _ := by
    rw [latMap_le_stdLattice_iff]
    intro a b
    exact zero_mem _
  neg_mem' {X} hX s hs := by
    rw [latMap_le_stdLattice_iff]
    intro a b
    exact neg_mem ((latMap_le_stdLattice_iff X s).mp (hX s hs) a b)

theorem mem_parahoricOrder {t : Finset ℤ} {X : Matrix (Fin m) (Fin m) D} :
    X ∈ parahoricOrder K D m t ↔
      ∀ s ∈ t, latMap m X (stdLattice K D m s) ≤ stdLattice K D m s := Iff.rfl

/-- Entrywise description of `𝔄_t`. -/
theorem mem_parahoricOrder_iff_entries {t : Finset ℤ} {X : Matrix (Fin m) (Fin m) D} :
    X ∈ parahoricOrder K D m t ↔
      ∀ s ∈ t, ∀ a b, X a b ∈ lattice K D (stdExp m s a - stdExp m s b) := by
  simp only [mem_parahoricOrder, latMap_le_stdLattice_iff]

variable (K D m) in
/-- The parahoric subgroup `P_t = {g | g Λ_s = Λ_s for all s ∈ t}`. -/
def parahoricUnits (t : Finset ℤ) : Subgroup (Matrix (Fin m) (Fin m) D)ˣ :=
  ⨅ s ∈ t, latStab D m (stdLattice K D m s)

theorem mem_parahoricUnits {t : Finset ℤ} {g : (Matrix (Fin m) (Fin m) D)ˣ} :
    g ∈ parahoricUnits K D m t ↔ ∀ s ∈ t, latMap m ↑g (stdLattice K D m s) = stdLattice K D m s := by
  simp only [parahoricUnits, Subgroup.mem_iInf, mem_latStab]

/-- A unit lies in `P_t` iff it and its inverse lie in `𝔄_t`. -/
theorem mem_parahoricUnits_iff {t : Finset ℤ} {g : (Matrix (Fin m) (Fin m) D)ˣ} :
    g ∈ parahoricUnits K D m t ↔
      (g : Matrix (Fin m) (Fin m) D) ∈ parahoricOrder K D m t ∧
        ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) ∈
          parahoricOrder K D m t := by
  rw [mem_parahoricUnits, mem_parahoricOrder, mem_parahoricOrder]
  constructor
  · intro h
    refine ⟨fun s hs => (h s hs).le, fun s hs => ?_⟩
    conv_lhs => rw [← h s hs]
    rw [latMap_inv_latMap]
  · rintro ⟨h1, h2⟩ s hs
    refine le_antisymm (h1 s hs) ?_
    conv_lhs => rw [← latMap_latMap_inv g (stdLattice K D m s)]
    exact latMap_mono _ (h2 s hs)

/-! ### Topology -/

section Topology

variable [TopologicalSpace D] [IsModuleTopology K D]

/-- The set of matrices with entries in prescribed lattices is compact. -/
theorem isCompact_setOf_entries (e : Fin m → Fin m → ℤ) :
    IsCompact {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D (e a b)} := by
  have h : {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D (e a b)} =
      Set.univ.pi fun a => Set.univ.pi fun b => (lattice K D (e a b) : Set D) := by
    ext X
    exact ⟨fun h a _ b _ => h a b, fun h a b => h a trivial b trivial⟩
  rw [h]
  exact isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_lattice (K := K) (D := D) (e a b)

theorem isOpen_setOf_entries (e : Fin m → Fin m → ℤ) :
    IsOpen {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D (e a b)} := by
  have h : {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D (e a b)} =
      Set.univ.pi fun a => Set.univ.pi fun b => (lattice K D (e a b) : Set D) := by
    ext X
    exact ⟨fun h a _ b _ => h a b, fun h a b => h a trivial b trivial⟩
  rw [h]
  exact isOpen_set_pi Set.finite_univ fun a _ =>
    isOpen_set_pi Set.finite_univ fun b _ => isOpen_lattice (K := K) (D := D) (e a b)

theorem isClosed_setOf_entries (e : Fin m → Fin m → ℤ) :
    IsClosed {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D (e a b)} := by
  have h : {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D (e a b)} =
      Set.univ.pi fun a => Set.univ.pi fun b => (lattice K D (e a b) : Set D) := by
    ext X
    exact ⟨fun h a _ b _ => h a b, fun h a b => h a trivial b trivial⟩
  rw [h]
  exact isClosed_set_pi fun a _ => isClosed_set_pi fun b _ => isClosed_lattice (K := K) (D := D) (e a b)

omit [TopologicalSpace D] [IsModuleTopology K D] in
theorem parahoricOrder_eq_iInter (t : Finset ℤ) :
    (parahoricOrder K D m t : Set (Matrix (Fin m) (Fin m) D)) =
      ⋂ s ∈ t, {X | ∀ a b, X a b ∈ lattice K D (stdExp m s a - stdExp m s b)} := by
  ext X
  simp only [SetLike.mem_coe, mem_parahoricOrder_iff_entries, Set.mem_iInter, Set.mem_ofPred_eq]

theorem isOpen_parahoricOrder (t : Finset ℤ) :
    IsOpen (parahoricOrder K D m t : Set (Matrix (Fin m) (Fin m) D)) := by
  rw [parahoricOrder_eq_iInter]
  exact isOpen_biInter_finset fun s _ => isOpen_setOf_entries _

theorem isClosed_parahoricOrder (t : Finset ℤ) :
    IsClosed (parahoricOrder K D m t : Set (Matrix (Fin m) (Fin m) D)) := by
  rw [parahoricOrder_eq_iInter]
  exact isClosed_biInter fun s _ => isClosed_setOf_entries _

theorem isCompact_parahoricOrder {t : Finset ℤ} (ht : t.Nonempty) :
    IsCompact (parahoricOrder K D m t : Set (Matrix (Fin m) (Fin m) D)) := by
  obtain ⟨s, hs⟩ := ht
  refine (isCompact_setOf_entries (K := K) (fun a b => stdExp m s a - stdExp m s b)).of_isClosed_subset
    (isClosed_parahoricOrder t) fun X hX => ?_
  exact mem_parahoricOrder_iff_entries.mp hX s hs

omit [Algebra.IsCentral K D] in
variable (K D) in
include K in
/-- A finite-dimensional algebra with its module topology over a nonarchimedean local field is
Hausdorff. -/
theorem t2Space_of_isModuleTopology : T2Space D :=
  T2Space.of_injective_continuous (Module.finBasis K D).equivFun.injective
    (IsModuleTopology.continuous_of_linearMap (R := K) (Module.finBasis K D).equivFun.toLinearMap)

omit [TopologicalSpace D] [IsModuleTopology K D] in
theorem parahoricUnits_eq_preimage (t : Finset ℤ) :
    (parahoricUnits K D m t : Set (Matrix (Fin m) (Fin m) D)ˣ) =
      Units.val ⁻¹' (parahoricOrder K D m t : Set (Matrix (Fin m) (Fin m) D)) ∩
        (fun g : (Matrix (Fin m) (Fin m) D)ˣ => ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) :
          Matrix (Fin m) (Fin m) D)) ⁻¹' (parahoricOrder K D m t : Set (Matrix (Fin m) (Fin m) D)) := by
  ext g
  exact mem_parahoricUnits_iff

/-- `P_t` is open in the unit group. -/
theorem isOpen_parahoricUnits (t : Finset ℤ) :
    IsOpen (parahoricUnits K D m t : Set (Matrix (Fin m) (Fin m) D)ˣ) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  rw [parahoricUnits_eq_preimage]
  exact ((isOpen_parahoricOrder t).preimage Units.continuous_val).inter
    ((isOpen_parahoricOrder t).preimage Units.continuous_coe_inv)

/-- `P_t` is compact for nonempty `t`. -/
theorem isCompact_parahoricUnits {t : Finset ℤ} (ht : t.Nonempty) :
    IsCompact (parahoricUnits K D m t : Set (Matrix (Fin m) (Fin m) D)ˣ) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  have : T2Space D := t2Space_of_isModuleTopology K D
  have h := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin m) (Fin m) D)).isCompact_preimage
    ((isCompact_parahoricOrder (K := K) ht).prod
      ((isCompact_parahoricOrder (K := K) ht).image MulOpposite.continuous_op))
  convert h using 1
  ext g
  rw [parahoricUnits_eq_preimage]
  simp only [Set.mem_inter_iff, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod,
    MulOpposite.op_injective.mem_set_image]

end Topology

end Langlands.CentralDivision
