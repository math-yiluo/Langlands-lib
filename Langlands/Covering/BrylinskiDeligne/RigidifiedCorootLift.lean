import Langlands.Covering.BrylinskiDeligne.RigidifiedCorootExtension
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group

/-! # Defining relations of the rigidified coroot extension

The rigidified coroot extension, an extension of the coroot lattice by the units, is generated
by its central coefficient group and the distinguished simple-coroot lifts. For an arbitrary
integral bilinear form, this file shows that a central homomorphism from the units and a family
of elements whose commutators are the signs of the form extend uniquely to a homomorphism from
the rigidified extension. When the form is symmetric and its value on each simple coroot paired
with itself is even, the distinguished lifts satisfy these commutator relations
(`simpleCorootLift_commutator`), so the centrality of the coefficients and these commutators are
then defining relations. For other forms the extension need not satisfy them. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne

section PowerCommutation

variable {H : Type*} [Group H]

private theorem pow_mul_mul_inv_of_conj_eq_central_mul {g x k : H}
    (hk : k ∈ Subgroup.center H) (h : g * x * g⁻¹ = k * x) (n : ℕ) :
    g ^ n * x * (g ^ n)⁻¹ = k ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk' : g ^ n * k = k * g ^ n := Subgroup.mem_center_iff.mp hk (g ^ n)
    calc g ^ (n + 1) * x * (g ^ (n + 1))⁻¹ = g ^ n * (g * x * g⁻¹) * (g ^ n)⁻¹ := by
          rw [pow_succ]; group
      _ = g ^ n * k * x * (g ^ n)⁻¹ := by rw [h]; group
      _ = k * (g ^ n * x * (g ^ n)⁻¹) := by rw [hk']; group
      _ = k ^ (n + 1) * x := by rw [ih, pow_succ', mul_assoc]

/-- If conjugation by `g` multiplies `x` by a central element `k`, then conjugation by `g ^ a`
multiplies `x` by `k ^ a`. -/
theorem zpow_mul_mul_inv_of_conj_eq_central_mul {g x k : H} (hk : k ∈ Subgroup.center H)
    (h : g * x * g⁻¹ = k * x) (a : ℤ) : g ^ a * x * (g ^ a)⁻¹ = k ^ a * x := by
  have hkc : ∀ y : H, k * y = y * k := fun y => (Subgroup.mem_center_iff.mp hk y).symm
  have hinv : g⁻¹ * x * g⁻¹⁻¹ = k⁻¹ * x := by
    calc g⁻¹ * x * g⁻¹⁻¹ = k⁻¹ * (k * (g⁻¹ * x * g)) := by group
      _ = k⁻¹ * (g⁻¹ * (k * x) * g) := by
          rw [← mul_assoc k, ← mul_assoc k, hkc g⁻¹]; group
      _ = k⁻¹ * x := by rw [← h]; group
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · simpa only [zpow_natCast] using pow_mul_mul_inv_of_conj_eq_central_mul hk h n
  · simpa only [zpow_neg, zpow_natCast, inv_pow] using
      pow_mul_mul_inv_of_conj_eq_central_mul (Subgroup.inv_mem _ hk) hinv n

/-- Commuting `g ^ a` past `h ^ b` costs the `(a * b)`-th power of the commutator of `g` and
`h`, when that commutator is central. -/
theorem zpow_mul_zpow_of_commutator_mem_center {g h : H} (hc : ⁅g, h⁆ ∈ Subgroup.center H)
    (a b : ℤ) : g ^ a * h ^ b = ⁅g, h⁆ ^ (a * b) * h ^ b * g ^ a := by
  have hcomm : Commute ⁅g, h⁆ h := (Subgroup.mem_center_iff.mp hc h).symm
  have h1 : g * h ^ b * g⁻¹ = ⁅g, h⁆ ^ b * h ^ b := by
    have hgh : g * h * g⁻¹ = ⁅g, h⁆ * h := by rw [commutatorElement_def]; group
    rw [← conj_zpow, hgh, hcomm.mul_zpow]
  have h2 := zpow_mul_mul_inv_of_conj_eq_central_mul (Subgroup.zpow_mem _ hc b) h1 a
  calc g ^ a * h ^ b = (g ^ a * h ^ b * (g ^ a)⁻¹) * g ^ a := by group
    _ = ⁅g, h⁆ ^ (a * b) * h ^ b * g ^ a := by rw [h2, ← zpow_mul, mul_comm b a]

end PowerCommutation

section OrderedProducts

variable {F : Type u} [Field F] {κ : Type*} [LinearOrder κ] {Y : Type*} [AddCommGroup Y]
  (e : Module.Basis κ ℤ Y) (B : LinearMap.BilinForm ℤ Y)
  {H : Type v} [Group H] (χ : Fˣ →* H) (g : κ → H)

/-- Later basis multiples pair with an earlier one as under `B`. -/
private theorem strictLower_sum_smul_of_lt (h : κ) (t : List κ) (ht : ∀ k ∈ t, h < k)
    (n : κ → ℤ) (x : ℤ) :
    strictLowerBilinearForm e B (t.map fun k => n k • e k).sum (x • e h) =
      B (t.map fun k => n k • e k).sum (x • e h) := by
  induction t with
  | nil => simp
  | cons k t ih =>
    rw [List.map_cons, List.sum_cons, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      ih (fun j hj => ht j (List.mem_cons_of_mem k hj))]
    congr 1
    simp [strictLowerBilinearForm_apply_basis, ht k List.mem_cons_self]

/-- An earlier basis multiple pairs trivially with later basis multiples. -/
private theorem strictLower_smul_sum_of_lt (h : κ) (t : List κ) (ht : ∀ k ∈ t, h < k)
    (m : κ → ℤ) (x : ℤ) :
    strictLowerBilinearForm e B (x • e h) (t.map fun k => m k • e k).sum = 0 := by
  induction t with
  | nil => simp
  | cons k t ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih (fun j hj => ht j (List.mem_cons_of_mem k hj))]
    simp [strictLowerBilinearForm_apply_basis, lt_asymm (ht k List.mem_cons_self)]

variable {e B χ g}

omit [LinearOrder κ] in
/-- Moving a power of one generator to the left of a product of powers. -/
private theorem list_prod_mul_zpow (hχ : χ.range ≤ Subgroup.center H)
    (hg : ∀ i j, ⁅g i, g j⁆ = χ ((-1 : Fˣ) ^ B (e i) (e j)))
    (t : List κ) (n : κ → ℤ) (h : κ) (b : ℤ) :
    (t.map fun k => g k ^ n k).prod * g h ^ b =
      χ ((-1 : Fˣ) ^ B (t.map fun k => n k • e k).sum (b • e h)) *
        (g h ^ b * (t.map fun k => g k ^ n k).prod) := by
  have hcomm : ∀ (a : Fˣ) (x : H), Commute x (χ a) := fun a x =>
    Subgroup.mem_center_iff.mp (hχ ⟨a, rfl⟩) x
  induction t with
  | nil => simp
  | cons k t ih =>
    have hkh := zpow_mul_zpow_of_commutator_mem_center (g := g k) (h := g h)
      (by rw [hg]; exact hχ ⟨_, rfl⟩) (n k) b
    rw [hg, ← map_zpow, ← zpow_mul] at hkh
    have hexp : (-1 : Fˣ) ^ B ((k :: t).map fun k => n k • e k).sum (b • e h) =
        (-1 : Fˣ) ^ B (t.map fun k => n k • e k).sum (b • e h) *
          (-1 : Fˣ) ^ (B (e k) (e h) * (n k * b)) := by
      rw [← zpow_add]
      congr 1
      simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, map_zsmul,
        LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hexp, map_mul]
    simp only [List.map_cons, List.prod_cons]
    calc g k ^ n k * (t.map fun k => g k ^ n k).prod * g h ^ b
        = g k ^ n k * ((t.map fun k => g k ^ n k).prod * g h ^ b) := mul_assoc _ _ _
      _ = g k ^ n k * (χ ((-1 : Fˣ) ^ B (t.map fun k => n k • e k).sum (b • e h)) *
            (g h ^ b * (t.map fun k => g k ^ n k).prod)) := by rw [ih]
      _ = χ ((-1 : Fˣ) ^ B (t.map fun k => n k • e k).sum (b • e h)) *
            ((g k ^ n k * g h ^ b) * (t.map fun k => g k ^ n k).prod) := by
          rw [(hcomm _ _).left_comm, mul_assoc]
      _ = _ := by
          rw [hkh]
          simp only [mul_assoc]

/-- The product of two ordered products of powers, with the strictly lower triangular sign. -/
private theorem list_prod_mul_list_prod (hχ : χ.range ≤ Subgroup.center H)
    (hg : ∀ i j, ⁅g i, g j⁆ = χ ((-1 : Fˣ) ^ B (e i) (e j)))
    (l : List κ) (hl : l.Pairwise (· < ·)) (n m : κ → ℤ) :
    (l.map fun k => g k ^ n k).prod * (l.map fun k => g k ^ m k).prod =
      χ ((-1 : Fˣ) ^ strictLowerBilinearForm e B (l.map fun k => n k • e k).sum
          (l.map fun k => m k • e k).sum) *
        (l.map fun k => g k ^ (n k + m k)).prod := by
  have hcomm : ∀ (a : Fˣ) (x : H), Commute x (χ a) := fun a x =>
    Subgroup.mem_center_iff.mp (hχ ⟨a, rfl⟩) x
  induction l with
  | nil => simp
  | cons h t ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hl
    have hexp : strictLowerBilinearForm e B ((h :: t).map fun k => n k • e k).sum
        ((h :: t).map fun k => m k • e k).sum =
        B (t.map fun k => n k • e k).sum (m h • e h) +
          strictLowerBilinearForm e B (t.map fun k => n k • e k).sum
            (t.map fun k => m k • e k).sum := by
      have hdiag : strictLowerBilinearForm e B (n h • e h) (m h • e h) = 0 := by
        simp [strictLowerBilinearForm_apply_basis]
      simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
      rw [hdiag, strictLower_smul_sum_of_lt e B h t hh m (n h),
        strictLower_sum_smul_of_lt e B h t hh n (m h)]
      ring
    rw [hexp, zpow_add, map_mul]
    simp only [List.map_cons, List.prod_cons]
    calc g h ^ n h * (t.map fun k => g k ^ n k).prod *
          (g h ^ m h * (t.map fun k => g k ^ m k).prod)
        = g h ^ n h * (((t.map fun k => g k ^ n k).prod * g h ^ m h) *
            (t.map fun k => g k ^ m k).prod) := by simp only [mul_assoc]
      _ = g h ^ n h * ((χ ((-1 : Fˣ) ^ B (t.map fun k => n k • e k).sum (m h • e h)) *
            (g h ^ m h * (t.map fun k => g k ^ n k).prod)) *
            (t.map fun k => g k ^ m k).prod) := by rw [list_prod_mul_zpow hχ hg]
      _ = χ ((-1 : Fˣ) ^ B (t.map fun k => n k • e k).sum (m h • e h)) *
            (g h ^ (n h + m h) * ((t.map fun k => g k ^ n k).prod *
              (t.map fun k => g k ^ m k).prod)) := by
          rw [zpow_add]
          simp only [mul_assoc]
          rw [(hcomm _ _).left_comm]
      _ = _ := by
          rw [ih ht]
          simp only [mul_assoc]
          rw [(hcomm _ (g h ^ (n h + m h))).left_comm]

end OrderedProducts

private theorem list_prod_map_zpow_single {κ H : Type*} [DecidableEq κ] [Group H] (f : κ → H)
    (k : κ) :
    ∀ l : List κ, l.Nodup →
      (l.map fun j => f j ^ (Finsupp.single k (1 : ℤ) j)).prod = if k ∈ l then f k else 1
  | [], _ => by simp
  | j :: t, hl => by
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, list_prod_map_zpow_single f k t ht]
    by_cases hjk : j = k
    · subst hjk
      simp [hj]
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hkj, hjk]

section Lift

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (B : LinearMap.BilinForm ℤ (CorootLattice p))
    {H : Type v} [Group H]

/-- The product in increasing simple-coroot order of the indicated integer powers of a family
indexed by the simple coroots. -/
def orderedSimpleCorootImage (g : p.base.support → H) (n : Fin (Nat.card p.base.support) → ℤ) :
    H :=
  ((Finset.univ.sort (· ≤ ·)).map fun k => g ((simpleCorootOrder p).symm k) ^ n k).prod

variable (χ : Fˣ →* H) (hχ : χ.range ≤ Subgroup.center H) (g : p.base.support → H)
    (hg : ∀ i j, ⁅g i, g j⁆ =
      χ ((-1 : Fˣ) ^ B (simpleCorootBasis p i) (simpleCorootBasis p j)))

private theorem orderedSimpleCoroot_sort_pairwise :
    (Finset.univ.sort (· ≤ ·) : List (Fin (Nat.card p.base.support))).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2

include hχ hg in
private theorem orderedSimpleCorootImage_mul (v w : CorootLattice p) :
    orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr v) *
        orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr w) =
      χ ((-1 : Fˣ) ^ rigidifiedCorootForm p B v w) *
        orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr (v + w)) := by
  have hg' : ∀ k l : Fin (Nat.card p.base.support),
      ⁅g ((simpleCorootOrder p).symm k), g ((simpleCorootOrder p).symm l)⁆ =
        χ ((-1 : Fˣ) ^ B (orderedSimpleCorootBasis p k) (orderedSimpleCorootBasis p l)) := by
    intro k l
    rw [orderedSimpleCorootBasis_apply, orderedSimpleCorootBasis_apply, hg]
  have h := list_prod_mul_list_prod (e := orderedSimpleCorootBasis p) (B := B) hχ hg'
    _ (orderedSimpleCoroot_sort_pairwise p) ((orderedSimpleCorootBasis p).repr v)
    ((orderedSimpleCorootBasis p).repr w)
  rw [sorted_sum_basis_repr, sorted_sum_basis_repr] at h
  unfold orderedSimpleCorootImage
  rw [h, map_add]
  rfl

/-- The homomorphism from the rigidified coroot extension determined by a central homomorphism
from the units and by images of the simple lifts with the prescribed commutators. -/
def rigidifiedCorootLift : RigidifiedCorootExtension p B →* H where
  toFun x := χ (corootUnitCoordinate p B x) *
    orderedSimpleCorootImage p g
      ((orderedSimpleCorootBasis p).repr ((rigidifiedCorootGroupExtension p B).rightHom x).toAdd)
  map_one' := by
    change χ 1 * orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr 0) = 1
    simp [orderedSimpleCorootImage]
  map_mul' x y := by
    have hcomm : ∀ (a : Fˣ) (z : H), Commute z (χ a) := fun a z =>
      Subgroup.mem_center_iff.mp (hχ ⟨a, rfl⟩) z
    obtain ⟨v, a, rfl⟩ : ∃ v a, x = LatticeSignExtension.mk F (rigidifiedCorootForm p B) v a :=
      ⟨((rigidifiedCorootGroupExtension p B).rightHom x).toAdd, corootUnitCoordinate p B x, rfl⟩
    obtain ⟨w, b, rfl⟩ : ∃ w b, y = LatticeSignExtension.mk F (rigidifiedCorootForm p B) w b :=
      ⟨((rigidifiedCorootGroupExtension p B).rightHom y).toAdd, corootUnitCoordinate p B y, rfl⟩
    rw [LatticeSignExtension.mk_mul]
    change χ (a * b * (-1 : Fˣ) ^ rigidifiedCorootForm p B v w) *
        orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr (v + w)) =
      χ a * orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr v) *
        (χ b * orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr w))
    rw [mul_assoc (χ a), (hcomm _ _).left_comm, orderedSimpleCorootImage_mul p B χ hχ g hg,
      map_mul, map_mul]
    simp only [mul_assoc]

@[simp] theorem rigidifiedCorootLift_inl (a : Fˣ) :
    rigidifiedCorootLift p B χ hχ g hg ((rigidifiedCorootGroupExtension p B).inl a) = χ a := by
  change χ a * orderedSimpleCorootImage p g ((orderedSimpleCorootBasis p).repr 0) = χ a
  simp [orderedSimpleCorootImage]

theorem rigidifiedCorootLift_comp_inl :
    (rigidifiedCorootLift p B χ hχ g hg).comp (rigidifiedCorootGroupExtension p B).inl = χ :=
  MonoidHom.ext (rigidifiedCorootLift_inl p B χ hχ g hg)

@[simp] theorem rigidifiedCorootLift_simpleCorootLift (i : p.base.support) :
    rigidifiedCorootLift p B χ hχ g hg (simpleCorootLift p B i) = g i := by
  change χ 1 * orderedSimpleCorootImage p g
    ((orderedSimpleCorootBasis p).repr (simpleCorootBasis p i)) = g i
  have hrepr : (orderedSimpleCorootBasis p).repr (simpleCorootBasis p i) =
      Finsupp.single (simpleCorootOrder p i) 1 := by
    rw [← (orderedSimpleCorootBasis p).repr_self (simpleCorootOrder p i),
      orderedSimpleCorootBasis_apply, Equiv.symm_apply_apply]
  rw [map_one, one_mul, hrepr]
  unfold orderedSimpleCorootImage
  rw [list_prod_map_zpow_single _ _ _ (Finset.sort_nodup _ _)]
  simp

/-- Homomorphisms from the rigidified coroot extension agreeing on the coefficients and on the
distinguished simple lifts are equal. -/
theorem rigidifiedCoroot_hom_ext {M : Type*} [Monoid M]
    {f₁ f₂ : RigidifiedCorootExtension p B →* M}
    (hinl : f₁.comp (rigidifiedCorootGroupExtension p B).inl =
      f₂.comp (rigidifiedCorootGroupExtension p B).inl)
    (hlift : ∀ i, f₁ (simpleCorootLift p B i) = f₂ (simpleCorootLift p B i)) : f₁ = f₂ :=
  MonoidHom.eq_of_eqOn_dense (rigidifiedCoroot_generates p B) (by
    rintro x (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact DFunLike.congr_fun hinl a
    · exact hlift i)

/-- The lift is the unique homomorphism with the prescribed values on the coefficients and on
the distinguished simple lifts. -/
theorem rigidifiedCorootLift_unique (f : RigidifiedCorootExtension p B →* H)
    (hinl : f.comp (rigidifiedCorootGroupExtension p B).inl = χ)
    (hlift : ∀ i, f (simpleCorootLift p B i) = g i) :
    f = rigidifiedCorootLift p B χ hχ g hg :=
  rigidifiedCoroot_hom_ext p B ((rigidifiedCorootLift_comp_inl p B χ hχ g hg).symm ▸ hinl)
    (fun i => (hlift i).trans (rigidifiedCorootLift_simpleCorootLift p B χ hχ g hg i).symm)

end Lift

end Langlands.Covering.BrylinskiDeligne
