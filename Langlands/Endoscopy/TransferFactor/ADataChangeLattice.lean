import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationStatement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Coinvariants

/-! # The signed permutation lattice of a root orbit -/

noncomputable section

open Classical Representation

namespace Langlands.Endoscopy.TransferFactor.ADataChange

universe u

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}

/-- A choice of one positive root in each pair. No compatibility with addition
or with the Galois action is required. -/
structure Gauge (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) where
  roots : IsGaloisRootSet ρ R
  pos : X → Prop
  flip : ∀ x ∈ R, pos (-x) ↔ ¬ pos x

namespace Gauge

variable (g : Gauge ρ R)

include g in
theorem ne_neg {x : X} (hx : x ∈ R) : x ≠ -x := by
  intro h
  have := g.flip x hx
  rw [← h] at this
  exact iff_not_self this

include g in
theorem mem_neg (x : X) : -x ∈ R ↔ x ∈ R :=
  ⟨fun h => by simpa using g.roots.neg_mem _ h, g.roots.neg_mem _⟩

include g in
theorem mem_galois (σ : K ≃ₐ[F] K) (x : X) : ρ σ x ∈ R ↔ x ∈ R :=
  ⟨fun h => by simpa only [inv_self_apply] using g.roots.galois_mem σ⁻¹ _ h,
    g.roots.galois_mem σ _⟩

/-- Odd integer-valued functions supported on the roots. -/
def signed (R : Finset X) : Submodule ℤ (X → ℤ) where
  carrier := {f | (∀ x, x ∉ R → f x = 0) ∧ ∀ x, f (-x) = -f x}
  zero_mem' := by simp
  add_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun x hx => by simp [hf x hx, hh x hx], fun x => by simp [hf', hh', add_comm]⟩
  smul_mem' := by
    rintro n f ⟨hf, hf'⟩
    exact ⟨fun x hx => by simp [hf x hx], fun x => by simp [hf']⟩

instance : Module.Finite ℤ (signed R) := by
  let i : signed R →ₗ[ℤ] (↥R → ℤ) :=
    { toFun := fun f x => f.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective i
  intro f h he
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ R
  · exact congrFun he ⟨x, hx⟩
  · rw [f.property.1 x hx, h.property.1 x hx]

include g in
theorem outside_neg {x : X} (hx : x ∉ R) : -x ∉ R := mt (g.mem_neg x).mp hx

/-- The vector attached to `x` is the difference of the delta functions
at `x` and `-x`. It is zero off the root set. -/
def vec (g : Gauge ρ R) (x : X) : signed R :=
  if hx : x ∈ R then
    ⟨fun t => (if t = x then 1 else 0) - (if -t = x then 1 else 0), by
      constructor
      · intro t ht
        have h : t ≠ x := fun e => ht (e ▸ hx)
        have h' : -t ≠ x := fun e => g.outside_neg ht (e ▸ hx)
        simp [h, h']
      · intro t
        simp⟩
  else 0

theorem vec_apply {x : X} (hx : x ∈ R) (t : X) :
    (g.vec x).val t = (if t = x then 1 else 0) - (if -t = x then 1 else 0) := by
  rw [vec, dite_eq_left hx]

theorem vec_neg {x : X} (hx : x ∈ R) : g.vec (-x) = -g.vec x := by
  apply Subtype.ext
  funext t
  change (g.vec (-x)).val t = -(g.vec x).val t
  rw [g.vec_apply (g.roots.neg_mem _ hx), g.vec_apply hx]
  simp [neg_eq_iff_eq_neg]

/-- The signed permutation action. -/
def action (g : Gauge ρ R) : Representation ℤ (K ≃ₐ[F] K) (signed R) where
  toFun σ :=
    { toFun := fun f => ⟨fun t => f.val (ρ σ⁻¹ t),
        fun t ht => f.property.1 _ (mt (g.mem_galois _ t).mp ht),
        fun t => by simp only [map_neg, f.property.2]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f t
    change f.val (ρ (1 : K ≃ₐ[F] K)⁻¹ t) = f.val t
    simp
  map_mul' := by
    intro σ τ
    ext f t
    change f.val (ρ (σ * τ)⁻¹ t) = f.val (ρ τ⁻¹ (ρ σ⁻¹ t))
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]

theorem action_vec (σ : K ≃ₐ[F] K) {x : X} (hx : x ∈ R) :
    g.action σ (g.vec x) = g.vec (ρ σ x) := by
  apply Subtype.ext
  funext t
  change (g.vec x).val (ρ σ⁻¹ t) = _
  rw [g.vec_apply hx, g.vec_apply (g.roots.galois_mem σ _ hx), ← map_neg]
  have h (u : X) : ρ σ⁻¹ u = x ↔ u = ρ σ x := by
    constructor
    · rintro rfl'
      rw [← rfl', self_inv_apply]
    · intro e
      rw [e, inv_self_apply]
  simp only [h]

theorem action_open (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K))) :
    IsOpen (g.action.asGroupHom.ker : Set (K ≃ₐ[F] K)) := by
  refine Subgroup.isOpen_mono ?_ ho
  intro σ hσ
  have h : ρ σ⁻¹ = 1 := congrArg Units.val
    (MonoidHom.mem_ker.mp (ρ.asGroupHom.ker.inv_mem hσ))
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [asGroupHom_apply]
  ext f t
  change f.val (ρ σ⁻¹ t) = f.val t
  rw [h, Module.End.one_apply]

/-- Any odd family of values on the roots extends additively to the lattice. -/
def lift {Y : Type*} [AddCommGroup Y] (y : X → Y) : signed R →+ Y where
  toFun f := ∑ x ∈ R.filter g.pos, f.val x • y x
  map_zero' := by simp
  map_add' := by
    intro f h
    simp [add_smul, Finset.sum_add_distrib]

theorem lift_vec {Y : Type*} [AddCommGroup Y] {y : X → Y}
    (hy : ∀ x ∈ R, y (-x) = -y x) {x : X} (hx : x ∈ R) :
    g.lift y (g.vec x) = y x := by
  change ∑ t ∈ R.filter g.pos, (g.vec x).val t • y t = _
  simp only [g.vec_apply hx, sub_smul, neg_eq_iff_eq_neg, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, hx, g.roots.neg_mem x hx,
    true_and, g.flip x hx, hy x hx]
  by_cases h : g.pos x <;> simp [h]

theorem expansion (f : signed R) :
    ∑ x ∈ R.filter g.pos, f.val x • g.vec x = f := by
  apply Subtype.ext
  funext t
  change ((signed R).subtype (∑ x ∈ R.filter g.pos, f.val x • g.vec x)) t = _
  rw [map_sum, Finset.sum_apply]
  have h (x : X) (hx : x ∈ R.filter g.pos) :
      (signed R).subtype (f.val x • g.vec x) t =
        (if t = x then f.val x else 0) - (if -t = x then f.val x else 0) := by
    change f.val x • (g.vec x).val t = _
    rw [g.vec_apply (Finset.mem_filter.mp hx).1]
    simp [mul_sub, mul_ite]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases ht : t ∈ R
  · by_cases hp : g.pos t <;> simp [ht, hp, g.roots.neg_mem _ ht, g.flip t ht, f.property.2]
  · simp [ht, g.outside_neg ht, f.property.1 t ht]

theorem lift_galois {Y : Type*} [AddCommGroup Y] {y : X → Y}
    {τ : Representation ℤ (K ≃ₐ[F] K) Y}
    (hy : ∀ x ∈ R, y (-x) = -y x)
    (hσ : ∀ σ, ∀ x ∈ R, y (ρ σ x) = τ σ (y x)) (σ : K ≃ₐ[F] K) (f : signed R) :
    g.lift y (g.action σ f) = τ σ (g.lift y f) := by
  rw [← g.expansion f]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hm := (Finset.mem_filter.mp hx).1
  rw [g.action_vec σ hm, g.lift_vec hy hm, g.lift_vec hy (g.roots.galois_mem σ x hm), hσ σ x hm]

variable {Y : Type u} [AddCommGroup Y] {τ : Representation ℤ (K ≃ₐ[F] K) Y}

/-- In a single orbit the coinvariants have at most two elements. Every
nonzero class is the class of any chosen signed basis vector. -/
theorem coinvariant (e : signed R ≃+ Y)
    (he : ∀ σ m, e (g.action σ m) = τ σ (e m)) {a : X} (ha : a ∈ R)
    (htrans : ∀ x ∈ R, ∃ σ, ρ σ a = x)
    (c : Coinvariants τ) (hc : c ≠ 0) :
    c = Coinvariants.mk τ (e (g.vec a)) := by
  let w := Coinvariants.mk τ (e (g.vec a))
  have hw (x : X) (hx : x ∈ R) : Coinvariants.mk τ (e (g.vec x)) = w := by
    obtain ⟨σ, rfl⟩ := htrans x hx
    rw [← g.action_vec σ ha, he, Coinvariants.mk_self_apply]
  have htwo : (2 : ℤ) • w = 0 := by
    have h := hw (-a) (g.roots.neg_mem a ha)
    rw [g.vec_neg ha, map_neg, map_neg] at h
    change -w = w at h
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective τ c
  obtain ⟨m, rfl⟩ := e.surjective y
  have hsum : Coinvariants.mk τ (e m) = (∑ x ∈ R.filter g.pos, m.val x) • w := by
    conv_lhs => rw [← g.expansion m]
    simp only [map_sum, map_zsmul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hw x (Finset.mem_filter.mp hx).1]
  rw [hsum] at hc ⊢
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (∑ x ∈ R.filter g.pos, m.val x)
  · exfalso
    apply hc
    rw [hk, mul_comm, mul_smul, htwo, smul_zero]
  · rw [hk, add_smul, mul_comm, mul_smul, htwo, smul_zero, zero_add, one_smul]

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

/-- Realization respects the prescribed odd family of cocharacters. -/
theorem realize [IsSepClosure F K] (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp)
    {y : X → cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hy : ∀ x ∈ R, y (-x) = -y x)
    (hσ : ∀ σ, ∀ x ∈ R, y (ρ σ x) = cocharacterLattice.galoisRepresentation F K T σ (y x)) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (f : S ⟶ T)
      (e : signed R ≃+ cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)),
      IsTorus S.toGrp ∧
      (∀ σ m, e (g.action σ m) = cocharacterLattice.galoisRepresentation F K S σ (e m)) ∧
      ∀ x ∈ R, e (g.vec x) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = y x := by
  obtain ⟨S, f, e, hS, he, hf⟩ :=
    hr F K (signed R) g.action (g.action_open ho) T hT (g.lift y) (g.lift_galois hy hσ)
  exact ⟨S, f, e, hS, he, fun x hx => (hf _).trans (g.lift_vec hy hx)⟩

end Gauge

end Langlands.Endoscopy.TransferFactor.ADataChange
