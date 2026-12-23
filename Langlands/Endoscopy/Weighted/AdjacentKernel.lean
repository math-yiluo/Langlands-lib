import Langlands.Endoscopy.Weighted.WeylPeriod

/-! # Norms in the kernel of adjacent roots -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal

/-- Two families of simple roots and coroots with block diagonal Cartan matrix
of type A₂. The parameter group may be a product over the blocks. -/
structure Adjacent (T P : Type*) [CommGroup T] [CommGroup P] where
  α : T →* P
  β : T →* P
  a : P →* T
  b : P →* T
  aa : ∀ t, α (a t) = t ^ 2
  ab : ∀ t, α (b t) = t⁻¹
  ba : ∀ t, β (a t) = t⁻¹
  bb : ∀ t, β (b t) = t ^ 2

namespace Adjacent
variable {T P A K I : Type*} [CommGroup T] [CommGroup P] [CommGroup A] [CommGroup K]
  (R : Adjacent T P)

def kernel : Subgroup T := R.α.ker ⊓ R.β.ker

theorem mem_kernel (x : T) : x ∈ R.kernel ↔ R.α x = 1 ∧ R.β x = 1 := Iff.rfl

/-- Subtract the adjugate of the Cartan matrix from three times the input. -/
def clear (x : T) : T :=
  x ^ 3 / (R.a (R.α x ^ 2 * R.β x) * R.b (R.α x * R.β x ^ 2))

theorem clear_mem (x : T) : R.clear x ∈ R.kernel := by
  rw [mem_kernel, clear]
  constructor
  · rw [map_div, map_pow, map_mul, R.aa, R.ab]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_pow, ofMul_inv, ofMul_one]
    abel
  · rw [map_div, map_pow, map_mul, R.ba, R.bb]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_pow, ofMul_inv, ofMul_one]
    abel

theorem clear_eq {x : T} (h : x ∈ R.kernel) : R.clear x = x ^ 3 := by
  obtain ⟨ha, hb⟩ := (R.mem_kernel x).mp h
  simp [clear, ha, hb]

theorem clear_pow (x : T) (n : ℕ) : R.clear (x ^ n) = R.clear x ^ n := by
  simp only [clear, map_pow, map_mul, div_pow, mul_pow]
  simp only [← pow_mul, Nat.mul_comm n]

theorem square (hT : ∀ x : T, ∃ y, y ^ 2 = x) (x : T) (hx : x ∈ R.kernel) :
    ∃ y ∈ R.kernel, y ^ 2 = x := by
  obtain ⟨y, hy⟩ := hT x
  refine ⟨R.clear y / x, R.kernel.div_mem (R.clear_mem _) hx, ?_⟩
  rw [div_pow, ← clear_pow, hy, clear_eq R hx, show 3 = 2 + 1 from rfl, pow_succ,
    mul_div_cancel_left]

variable {T' P' : Type*} [CommGroup T'] [CommGroup P'] (S : Adjacent T' P')

/-- Compatibility of the two root and coroot systems with a homomorphism. -/
structure Map (e : T →* T') (f : P →* P') : Prop where
  root₁ : ∀ x, S.α (e x) = f (R.α x)
  root₂ : ∀ x, S.β (e x) = f (R.β x)
  coroot₁ : ∀ y, e (R.a y) = S.a (f y)
  coroot₂ : ∀ y, e (R.b y) = S.b (f y)

variable {R S} {e : T →* T'} {f : P →* P'}

theorem Map.clear (F : R.Map S e f) (x : T) : e (R.clear x) = S.clear (e x) := by
  rw [Adjacent.clear, Adjacent.clear, map_div, map_pow, map_mul, F.coroot₁, F.coroot₂,
    F.root₁, F.root₂]
  simp only [map_mul, map_pow]

theorem Map.lift_cube (F : R.Map S e f) (he : Function.Surjective e)
    (x : T') (hx : x ∈ S.kernel) : ∃ y ∈ R.kernel, e y = x ^ 3 := by
  obtain ⟨y, rfl⟩ := he x
  exact ⟨_, R.clear_mem y, (F.clear y).trans (S.clear_eq hx)⟩

variable (R) (F : A ≃* (I → K)) (i : I)

/-- On the enlarged torus, kill the two root projections and the
unordered coordinate of their orbit. -/
def slice : Subgroup (T × A) :=
  R.kernel.prod (((Pi.evalMonoidHom _ i).comp F.toMonoidHom).ker)

theorem mem_slice (u : T × A) : u ∈ R.slice F i ↔ u.1 ∈ R.kernel ∧ F u.2 i = 1 := Iff.rfl

/-- On this subgroup the reflection only permutes auxiliary coordinates. -/
structure Permutes (s : MulAut (T × A)) where
  back : I → I
  base : ∀ u ∈ R.slice F i, (s u).1 = u.1
  aux : ∀ u ∈ R.slice F i, ∀ j, F (s u).2 j = F u.2 (back j)

variable {R F i} {s : MulAut (T × A)} (D : R.Permutes F i s)

include D in
theorem Permutes.norm (hT : ∀ x : T, ∃ y, y ^ 2 = x) (hK : ∀ x : K, ∃ y, y ^ 2 = x)
    (u : T × A) (hu : u ∈ R.slice F i) (hs : s u = u) :
    ∃ v ∈ R.slice F i, u = v * s v := by
  classical
  obtain ⟨a, ha, ha'⟩ := R.square hT u.1 ((R.mem_slice F i u).mp hu).1
  have hh (k : K) : ∃ t, t ^ 2 = k ∧ (k = 1 → t = 1) := by
    by_cases h : k = 1
    · exact ⟨1, by simp [h], fun _ => rfl⟩
    obtain ⟨t, ht⟩ := hK k
    exact ⟨t, ht, fun e => (h e).elim⟩
  choose r hr hr₁ using hh
  let v := (a, F.symm (fun j => r (F u.2 j)))
  have hv : v ∈ R.slice F i := by
    rw [mem_slice]
    exact ⟨ha, by simp only [v, MulEquiv.apply_symm_apply]; exact hr₁ _ ((R.mem_slice F i u).mp hu).2⟩
  refine ⟨v, hv, Prod.ext ?_ (F.injective ?_)⟩
  · rw [Prod.fst_mul, D.base _ hv, ← pow_two, ha']
  · rw [Prod.snd_mul, map_mul]
    ext j
    have he := D.aux u hu j
    rw [hs] at he
    rw [Pi.mul_apply, D.aux v hv]
    simp only [v, MulEquiv.apply_symm_apply, ← he, ← pow_two, hr]

variable {H : Type*} [Group H] {g : H} {X : TorusComplex H (T × A) (T' × A)}

/-- The geometric subgroups for testing the reflection period. -/
def normKernel (R : Adjacent T P) (S : Adjacent T' P') (F : A ≃* (I → K)) (i : I)
    (D₀ : R.Permutes F i (X.act₀ g)) (D₁ : S.Permutes F i (X.act₁ g))
    (hT : ∀ x : T, ∃ y, y ^ 2 = x) (hT' : ∀ x : T', ∃ y, y ^ 2 = x)
    (hK : ∀ x : K, ∃ y, y ^ 2 = x)
    (hg : ∀ h, h * g = g * h → ∀ v ∈ S.slice F i, X.act₁ h v ∈ S.slice F i)
    (hd : ∀ u ∈ R.slice F i, X.d u ∈ S.slice F i) : NormKernel X g where
  cochain := R.slice F i
  point := S.slice F i
  stable := hg
  differential := hd
  norm₀ := D₀.norm hT hK
  norm₁ := D₁.norm hT' hK

variable {A' K' : Type*} [CommGroup A'] [CommGroup K'] {F' : A' ≃* (I → K')}
  {s' : MulAut (T' × A')}

/-- Fixed logarithms in the root kernel after cubing, with the auxiliary
coordinates lifted by a single section preserving the identity. -/
theorem Map.fixed_cube (J : R.Map S e f) (he : Function.Surjective e)
    (D : R.Permutes F i s) (D' : S.Permutes F' i s') (hb : D.back = D'.back)
    (q : A →* A') (w : K →* K') (hw : Function.Surjective w)
    (hq : ∀ a j, F' (q a) j = w (F a j)) (x : T' × A')
    (hx : x ∈ S.slice F' i) (hs : s' x = x) :
    ∃ y ∈ R.slice F i, s y = y ∧ e.prodMap q y = x ^ 3 := by
  classical
  obtain ⟨a, ha, he'⟩ := J.lift_cube he _ ((S.mem_slice F' i x).mp hx).1
  have hh (k : K') : ∃ t, w t = k ^ 3 ∧ (k = 1 → t = 1) := by
    by_cases h : k = 1
    · exact ⟨1, by simp [h], fun _ => rfl⟩
    obtain ⟨t, ht⟩ := hw (k ^ 3)
    exact ⟨t, ht, fun e => (h e).elim⟩
  choose r hr hr₁ using hh
  let y := (a, F.symm (fun j => r (F' x.2 j)))
  have hy : y ∈ R.slice F i := by
    rw [mem_slice]
    refine ⟨ha, ?_⟩
    simp only [y, MulEquiv.apply_symm_apply]
    exact hr₁ _ ((S.mem_slice F' i x).mp hx).2
  refine ⟨y, hy, Prod.ext (D.base _ hy) (F.injective ?_), Prod.ext he' (F'.injective ?_)⟩
  · ext j
    have h := D'.aux x hx j
    rw [hs] at h
    rw [D.aux _ hy, hb]
    simp only [y, MulEquiv.apply_symm_apply, ← h]
  · change F' (q y.2) = F' (x.2 ^ 3)
    ext j
    rw [hq, map_pow, Pi.pow_apply]
    simp only [y, MulEquiv.apply_symm_apply, hr]

end Adjacent
end Langlands.Endoscopy.Weighted.WeylCup
