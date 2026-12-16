import Langlands.Endoscopy.Real.RealEllipticSplittingStatement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.BigOperators.Fin

/-! # Computing the splitting cocycle by successive rank one factorizations -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticSplitting Matrix.SpecialLinearGroup

namespace EllipticKostant

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ

def upper (z : ℂ) : SL := transvection zero_ne_one z

def lower (z : ℂ) : SL := transvection one_ne_zero z

/-- Langlands–Shelstad convention for the lift of a simple reflection. -/
def lift : SL := upper 1 * lower (-1) * upper 1

def diagonal (z : ℂˣ) : SL := diag2 z.val z.ne_zero

def reflection (z : ℂˣ) : SL := diagonal z * lift

theorem rank_one (z : ℂˣ) :
    lower (z⁻¹).val * reflection z = upper z.val * lower (-(z⁻¹).val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, diagonal, lift, upper, lower, diag2_coe, transvection_coe,
      Matrix.mul_apply, Fin.sum_univ_two]

variable {G L X : Type*} [Group G] [MulAction G L] [CommGroup X] {n : ℕ}

/-- The big cell with trivial torus coordinate. -/
def Normalized (U V : Subgroup G) (g : G) : Prop :=
  ∃ u ∈ U, ∃ v ∈ V, g = u * v

/-- Simple root coordinates on the negative unipotent group and on the Lie algebra,
restricted to the toral elements along a word. `c` scales the positive pinning. -/
structure Coordinates (U V : Subgroup G) (φ : Fin n → SL →* G)
    (H : Fin (n+1) → L) (Z : L) (a c : Fin n → ℂˣ) where
  coeff : Fin n → L → ℂ
  radical : Fin n → Subgroup G
  pos (i) (t : ℂ) : φ i (upper t) ∈ U
  neg (i) (t : ℂ) : φ i (lower t) ∈ V
  decompose (i) (v : G) : v ∈ V → ∃ t : ℂ, ∃ r ∈ radical i, v = φ i (lower t) * r
  conjugate (i) (r : G) : r ∈ radical i → ∀ z : ℂˣ,
    (φ i (reflection z))⁻¹ * r * φ i (reflection z) ∈ V
  simple (i : Fin n) (t : ℂ) (r : G) : r ∈ radical i →
    coeff i ((φ i (lower t) * r) • H i.castSucc) = t * (a i).val
  section_coeff (i) (u : G) : u ∈ U → coeff i (u • Z) = ((c i)⁻¹).val
  fixes (i : Fin n) (z : ℂˣ) : φ i (diagonal z) • H i.castSucc = H i.castSucc
  reflects (i : Fin n) : φ i lift • H i.succ = H i.castSucc

variable {U V : Subgroup G} {φ : Fin n → SL →* G} {H : Fin (n+1) → L} {Z : L}
  {a c : Fin n → ℂˣ}

def factor (φ : Fin n → SL →* G) (a c : Fin n → ℂˣ) (i : Fin n) : G :=
  φ i (reflection (c i * a i))

theorem Coordinates.step (d : Coordinates U V φ H Z a c) (i : Fin n)
    (g : G) (hg : Normalized U V g) (he : g • H i.castSucc = Z) :
    Normalized U V (g * factor φ a c i) ∧ (g * factor φ a c i) • H i.succ = Z := by
  constructor
  · obtain ⟨u,hu,v,hv,rfl⟩ := hg
    obtain ⟨t,r,hr,rfl⟩ := d.decompose i v hv
    have h := d.simple i t r hr
    rw [mul_smul] at he
    replace he := (eq_inv_smul_iff.mpr he)
    have ht : t = ((c i * a i)⁻¹).val := by
      rw [he, d.section_coeff i _ (U.inv_mem hu)] at h
      rw [mul_inv_rev, Units.val_mul, mul_comm]
      exact (mul_right_cancel₀ (a i).ne_zero) (by rw [← h, mul_assoc, Units.inv_mul, mul_one])
    let z := c i * a i
    let w := φ i (reflection z)
    refine ⟨u * φ i (upper z.val), U.mul_mem hu (d.pos _ _),
      φ i (lower (-(z⁻¹).val)) * (w⁻¹ * r * w), V.mul_mem (d.neg _ _) (d.conjugate _ _ hr z), ?_⟩
    rw [ht]
    change u * (φ i (lower (z⁻¹).val) * r) * w = _
    have hrank : φ i (lower (z⁻¹).val) * w = φ i (upper z.val) * φ i (lower (-(z⁻¹).val)) := by
      rw [← map_mul, rank_one, map_mul]
    rw [mul_assoc u (φ i (upper _)), ← mul_assoc (φ i (upper _)), ← hrank]
    group
  · rw [mul_smul, factor, reflection, map_mul, mul_smul, d.reflects, d.fixes, he]

theorem Coordinates.walk (d : Coordinates U V φ H Z a c) (g : G) (hg : Normalized U V g)
    (he : g • H 0 = Z) (j : Fin (n+1)) :
    Normalized U V (g * Fin.partialProd (factor φ a c) j) ∧
      (g * Fin.partialProd (factor φ a c) j) • H j = Z := by
  induction j using Fin.induction with
  | zero => simpa using And.intro hg he
  | succ i ih =>
    rw [Fin.partialProd_succ, ← mul_assoc]
    exact d.step i _ ih.1 ih.2

/-- Prefixes of the product for the original pinning. -/
def representative (φ : Fin n → SL →* G) : Fin (n+1) → G :=
  Fin.partialProd (fun i => φ i lift)

variable {ι : Point X →* G} {l : Fin n → X →* Multiplicative ℤ}

/-- Pairings with the successive coroots transported by the preceding reflections. -/
def Coroots (ι : Point X →* G) (φ : Fin n → SL →* G)
    (l : Fin n → X →* Multiplicative ℤ) : Prop :=
  ∀ (i : Fin n) (z : ℂˣ), representative φ i.castSucc * φ i (diagonal z) =
    ι (evaluate (l i) z) * representative φ i.castSucc

theorem Coroots.prefix_eq (hl : Coroots ι φ l) (a c : Fin n → ℂˣ) (j : Fin (n+1)) :
    Fin.partialProd (factor φ a c) j =
      ι (Fin.partialProd (fun i => evaluate (l i) (c i * a i)) j) * representative φ j := by
  induction j using Fin.induction with
  | zero => simp [representative]
  | succ i ih =>
    rw [Fin.partialProd_succ, ih, Fin.partialProd_succ, map_mul ι, factor, reflection,
      map_mul, mul_assoc, ← mul_assoc (representative _ _), hl]
    unfold representative
    rw [Fin.partialProd_succ]
    simp only [mul_assoc]

theorem Coroots.product (hl : Coroots ι φ l) (a c : Fin n → ℂˣ) :
    Fin.partialProd (factor φ a c) (Fin.last n) =
      ι (correction l (c * a)) * representative φ (Fin.last n) := by
  rw [hl.prefix_eq]
  congr 2
  change Fin.partialProd (fun i => evaluate (l i) (c i * a i)) (Fin.last n) =
    ∏ i, evaluate (l i) (c i * a i)
  unfold Fin.partialProd
  rw [List.take_of_length_le (by simp), Fin.prod_ofFn]

theorem Normalized.unique {T : Subgroup G} (ho : U ⊓ (V ⊔ T) = ⊥) (ht : V ⊓ T = ⊥)
    {g h : G} (hg : Normalized U V g) (hh : Normalized U V h) (he : g⁻¹ * h ∈ T) :
    g = h := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hg
  obtain ⟨w,hw,y,hy,rfl⟩ := hh
  have hw' : u⁻¹ * w ∈ U ⊓ (V ⊔ T) := by
    refine ⟨U.mul_mem (U.inv_mem hu) hw, ?_⟩
    have hv' : V ≤ V ⊔ T := le_sup_left
    have ht' : T ≤ V ⊔ T := le_sup_right
    rw [show u⁻¹ * w = v * ((u * v)⁻¹ * (w * y)) * y⁻¹ by group]
    exact (V ⊔ T).mul_mem ((V ⊔ T).mul_mem (hv' hv) (ht' he)) (hv' (V.inv_mem hy))
  rw [ho, Subgroup.mem_bot, inv_mul_eq_one] at hw'
  subst w
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
  have hy' : v⁻¹ * y ∈ V ⊓ T := ⟨V.mul_mem (V.inv_mem hv) hy, he⟩
  rw [ht, Subgroup.mem_bot, inv_mul_eq_one] at hy'
  rw [hy']

/-- Opposite radicals and a regular toral element, with compatible conjugations. -/
structure Rational (ι : Point X →* G) (U V : Subgroup G) (H : Fin (n+1) → L)
    (Z : L) (S : MulAut G) (τ : L → L) : Prop where
  opposite : U ⊓ (V ⊔ ι.range) = ⊥
  disjoint : V ⊓ ι.range = ⊥
  stableU : ∀ u ∈ U, S u ∈ U
  stableV : ∀ v ∈ V, S v ∈ V
  equivariant : ∀ (g : G) (x : L), τ (g • x) = S g • τ x
  real : τ Z = Z
  endpoint : τ (H 0) = H (Fin.last n)
  regular : ∀ g : G, g • H 0 = H 0 → g ∈ ι.range
  regular_end : ∀ g : G, g • H (Fin.last n) = H (Fin.last n) → g ∈ ι.range

variable {S : MulAut G} {τ : L → L}

theorem cocycle (d : Coordinates U V φ H Z a c) (hl : Coroots ι φ l)
    (hr : Rational ι U V H Z S τ) (g : G) (hg : Normalized U V g) (he : g • H 0 = Z) :
    g⁻¹ * S g = ι (correction l (c * a)) * representative φ (Fin.last n) := by
  obtain ⟨h₁,h₂⟩ := d.walk g hg he (Fin.last n)
  have h₃ : Normalized U V (S g) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hg
    exact ⟨S u,hr.stableU _ hu,S v,hr.stableV _ hv,map_mul S u v⟩
  have h₄ : S g • H (Fin.last n) = Z := by
    rw [← hr.endpoint, ← hr.equivariant, he, hr.real]
  rw [← hl.product, inv_mul_eq_iff_eq_mul]
  apply Normalized.unique hr.opposite hr.disjoint h₃ h₁
  apply hr.regular_end
  rw [mul_smul, h₂, ← h₄, inv_smul_smul]

end EllipticKostant

open EllipticKostant

universe u v w

/-- Splitting formula for any diagonalizer of a real conjugate of the section element.
The correction for arbitrary a-data and the ordinary boundary are separated. -/
def RealEllipticKostantStatement : Prop :=
  ∀ {G : Type u} {L : Type v} {X : Type w} [Group G] [MulAction G L] [CommGroup X]
    {n : ℕ} {U V : Subgroup G} {φ : Fin n → SL →* G} {H : Fin (n+1) → L} {Z : L}
    {a c : Fin n → ℂˣ} {ι : Point X →* G} {l : Fin n → X →* Multiplicative ℤ}
    {S : MulAut G} {τ : L → L},
    Coordinates U V φ H Z a c → Coroots ι φ l → Rational ι U V H Z S τ →
    (∃ g : G, Normalized U V g ∧ g • H 0 = Z) →
    ∀ (k h : G), S k = k → h • H 0 = k • Z →
    (∀ t, S (h * ι t * h⁻¹) = h * ι (sigma t) * h⁻¹) →
    ∃ d : Point X, ∀ b : Fin n → ℂˣ,
      transported ι S h (representative φ (Fin.last n)) (correction l b) =
        ι (correction l (b / (c * a)) * delta d)

namespace EllipticKostant

variable {G : Type u} {L : Type v} {X : Type w} [Group G] [MulAction G L] [CommGroup X]
  {n : ℕ} {U V : Subgroup G} {φ : Fin n → SL →* G} {H : Fin (n+1) → L} {Z : L}
  {a c : Fin n → ℂˣ} {ι : Point X →* G} {l : Fin n → X →* Multiplicative ℤ}
  {S : MulAut G} {τ : L → L}

theorem ordinary (hk : RealEllipticKostantStatement.{u,v,w})
    (d : Coordinates U V φ H Z a c) (hl : Coroots ι φ l) (hr : Rational ι U V H Z S τ)
    (hg : ∃ g : G, Normalized U V g ∧ g • H 0 = Z)
    (k h : G) (hreal : S k = k) (he : h • H 0 = k • Z)
    (hσ : ∀ t, S (h * ι t * h⁻¹) = h * ι (sigma t) * h⁻¹) :
    ∃ t : Point X, transported ι S h (representative φ (Fin.last n))
      (correction l (c * a)) = ι (delta t) := by
  obtain ⟨t,ht⟩ := hk d hl hr hg k h hreal he hσ
  exact ⟨t,by simpa using ht (c * a)⟩

/-- A positive change in pinning and positive rescaling of the a-data
preserve triviality even in the fixed point group. -/
theorem twisted (hk : RealEllipticKostantStatement.{u,v,w})
    (d : Coordinates U V φ H Z a c) (hl : Coroots ι φ l) (hr : Rational ι U V H Z S τ)
    (hg : ∃ g : G, Normalized U V g ∧ g • H 0 = Z)
    (k h : G) (hreal : S k = k) (he : h • H 0 = k • Z)
    (hσ : ∀ t, S (h * ι t * h⁻¹) = h * ι (sigma t) * h⁻¹)
    (hi : Function.Injective ι) (θ : MulAut X) (A : MulAut G)
    (hθ : ∀ t, A (ι t) = ι (t.comp θ.toMonoidHom)) (hc : Function.Commute A S)
    (hh : A h = h) (hn : A (representative φ (Fin.last n)) = representative φ (Fin.last n))
    (p : Equiv.Perm (Fin n)) (hp : ∀ i x, l i (θ x) = l (p i) x)
    (b : Fin n → ℂˣ) (hb : ∀ i, b (p i) = b i)
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ (c i : ℂ) = r)
    (ha : ∀ i, ∃ r : ℝ, 0 < r ∧ (a i : ℂ) = r * (b i : ℂ)) :
    ∃ t : cycles θ, transported ι S h (representative φ (Fin.last n)) (correction l b) =
      ι t.val ∧ classOf θ t = 1 := by
  refine splitting θ ι hi S A h _ hθ hc hh hn l p hp b (c * a) hb ?_
    (ordinary hk d hl hr hg k h hreal he hσ)
  intro i
  obtain ⟨s,hs,hs'⟩ := hpos i
  obtain ⟨r,hr',he'⟩ := ha i
  exact ⟨s*r,mul_pos hs hr',by rw [Pi.mul_apply, Units.val_mul, hs', he', Complex.ofReal_mul,
    mul_assoc]⟩

end EllipticKostant

end Langlands.Endoscopy.Real
