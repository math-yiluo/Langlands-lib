import Langlands.Endoscopy.Weighted.UnramifiedPairing

/-! # Normalized extensions to twisted spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

variable {G X : Type*} [Group G] {B : TwistedSpace G X}

/-- Data for extending a character of a rational group to its twisted
space. In the unramified application the coset `K o` is hyperspecial. -/
structure ExtensionData (B : TwistedSpace G X) where
  K : Subgroup G
  o : X
  χ : G →* ℂˣ
  trivial : ∀ k ∈ K, χ k = 1

namespace ExtensionData
variable (L : ExtensionData B)

/-- The twisted coset on which the value is prescribed. -/
def coset : Set X := (B.chart L.o) '' (L.K : Set G)

/-- Mœglin–Waldspurger I.6.3, extension normalized at the chosen coset. -/
def value (x : X) : ℂˣ := L.χ ((B.chart L.o).symm x)

theorem value_chart (g : G) : L.value (B.left g L.o) = L.χ g := by
  change L.χ ((B.chart L.o).symm (B.chart L.o g)) = _
  rw [Equiv.symm_apply_apply]

theorem value_of_mem {x : X} (hx : x ∈ L.coset) : L.value x = 1 := by
  obtain ⟨g, hg, rfl⟩ := hx
  exact (L.value_chart g).trans (L.trivial g hg)

theorem value_left (g : G) (x : X) : L.value (B.left g x) = L.χ g * L.value x := by
  obtain ⟨a, rfl⟩ := (B.left_bijective L.o).surjective x
  rw [← B.mul_left, L.value_chart, L.value_chart, map_mul]

theorem unique (f : X → ℂˣ) (hn : ∀ x ∈ L.coset, f x = 1)
    (he : ∀ g x, f (B.left g x) = L.χ g * f x) : f = L.value := by
  have ho : L.o ∈ L.coset := ⟨1, L.K.one_mem, B.one_left _⟩
  funext x
  obtain ⟨g, rfl⟩ := (B.left_bijective L.o).surjective x
  rw [he, hn _ ho, mul_one, L.value_chart]

theorem rebase {y : X} (hy : y ∈ L.coset) (x : X) : L.χ ((B.chart y).symm x) = L.value x := by
  have h : B.left ((B.chart y).symm x) y = x := (B.chart y).apply_symm_apply _
  simpa only [h, L.value_of_mem hy, mul_one] using (L.value_left ((B.chart y).symm x) y).symm

/-- Under right conjugation the ratio of values can be computed at any
base point, whether or not that point belongs to the chosen coset. -/
theorem value_conj (g : G) (x y : X) :
    L.value (B.conj g x) = (L.χ g)⁻¹ * L.χ (B.ad y g) * L.value x := by
  have ha : B.right y g = B.left (B.ad y g) y := ((B.chart y).apply_symm_apply (B.right y g)).symm
  obtain ⟨a, rfl⟩ := (B.left_bijective y).surjective x
  rw [TwistedSpace.conj, B.commute, B.commute, ha, L.value_left, L.value_left,
    L.value_left, L.value_left, map_inv]
  ac_rfl

/-- Centralizing a single point suffices for invariance on the entire space. -/
theorem value_conj_of_mem {g : G} {y : X} (hg : g ∈ B.centralizer y) (x : X) :
    L.value (B.conj g x) = L.value x := by
  have h := L.value_conj g y y
  rw [show B.conj g y = y from hg] at h
  have hr : (L.χ g)⁻¹ * L.χ (B.ad y g) = 1 := mul_right_cancel (h.symm.trans (one_mul _).symm)
  rw [L.value_conj g x y, hr, one_mul]

/-- In coordinates based at the semisimple part the value only sees the
ordinary character of the group element multiplying that part. -/
theorem value_conj_left (g a : G) (y : X) :
    L.value (B.left (g⁻¹ * a * g) y) = L.value (B.left a y) := by
  rw [L.value_left, L.value_left, map_mul, map_mul, map_inv, mul_right_comm (L.χ g)⁻¹,
    inv_mul_cancel, one_mul]

end ExtensionData

open Principal TwistedConjugacy LocalDuality

variable {Γ W U V U' V' H J X' L M G₁ X₁ : Type*}
  [Group Γ] [Group W] [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group H] [Group J] [MulDistribMulAction Γ H] [MulAction Γ X']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group G₁] {B₁ : TwistedSpace G₁ X₁} {B' : TwistedSpace J X'}
  {C : TorusComplex Γ U V} {D : TorusComplex W U' V'} {π : H →* J} {ρ : L →* M}
  {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Field (E i)]
  (P : TorusComplex.Pairing C D) (T : PinnedTorus C B' π) (Z : WeilTorus D ρ)
  (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i) (hreg : ∀ i, (r i).Regular (ν i))
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B)

/-- The two rational twisted spaces for the extended characters are
distinct from the geometric adjoint space in the pinned torus data. -/
def mwAbsoluteAt (δ : X₁) (γ : X) : ℂˣ :=
  mwAbsolute P T Z r ν hreg (lam₁.value δ) (lamZ.value γ)

theorem mwAbsoluteAt_cosets {δ : X₁} {γ : X} (hδ : δ ∈ lam₁.coset) (hγ : γ ∈ lamZ.coset) :
    mwAbsoluteAt P T Z r ν hreg lam₁ lamZ δ γ = mwAbsolute P T Z r ν hreg 1 1 := by
  rw [mwAbsoluteAt, lam₁.value_of_mem hδ, lamZ.value_of_mem hγ]

theorem mwAbsoluteAt_transport [TopologicalSpace Γ] {A : Type*} [CommGroup A]
    [MulDistribMulAction Γ A] {T' : PinnedTorus C B' π} {h : H} (t : T.Transport T' h)
    (j : KernelTorusMap A C) (z : Cocycle Γ A) (hlc : IsLocallyConstant z.val)
    (hz : ∀ σ, T.sc (j.incl (z.val σ)) = h⁻¹ * σ • h)
    (δ : X₁) (γ : X) {g : G} {y : X} (hg : g ∈ B.centralizer y) :
    mwAbsoluteAt P T' Z r ν hreg lam₁ lamZ δ (B.conj g γ) =
      mwAbsoluteAt P T Z r ν hreg lam₁ lamZ δ γ * j.character P Z.cycle (lcClass z hlc) := by
  rw [mwAbsoluteAt, lamZ.value_conj_of_mem hg, mwAbsoluteAt]
  exact mwAbsolute_transport P T Z r ν hreg _ _ t j z hlc hz

end Langlands.Endoscopy.Weighted
