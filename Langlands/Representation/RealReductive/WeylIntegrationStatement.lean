import Langlands.Representation.RealReductive.Cartan
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.OrbitalIntegral

/-!
# The Weyl integration formula on `⁰G`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with connected real points,
`WeylIntegrationStatement` asserts the Weyl integration formula on `⁰G = R.zeroGroup`
(Wallach, *Real Reductive Groups I* (1988), 2.4.4, printed p. 63; Knapp, *Representation
Theory of Semisimple Groups* (1986), Proposition 5.27, printed pp. 137–141): for θ-stable
representatives `H_1, …, H_r` of the conjugacy classes of Cartan subgroups of `⁰G`, a Haar
measure `μ` on `⁰G`, Haar measures `μ_j` on `H_j` and the compatible quotient measures `ν_j`,

`∫_{⁰G} f dμ = Σ_j |W(⁰G, H_j)|⁻¹ ∫_{H_j} |D(h)| ∫_{⁰G/H_j} f(g h g⁻¹) dν_j(ġ) dμ_j(h)`

for every `μ`-integrable `f`, with absolutely convergent iterated integrals.

The quotient is the Library's left coset space `LeftQuotient H = H\⁰G` of right cosets
`H x` (module `Langlands.Group.LeftQuotient`), on which `x ↦ f(x⁻¹ h x)` descends when `H`
centralizes `h`; `gH ↦ H g⁻¹` identifies it with `⁰G/H` and `f(g h g⁻¹)` with `f(x⁻¹ h x)`,
`x = g⁻¹`. The module defines this descended integrand (`centralizingOrbitFunction`) and
its integral (`cartanOrbitalIntegral`), and states the formula; it does not prove it.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

universe u v w

section OrbitFunction

variable {Γ : Type w} [Group Γ]

/-- `x ↦ f(x⁻¹ h x)` is invariant under left multiplication by any `c` that commutes with
`h`. -/
theorem conj_left_mul_of_mem_centralizer {H : Subgroup Γ} {h : Γ}
    (hH : H ≤ Subgroup.centralizer {h}) (f : Γ → ℂ) (c : H) (x : Γ) :
    f ((c.val * x)⁻¹ * h * (c.val * x)) = f (x⁻¹ * h * x) := by
  have hc := Subgroup.mem_centralizer_singleton_iff.mp (hH c.property)
  congr 1
  calc (c.val * x)⁻¹ * h * (c.val * x) = x⁻¹ * (c.val⁻¹ * (h * c.val)) * x := by group
    _ = x⁻¹ * h * x := by rw [← hc]; group

open Classical in
/-- **The orbit integrand on `H\Γ`**: for a subgroup `H` centralizing `h`, the function
`x ↦ f(x⁻¹ h x)` descended to the right cosets `H x` (`LeftQuotient H`); the zero function
when `H` does not centralize `h`. -/
def centralizingOrbitFunction (H : Subgroup Γ) (h : Γ) (f : Γ → ℂ) : LeftQuotient H → ℂ :=
  if hH : H ≤ Subgroup.centralizer {h} then
    descend H (fun x => f (x⁻¹ * h * x)) (conj_left_mul_of_mem_centralizer hH f)
  else 0

/-- When `H` centralizes `h`, the orbit integrand takes the value `f(x⁻¹ h x)` at `H x`. -/
theorem centralizingOrbitFunction_mk {H : Subgroup Γ} {h : Γ}
    (hH : H ≤ Subgroup.centralizer {h}) (f : Γ → ℂ) (x : Γ) :
    centralizingOrbitFunction H h f (Quotient.mk _ x) = f (x⁻¹ * h * x) := by
  simp [centralizingOrbitFunction, hH, descend_mk]

end OrbitFunction

section Cartan

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The Borel measurable structure for the quotient topology on `H\⁰G`, `H` the Cartan
subgroup of a Lie subalgebra `𝔥`. -/
scoped instance cartanQuotientMeasurableSpace (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    MeasurableSpace (LeftQuotient (R.cartanSubgroup 𝔥)) := borel _

scoped instance cartanQuotientBorelSpace (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    BorelSpace (LeftQuotient (R.cartanSubgroup 𝔥)) := ⟨rfl⟩

/-- **The orbital integral over `⁰G/H`** of `f : ⁰G → ℂ` at `h ∈ ⁰G`, for the Cartan subgroup
`H` of `𝔥` and a measure `ν` on `H\⁰G`: `∫ f(x⁻¹ h x) dν(H x)`, which is
`∫_{⁰G/H} f(g h g⁻¹) dġ` under `gH ↦ H g⁻¹`. It is the total Bochner integral of
`centralizingOrbitFunction`, so it is zero when `H` does not centralize `h` or the integrand
is not `ν`-integrable. -/
def cartanOrbitalIntegral (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (h : R.zeroGroup)
    (f : R.zeroGroup → ℂ) : ℂ :=
  ∫ q, centralizingOrbitFunction (R.cartanSubgroup 𝔥) h f q ∂ν

end Cartan

/-- **The Weyl integration formula on `⁰G`** (Wallach 1988, 2.4.4, printed p. 63, in the form
of 7.4.1, printed p. 243; Knapp 1986, Proposition 5.27, printed pp. 137–141). Let `R` have
connected real points and let `𝔥_1, …, 𝔥_r` be θ-stable Cartan subalgebras whose Cartan
subgroups `H_j = R.cartanSubgroup 𝔥_j` represent the `⁰G`-conjugacy classes of Cartan
subgroups of `⁰G`: no two are conjugate, and the Cartan subgroup of every Cartan subalgebra is
conjugate to one of them. Let `μ` be a Haar measure on `⁰G`, `μ_j` a (left and right
invariant) Haar measure on `H_j` and `ν_j` a measure on `H_j\⁰G` compatible with `μ` and
`μ_j` (`Langlands.QuotientIntegration.IsCompatible`). Then for every `μ`-integrable `f`, for
every `j`, the orbit integrand of `f` at `h` is `ν_j`-integrable for `μ_j`-almost every
`h ∈ H_j`, `h ↦ |D(h)| ∫ |f(x⁻¹ h x)| dν_j` is `μ_j`-integrable, and
`∫ f dμ = Σ_j |W(⁰G, H_j)|⁻¹ ∫_{H_j} |D(h)| ∫ f(x⁻¹ h x) dν_j dμ_j(h)`, where
`D = R.weylDiscriminant`. -/
def WeylIntegrationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ (r : ℕ) (𝔥 : Fin r → LieSubalgebra ℝ R.lieAlgebra),
      (∀ j, R.IsThetaStableCartan (𝔥 j)) →
      (∀ (i j : Fin r) (g : R.zeroGroup),
        (R.cartanSubgroup (𝔥 i)).map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (𝔥 j) →
          i = j) →
      (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra 𝔥' →
        ∃ (j : Fin r) (g : R.zeroGroup),
          (R.cartanSubgroup 𝔥').map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (𝔥 j)) →
      ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
        (μH : ∀ j, Measure (R.cartanSubgroup (𝔥 j))) [∀ j, (μH j).IsHaarMeasure]
        [∀ j, IsMulRightInvariant (μH j)]
        (ν : ∀ j, Measure (LeftQuotient (R.cartanSubgroup (𝔥 j)))),
        (∀ j, IsCompatible (R.cartanSubgroup (𝔥 j)) μ (μH j) (ν j)) →
        ∀ f : R.zeroGroup → ℂ, Integrable f μ →
          (∀ j, (∀ᵐ (h : R.cartanSubgroup (𝔥 j)) ∂(μH j),
              Integrable (centralizingOrbitFunction (R.cartanSubgroup (𝔥 j)) (h : R.zeroGroup) f)
                (ν j)) ∧
            Integrable (fun h : R.cartanSubgroup (𝔥 j) =>
              |R.weylDiscriminant ((h : R.zeroGroup) : G)| *
                ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup (𝔥 j)) (h : R.zeroGroup) f q‖
                  ∂(ν j)) (μH j)) ∧
          ∫ x, f x ∂μ =
            ∑ j : Fin r, ((Nat.card (R.cartanWeylGroup (𝔥 j)) : ℂ)⁻¹ *
              ∫ h : R.cartanSubgroup (𝔥 j),
                ((|R.weylDiscriminant ((h : R.zeroGroup) : G)| : ℝ) : ℂ) *
                  cartanOrbitalIntegral (𝔥 j) (ν j) (h : R.zeroGroup) f ∂(μH j))

end Langlands.RealReductive
