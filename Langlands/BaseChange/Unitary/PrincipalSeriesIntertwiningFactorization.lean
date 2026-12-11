import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalVector
import Langlands.BaseChange.Unitary.PrincipalSeriesRadicalHaar

/-!
# Factorization of spherical intertwining integrals

Let `B` be Borel data with the Iwasawa decomposition (`BorelData.IsIwasawa`). For a Weyl
representative `n` the intertwining radical `U_n = U ∩ n Ū n⁻¹` carries the Haar measure
`radicalHaar n` giving `U_n ∩ K` volume one. `IsIwasawa.HasSphericalIntegral n χ c` states
that for every `g` the function `x ↦ φ_χ(n⁻¹ x g)` on `U_n` is integrable and its integral
is `c φ_{nχ}(g)`, where `φ_χ = iwasawaFunction (δ_B^{1/2} χ)` is the spherical function.

`IsIwasawa.hasSphericalIntegral_mul` is the factorization of the intertwining integrals along
a product `n = s n'` (Casselman, *The unramified principal series of p-adic groups I. The
spherical function*, Compositio Math. 40 (1980), §3): if `U_n` is the product
`(s U_{n'} s⁻¹) U_s` compatibly with `K`, and `U_n`, `U_s` are unimodular, then the integrals
along `n'` with constant `c'` and along `s` (for `n' χ`) with constant `c_s` give the integral
along `n` with constant `c' c_s`. Absolute convergence of the double integral comes from the
same statements for the absolute value `|χ|` (`UnramifiedCharacter.abs`), whose spherical
function is the absolute value of `φ_χ` (`iwasawaFunction_absHom`, `sphericalCharacter_abs`).
-/

noncomputable section

open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl
open Langlands.Shimura (CompactOpenLevel)

universe u

namespace PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

namespace BorelData

section Characters

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- The absolute value of a character of the torus, as a character with positive real
values. -/
def absHom (ν : B.borel.M →* ℂˣ) : B.borel.M →* ℂˣ where
  toFun m := Units.mk0 ((‖(ν m : ℂ)‖ : ℝ) : ℂ) (by simp)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

@[simp] theorem absHom_apply (ν : B.borel.M →* ℂˣ) (m : B.borel.M) :
    ((absHom ν m : ℂˣ) : ℂ) = ((‖(ν m : ℂ)‖ : ℝ) : ℂ) := rfl

theorem UnramifiedCharacter.ext' {χ ψ : B.UnramifiedCharacter}
    (h : χ.toMonoidHom = ψ.toMonoidHom) : χ = ψ := by
  cases χ; cases ψ; cases h; rfl

/-- The absolute value `|χ|` of an unramified character. -/
def UnramifiedCharacter.abs (χ : B.UnramifiedCharacter) : B.UnramifiedCharacter where
  toMonoidHom := absHom χ.toMonoidHom
  trivial_on_level := fun m hm => by
    have h : χ.toMonoidHom m = 1 := χ.trivial_on_level hm
    rw [MonoidHom.mem_ker]
    ext
    simp [h]

theorem WeylRepresentative.translate_abs (n : B.WeylRepresentative)
    (χ : B.UnramifiedCharacter) : (n.translate χ).abs = n.translate χ.abs :=
  UnramifiedCharacter.ext' rfl

/-- Translation by a product of representatives is the composite translation. -/
theorem WeylRepresentative.translate_translate {n n' s : B.WeylRepresentative}
    (hn : n.element = s.element * n'.element) (χ : B.UnramifiedCharacter) :
    s.translate (n'.translate χ) = n.translate χ := by
  apply UnramifiedCharacter.ext'
  have hc : n.classOf = s.classOf * n'.classOf := by
    simp only [WeylRepresentative.classOf, hn, QuotientGroup.mk_mul]
  ext m
  simp only [WeylRepresentative.translate, UnramifiedCharacter.weylCharacter, hc, mul_inv_rev,
    map_mul, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.mul_apply]

end Characters

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {B : BorelData G}

theorem sphericalCharacter_abs (χ : B.UnramifiedCharacter) :
    sphericalCharacter χ.abs = absHom (sphericalCharacter χ) := by
  ext m
  simp only [sphericalCharacter, UnramifiedCharacter.abs, MonoidHom.mul_apply, Units.val_mul,
    absHom_apply, ClosedSemidirect.Triple.halfModulus_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_mul]
  rw [abs_of_nonneg (NNReal.coe_nonneg _)]

/-- The normalized Haar measure on the intertwining radical of a representative. -/
abbrev radicalHaar (n : B.WeylRepresentative) : Measure (B.intertwiningRadical n) :=
  levelHaarOn B.level (B.intertwiningRadical n) (B.isClosed_intertwiningRadical n)

namespace IsIwasawa

variable (hB : B.IsIwasawa)
include hB

theorem iwasawaFunction_absHom (ν : B.borel.M →* ℂˣ) (g : G) :
    hB.iwasawaFunction (absHom ν) g = ((‖hB.iwasawaFunction ν g‖ : ℝ) : ℂ) := rfl

/-- A right `K`-invariant function is continuous. -/
theorem continuous_iwasawaFunction (ν : B.borel.M →* ℂˣ)
    (hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1) :
    Continuous (hB.iwasawaFunction ν) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hopen : IsOpen {x : G | g⁻¹ * x ∈ B.level.subgroup} :=
    B.level.openSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
  have hmem : g ∈ {x : G | g⁻¹ * x ∈ B.level.subgroup} := by
    simp
  refine (continuousAt_const (y := hB.iwasawaFunction ν g)).congr
    (Filter.eventually_of_mem (hopen.mem_nhds hmem) ?_)
  intro x hx
  have := hB.iwasawaFunction_mul_level ν hν g hx
  rw [mul_inv_cancel_left] at this
  exact this.symm

/-- The intertwining integral along `n` of the spherical function of `χ` converges at every
point and equals `c` times the spherical function of `n χ`. -/
def HasSphericalIntegral (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter) (c : ℂ) :
    Prop :=
  ∀ g : G,
    Integrable (fun x : B.intertwiningRadical n =>
      hB.iwasawaFunction (sphericalCharacter χ) ((n.element : G)⁻¹ * x * g))
        (radicalHaar n) ∧
    ∫ x, hB.iwasawaFunction (sphericalCharacter χ) ((n.element : G)⁻¹ * x * g)
        ∂(radicalHaar n) =
      c * hB.iwasawaFunction (sphericalCharacter (n.translate χ)) g

/-- **Factorization of spherical intertwining integrals.** If `n = s n'` and the
intertwining radical of `n` is the product `(s U_{n'} s⁻¹) U_s` compatibly with the level,
then the integral along `n` is the integral along `n'` followed by the integral along `s`.
The absolute-value hypotheses give the absolute convergence of the double integral. -/
theorem hasSphericalIntegral_mul [SecondCountableTopology G] {n n' s : B.WeylRepresentative}
    (hn : n.element = s.element * n'.element)
    (e : B.intertwiningRadical n' × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n)
    (he : ∀ p : B.intertwiningRadical n' × B.intertwiningRadical s,
      (e p : G) = (s.element : G) * p.1 * (s.element : G)⁻¹ * p.2)
    (hK : ∀ p : B.intertwiningRadical n' × B.intertwiningRadical s,
      (e p : G) ∈ B.level.subgroup ↔
        ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup))
    (hUn : Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical n))
    (hUs : Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical s))
    {χ : B.UnramifiedCharacter} {c' cs c'' cs' : ℂ}
    (h' : hB.HasSphericalIntegral n' χ c') (h'abs : hB.HasSphericalIntegral n' χ.abs c'')
    (hs : hB.HasSphericalIntegral s (n'.translate χ) cs)
    (hsabs : hB.HasSphericalIntegral s (n'.translate χ.abs) cs') :
    hB.HasSphericalIntegral n χ (c' * cs) := by
  intro g
  have hHn := B.isClosed_intertwiningRadical n
  have hHn' := B.isClosed_intertwiningRadical n'
  have hHs := B.isClosed_intertwiningRadical s
  have := locallyCompactSpace_of_isClosed hHn
  have := locallyCompactSpace_of_isClosed hHn'
  have := locallyCompactSpace_of_isClosed hHs
  have : SecondCountableTopology (B.intertwiningRadical n') :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (B.intertwiningRadical s) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hmap := map_prod_levelHaarOn B.level hHn hHn' hHs hUn hUs (s.element : G) e he hK
  let φ := hB.iwasawaFunction (sphericalCharacter χ)
  have hφc : Continuous φ :=
    hB.continuous_iwasawaFunction _ (fun _ hm => sphericalCharacter_eq_one χ hm)
  let F : B.intertwiningRadical n' × B.intertwiningRadical s → ℂ := fun p =>
    φ ((n'.element : G)⁻¹ * p.1 * ((s.element : G)⁻¹ * p.2 * g))
  have hF : ∀ p, φ ((n.element : G)⁻¹ * (e p) * g) = F p := by
    intro p
    simp only [F]
    rw [he, show (n.element : G) = s.element * n'.element from congrArg Subtype.val hn]
    congr 1
    group
  have hFc : Continuous F := hφc.comp (by fun_prop)
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hint_iff : Integrable (fun x : B.intertwiningRadical n => φ ((n.element : G)⁻¹ * x * g))
      (radicalHaar n) ↔
      Integrable F ((radicalHaar n').prod (radicalHaar s)) := by
    rw [radicalHaar, ← hmap, hemb.integrable_map_iff]
    simp only [Function.comp_def, hF]
  have hint_eq : ∫ x, φ ((n.element : G)⁻¹ * x * g) ∂(radicalHaar n) =
      ∫ p, F p ∂((radicalHaar n').prod (radicalHaar s)) := by
    rw [radicalHaar, ← hmap, hemb.integral_map]
    simp only [hF]
  have hFint : Integrable F ((radicalHaar n').prod (radicalHaar s)) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun c => (h' ((s.element : G)⁻¹ * c * g)).1, ?_⟩
    have hnorm : ∀ c : B.intertwiningRadical s,
        ((∫ a, ‖F (a, c)‖ ∂(radicalHaar n') : ℝ) : ℂ) =
          c'' * hB.iwasawaFunction (sphericalCharacter (n'.translate χ.abs))
            ((s.element : G)⁻¹ * c * g) := by
      intro c
      rw [← integral_complex_ofReal]
      have hpt : ∀ a : B.intertwiningRadical n', ((‖F (a, c)‖ : ℝ) : ℂ) =
          hB.iwasawaFunction (sphericalCharacter χ.abs)
            ((n'.element : G)⁻¹ * a * ((s.element : G)⁻¹ * c * g)) := by
        intro a
        rw [sphericalCharacter_abs, iwasawaFunction_absHom]
      simp_rw [hpt]
      exact (h'abs ((s.element : G)⁻¹ * c * g)).2
    have hi := ((hsabs g).1.const_mul c'').re
    refine hi.congr (Filter.Eventually.of_forall fun c => ?_)
    change RCLike.re (c'' * _) = _
    rw [← hnorm c]
    exact Complex.ofReal_re _
  refine ⟨hint_iff.mpr hFint, ?_⟩
  rw [hint_eq, integral_prod_symm F hFint]
  have hinner : ∀ c : B.intertwiningRadical s, ∫ a, F (a, c) ∂(radicalHaar n') =
      c' * hB.iwasawaFunction (sphericalCharacter (n'.translate χ))
        ((s.element : G)⁻¹ * c * g) := fun c => (h' ((s.element : G)⁻¹ * c * g)).2
  simp_rw [hinner]
  rw [integral_const_mul, (hs g).2, WeylRepresentative.translate_translate hn, mul_assoc]

end IsIwasawa

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
