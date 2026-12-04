import Langlands.Shimura.Unitary.NearbyUnitaryConjugation
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleOrbitalConvergence

/-! # Closed unitary orbits of similitudes with separable spectrum -/

noncomputable section

open Set Topology Polynomial
open Langlands.HarmonicAnalysis.UnitConjugation Langlands.QuotientIntegration
open scoped Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] (σ : AlgebraInvolution ℝ A)

private theorem mem_singleton_saturation_iff_isConj {a b : A} :
    b ∈ conjugationSaturation ({a} : Set A) ↔ IsConj a b := by
  constructor
  · intro h
    obtain ⟨u, z, hz, he⟩ := mem_conjugationSaturation_iff.mp h
    rw [mem_singleton_iff] at hz
    subst z
    exact ⟨u, u.mul_inv_eq_iff_eq_mul.mp he⟩
  · rintro ⟨u, hu⟩
    exact mem_conjugationSaturation_iff.mpr ⟨u, a, rfl, u.mul_inv_eq_iff_eq_mul.mpr hu⟩

private theorem isOpenMap_ambientOrbit (a : A) :
    IsOpenMap (fun g : Aˣ => (⟨conjugationHomeomorph g a,
      conjugationHomeomorph_mem_conjugationSaturation g (mem_singleton a)⟩ :
        conjugationSaturation ({a} : Set A))) := by
  have : IsModuleTopology ℝ A := isModuleTopologyOfFiniteDimensional
  let e := conjugationOrbitHomeomorph ℝ a
  let q := leftQuotientMap (conjugationCentralizer a)
  have he (g : Aˣ) :
      e (q g⁻¹) = ⟨conjugationHomeomorph g a,
        conjugationHomeomorph_mem_conjugationSaturation g (mem_singleton a)⟩ := by
    apply Subtype.ext
    exact (conjugationOrbitHomeomorph_mk ℝ a g⁻¹).trans (by rw [inv_inv])
  convert e.isOpenMap.comp
    ((leftQuotient_isOpenQuotientMap (conjugationCentralizer a)).isOpenMap.comp
      (isOpenMap_inv Aˣ)) using 1
  funext g
  exact (he g).symm

variable (c : ℝˣ)

/-- The level of similitudes with a prescribed multiplier in the unit group. -/
abbrev SimilitudeLevel := {x : Aˣ // x * σ.units x = scalarUnits c}

/-- If the ambient algebra-unit orbit is closed, the unitary orbit is closed
inside the fixed similitude level. -/
theorem isClosed_unitaryOrbit_of_isClosed_ambientOrbit (x : SimilitudeLevel σ c)
    (hx : IsClosed (conjugationSaturation ({x.val.val} : Set A))) :
    IsClosed {y : SimilitudeLevel σ c |
      ∃ k : σ.unitary, k.val * x.val = y.val * k.val} := by
  let O := {y : SimilitudeLevel σ c | ∃ k : σ.unitary, k.val * x.val = y.val * k.val}
  let f : SimilitudeLevel σ c → A := fun y => y.val.val
  have hf : Continuous f := Units.continuous_val.comp continuous_subtype_val
  have hsub : O ⊆ f ⁻¹' conjugationSaturation ({x.val.val} : Set A) := by
    rintro y ⟨k, hk⟩
    exact mem_singleton_saturation_iff_isConj.mpr ⟨k.val, congrArg Units.val hk⟩
  apply isClosed_of_closure_subset
  intro y hy
  have hyx : IsConj x.val.val y.val.val := mem_singleton_saturation_iff_isConj.mp
    ((closure_minimal hsub (hx.preimage hf)) hy)
  obtain ⟨U, hU, hUo, hU₁⟩ := mem_nhds_iff.mp (eventually_exists_unitary_conjugator σ y.val c y.property)
  let V := conjugationSaturation ({y.val.val} : Set A)
  let t (u : Aˣ) : V :=
    ⟨conjugationHomeomorph u y.val.val,
      conjugationHomeomorph_mem_conjugationSaturation u (mem_singleton _)⟩
  obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.mp (isOpenMap_ambientOrbit y.val.val U hUo)
  have hyW : y.val.val ∈ W := by
    have h : t 1 ∈ t '' U := ⟨1, hU₁, rfl⟩
    have h' : (t 1 : A) ∈ W := by
      change t 1 ∈ Subtype.val ⁻¹' W
      rwa [hW]
    simpa [t, conjugationHomeomorph_one] using h'
  obtain ⟨z, hzW, hzO⟩ := mem_closure_iff_nhds.mp hy
    (f ⁻¹' W) ((hWo.preimage hf).mem_nhds hyW)
  obtain ⟨k₀, hk₀⟩ := hzO
  have hzV : z.val.val ∈ V := mem_singleton_saturation_iff_isConj.mpr
    (hyx.symm.trans ⟨k₀.val, congrArg Units.val hk₀⟩)
  let zV : V := ⟨z.val.val, hzV⟩
  have hzV' : zV ∈ t '' U := by
    change zV ∈ Subtype.val ⁻¹' W at hzW
    rwa [hW] at hzW
  obtain ⟨u, hu, huz⟩ := hzV'
  have huz' : u * y.val * u⁻¹ = z.val := Units.ext (congrArg Subtype.val huz)
  obtain ⟨k, hk⟩ := hU hu z.val z.property (mul_inv_eq_iff_eq_mul.mp huz')
  exact ⟨k⁻¹ * k₀, (show SemiconjBy k.val⁻¹ z.val y.val from
    SemiconjBy.inv_symm_left (show SemiconjBy k.val y.val z.val from hk)).mul_left
      (show SemiconjBy k₀.val x.val z.val from hk₀)⟩

/-- If the unit is annihilated by a separable polynomial, its
unitary orbit is closed inside the multiplier level. -/
theorem isClosed_unitaryOrbit_of_separable (x : SimilitudeLevel σ c)
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T1Space K]
    [Algebra K A] [FiniteDimensional K A] [IsModuleTopology K A]
    {p : K[X]} (hp : p.Separable) (hx : aeval x.val.val p = 0) :
    IsClosed {y : SimilitudeLevel σ c |
      ∃ k : σ.unitary, k.val * x.val = y.val * k.val} :=
  isClosed_unitaryOrbit_of_isClosed_ambientOrbit σ c x
    (isClosed_conjugationSaturation_of_separable K hp hx)

/-- The complex case of `isClosed_unitaryOrbit_of_separable`, with the module
topology taken from the normed structure. -/
theorem isClosed_unitaryOrbit_of_separable_complex [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
    (x : SimilitudeLevel σ c) {p : ℂ[X]} (hp : p.Separable) (hx : aeval x.val.val p = 0) :
    IsClosed {y : SimilitudeLevel σ c |
      ∃ k : σ.unitary, k.val * x.val = y.val * k.val} := by
  have : IsModuleTopology ℂ A := isModuleTopologyOfFiniteDimensional
  exact isClosed_unitaryOrbit_of_separable σ c x hp hx

end Langlands.Shimura.AlgebraInvolution
