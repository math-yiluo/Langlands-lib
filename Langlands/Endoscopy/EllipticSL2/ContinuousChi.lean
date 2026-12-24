import Langlands.Endoscopy.EllipticSL2.AuxiliaryTopology
import Langlands.Endoscopy.EllipticSL2.RealCharacter
import Langlands.Endoscopy.EllipticSL2.RealLambda
import Langlands.Endoscopy.Real.AngularCharacter
import Langlands.Topology.ComplexCharacterExtension

/-! # Continuous χ-data for the elliptic torus of SL₂ -/

noncomputable section

open scoped Topology
open Filter

namespace Langlands.Topology

/-- Extend a complex character trivial near the identity along an inducing homomorphism
into a locally profinite abelian group. -/
theorem exists_complex_character_extension_of_inducing
    {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup B] (hB : IsLocallyProfinite B) (f : A →* B)
    (hf : _root_.Topology.IsInducing f) (η : A →* ℂˣ) (hη : ∀ᶠ a in 𝓝 1, η a = 1) :
    ∃ χ : B →ₜ* ℂˣ, χ.toMonoidHom.comp f = η := by
  rw [hf.nhds_eq_comap, map_one] at hη
  obtain ⟨U,hU,h⟩ := mem_comap.mp hη
  obtain ⟨V,_,hV⟩ := (LocallyProfiniteProof.vanDantzig B).mp hB |>.2 U hU
  let q := QuotientGroup.mk' V.toSubgroup
  let g := q.comp f
  have hk : g.ker ≤ η.ker := by
    intro x hx
    exact h (hV ((QuotientGroup.eq_one_iff (f x)).mp hx))
  obtain ⟨ψ,hψ⟩ := exists_complex_character_extension (QuotientGroup.kerLift g)
    (QuotientGroup.kerLift_injective g) (QuotientGroup.lift g.ker η hk)
  have hc : Continuous (ψ.comp q) := by
    apply continuous_monoidHom_of_open_subgroup V.toSubgroup V.isOpen
    have he : (ψ.comp q).comp V.toSubgroup.subtype = 1 := by
      apply MonoidHom.ext
      intro x
      change ψ (q x.val) = 1
      rw [show q x.val = 1 from (QuotientGroup.eq_one_iff _).mpr x.property, map_one]
    rw [he]
    exact continuous_const
  refine ⟨⟨ψ.comp q,hc⟩, MonoidHom.ext fun x => ?_⟩
  exact DFunLike.congr_fun hψ (QuotientGroup.mk x)

end Langlands.Topology

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)]

/-- The unique continuous torus character for the squared χ-parameter. -/
def continuousInverseRestriction (χ : (Extension d)ˣ →ₜ* ℂˣ) : Torus d →ₜ* ℂˣ where
  toMonoidHom := inverseRestriction χ.toMonoidHom
  continuous_toFun := (χ.continuous.comp (torus_val_continuous d)).inv

theorem continuousComparison_iff {χ : (Extension d)ˣ →ₜ* ℂˣ} (hχ : IsChi d χ.toMonoidHom)
    (θ : Torus d →ₜ* ℂˣ) :
    (∀ x, rootParameter χ.toMonoidHom x * θ (hilbertMap d x) = 1) ↔
      θ = continuousInverseRestriction χ := by
  refine (hχ.comparison_iff θ.toMonoidHom).trans ?_
  exact ⟨fun h => DFunLike.ext _ _ fun x => DFunLike.congr_fun h x, fun h => h ▸ rfl⟩

theorem exists_continuousChi_of_totallyDisconnected [TotallyDisconnectedSpace F]
    (hl : LocalClasses d) : ∃ χ : (Extension d)ˣ →ₜ* ℂˣ, IsChi d χ.toMonoidHom := by
  have : LocallyCompactSpace (Extension d) :=
    (extensionCoordinates d).isClosedEmbedding.locallyCompactSpace
  have hd : TotallyDisconnectedSpace (Extension d)ˣ := by
    refine ⟨fun S _ hS x hx y hy => ?_⟩
    have h := hS.image _ ((extensionCoordinates d).continuous.comp Units.continuous_val).continuousOn
    exact Units.ext ((extensionCoordinates d).injective
      (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)))
  have h : Langlands.Topology.IsLocallyProfinite (Extension d)ˣ :=
    Langlands.Topology.isLocallyProfinite_iff_mathlib.mpr ⟨inferInstance, inferInstance, hd⟩
  let η := (liftSign hl).comp (rootKernel d)
  have hη : ∀ᶠ x in 𝓝 (1 : Fˣ), η x = 1 := by
    have ht : Tendsto (Units.val : Fˣ → F) (𝓝 1) (𝓝 1) := Units.continuous_val.continuousAt
    filter_upwards [ht.eventually (normWeight_eventually_eq hl one_ne_zero)] with x hx
    apply Units.ext
    exact (liftSign_kernel hl x).trans (hx.trans (normWeight_one (d := d)))
  obtain ⟨χ,hχ⟩ := Langlands.Topology.exists_complex_character_extension_of_inducing h
    (scalarUnits d) (scalarUnits_isClosedEmbedding d).isEmbedding.isInducing η hη
  refine ⟨χ,fun t => ?_⟩
  change ((χ.toMonoidHom.comp (scalarUnits d)) t : ℂ) = _
  rw [hχ, MonoidHom.comp_apply, liftSign_kernel, normWeight_unit]

section Real

open Langlands.LocalFactor.Archimedean Langlands.LocalFactor.RealTate

private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

variable (r : ℝ) [Fact (¬ IsSquare r)]

/-- The angular character of weight one in a complex coordinate. -/
def realChi : (Extension r)ˣ →ₜ* ℂˣ where
  toFun x := Units.mk0 (complexCoordinates r x.val / (‖complexCoordinates r x.val‖ : ℂ))
    (by have := (map_ne_zero_iff (complexCoordinates r) (complexCoordinates r).injective).mpr
          x.ne_zero
        exact div_ne_zero this (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr this)))
  map_one' := by apply Units.ext; simp
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, map_mul, norm_mul, Complex.ofReal_mul]
    exact mul_div_mul_comm _ _ _ _
  continuous_toFun := by
    have hc : Continuous (fun x : (Extension r)ˣ => complexCoordinates r x.val) :=
      (IsModuleTopology.continuous_of_linearMap
        (complexCoordinates r).toLinearMap).comp Units.continuous_val
    have hn (x : (Extension r)ˣ) : complexCoordinates r x.val ≠ 0 :=
      (map_ne_zero_iff (complexCoordinates r) (complexCoordinates r).injective).mpr x.ne_zero
    have h := hc.div (Complex.continuous_ofReal.comp hc.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))
    rw [Units.continuous_iff]
    exact ⟨h, h.inv₀ fun x => div_ne_zero (hn x)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))⟩

theorem realChi_angular (x : (Extension r)ˣ) :
    (realChi r x : ℂ) = Real.angularCharacter 1 (Units.map (complexCoordinates r).toMonoidHom x) := by
  rw [Real.angularCharacter, zpow_one]
  rfl

theorem realChi_isChi : IsChi r (realChi r).toMonoidHom := by
  intro t
  change complexCoordinates r (scalarUnits r t).val / (‖complexCoordinates r (scalarUnits r t).val‖ : ℂ) = _
  rw [scalarUnits_val, AlgEquiv.commutes, ← normWeight_unit, ← realNormCharacter_apply]
  change (t.val : ℂ) / (‖(t.val : ℂ)‖ : ℂ) = _
  rw [Complex.norm_real, Real.norm_eq_abs]
  change _ = (realSign t : ℂ)
  rw [coe_realSign, Complex.ofReal_div]

end Real

end Langlands.Endoscopy.EllipticSL2
