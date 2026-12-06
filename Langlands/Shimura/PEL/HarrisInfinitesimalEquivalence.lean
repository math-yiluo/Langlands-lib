import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientCohomology
import Langlands.Representation.Archimedean.GKModuleDensity
import Langlands.Representation.Archimedean.EnvelopingInduction
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial

/-! # Infinitesimal equivalence and Schur's lemma for Harris real representations

* `Langlands.exists_intertwiner_line`: the intertwiners between an irreducible admissible
  representation and an irreducible representation are the multiples of one intertwiner, which
  is nonzero exactly when the two are equivalent;
* `Langlands.Archimedean.lift_apply_of_intertwines`: intertwiners of Lie algebra actions
  intertwine the actions of the universal enveloping algebra;
* for real representations `P, Q` of `GG(ℝ)`: infinitesimal equivalence is an equivalence
  relation; it preserves central characters (when the finite vectors are nonzero), the dual
  infinitesimal character and the dimensions of relative Lie algebra cohomology; and the
  `(𝔤_ℂ, K_∞)`-intertwiners between irreducible finite parts are the multiples of one
  intertwiner, nonzero exactly when `P` and `Q` are infinitesimally equivalent.

See `HarrisInfinitesimalEquivalence.md`.
-/

noncomputable section

open Algebra NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands

universe uG uV uW

/-- **Schur's lemma for intertwiners.** For an irreducible admissible representation `π` and an
irreducible representation `π'` of the same group, there is an intertwiner `ψ₀ : V → W`, nonzero
exactly when `π` and `π'` are equivalent, of which every intertwiner is a multiple. -/
theorem exists_intertwiner_line {G : Type uG} [Group G] [TopologicalSpace G] {V : Type uV}
    {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (π' : Representation ℂ G W) (ha : IsAdmissible π)
    (hi : π.IsIrreducible) (hi' : π'.IsIrreducible) :
    ∃ ψ₀ : V →ₗ[ℂ] W, (∀ g, ψ₀ ∘ₗ π g = π' g ∘ₗ ψ₀) ∧ (ψ₀ ≠ 0 ↔ Nonempty (π.Equiv π')) ∧
      ∀ ψ : V →ₗ[ℂ] W, (∀ g, ψ ∘ₗ π g = π' g ∘ₗ ψ) → ∃ c : ℂ, ψ = c • ψ₀ := by
  classical
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  by_cases h : Nonempty (π.Equiv π')
  · obtain ⟨e⟩ := h
    refine ⟨e.toLinearEquiv.toLinearMap, e.toIntertwiningMap.isIntertwining', ?_, ?_⟩
    · refine ⟨fun _ => ⟨e⟩, fun _ hzero => ?_⟩
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (e.toLinearEquiv.injective (by
        rw [map_zero]; exact LinearMap.congr_fun hzero v))
    · intro ψ hψ
      have hsymm : ∀ g, e.toLinearEquiv.symm.toLinearMap ∘ₗ π' g =
          π g ∘ₗ e.toLinearEquiv.symm.toLinearMap :=
        LinearEquiv.isIntertwining_symm_isIntertwining (ρ := π) (σ := π') (e := e.toLinearEquiv)
          (fun g => e.toIntertwiningMap.isIntertwining' g)
      let f : π.IntertwiningMap π :=
        { toLinearMap := e.toLinearEquiv.symm.toLinearMap ∘ₗ ψ
          isIntertwining' := fun g => by
            rw [LinearMap.comp_assoc, hψ g, ← LinearMap.comp_assoc, hsymm g,
              LinearMap.comp_assoc] }
      obtain ⟨c, hc, -⟩ := admissibleSchur_scalarEndomorphism π ha hi f
      refine ⟨c, LinearMap.ext fun v => ?_⟩
      have hv : e.toLinearEquiv.symm (ψ v) = c • v := by
        have := congrArg (fun F : π.IntertwiningMap π => F v) hc
        simpa [f] using this
      calc ψ v = e.toLinearEquiv (e.toLinearEquiv.symm (ψ v)) :=
            (e.toLinearEquiv.apply_symm_apply _).symm
        _ = (c • e.toLinearEquiv.toLinearMap) v := by rw [hv, map_smul]; rfl
  · refine ⟨0, fun g => by simp, ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩, ?_⟩
    intro ψ hψ
    refine ⟨0, ?_⟩
    rw [zero_smul]
    let f : π.IntertwiningMap π' := ⟨ψ, hψ⟩
    rcases Representation.IsIrreducible.bijective_or_eq_zero f with hb | h0
    · exact absurd ⟨f.ofBijective hb⟩ h
    · exact congrArg Representation.IntertwiningMap.toLinearMap h0

end Langlands

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear map intertwining two Lie algebra actions intertwines the actions of the universal
enveloping algebra. -/
theorem lift_apply_of_intertwines {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : L →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (h : ∀ X v, f (π X v) = π' X (f v)) (u : UniversalEnvelopingAlgebra ℂ L) (v : V) :
    f (UniversalEnvelopingAlgebra.lift ℂ π u v) = UniversalEnvelopingAlgebra.lift ℂ π' u (f v) := by
  revert v
  induction u using InfinitesimalCharacter.envInduction with
  | algebraMap r => intro v; simp [AlgHom.commutes, Module.algebraMap_end_apply]
  | ι X => intro v; simp [h]
  | mul a b ha hb => intro v; simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha, hb]

end Langlands.Archimedean

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

namespace RealRepresentation

/-- The operators of `K_∞` and of `𝔤_ℂ` on the `K_∞`-finite vectors, as one family indexed by
`K_∞ ⊕ 𝔤_ℂ`. -/
def gkOperators (P : RealRepresentation.{u,v,w,h} D C) :
    D.archimedeanCentralizer C ⊕ D.complexLieAlgebra → Module.End ℂ P.finitePart.toSubmodule :=
  Sum.elim (fun k => P.compactAction k) fun X => P.lie X

theorem IsInfinitesimallyEquivalent.refl (P : RealRepresentation.{u,v,w,h} D C) :
    P.IsInfinitesimallyEquivalent P :=
  ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsInfinitesimallyEquivalent.symm {P Q : RealRepresentation.{u,v,w,h} D C}
    (hPQ : P.IsInfinitesimallyEquivalent Q) : Q.IsInfinitesimallyEquivalent P := by
  obtain ⟨e, hK, hL⟩ := hPQ
  refine ⟨e.symm, fun k x => e.injective ?_, fun X x => e.injective ?_⟩
  · rw [e.apply_symm_apply, hK, e.apply_symm_apply]
  · rw [e.apply_symm_apply, hL, e.apply_symm_apply]

theorem IsInfinitesimallyEquivalent.trans {P Q R : RealRepresentation.{u,v,w,h} D C}
    (hPQ : P.IsInfinitesimallyEquivalent Q) (hQR : Q.IsInfinitesimallyEquivalent R) :
    P.IsInfinitesimallyEquivalent R := by
  obtain ⟨e, hK, hL⟩ := hPQ
  obtain ⟨e', hK', hL'⟩ := hQR
  exact ⟨e.trans e', fun k x => by simp [hK, hK'], fun X x => by simp [hL, hL']⟩

/-- On the `K_∞`-finite vectors, a central element acts by its central character. -/
theorem compactAction_center {P : RealRepresentation.{u,v,w,h} D C}
    {ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution P.linearAction ω)
    (k : D.archimedeanCentralizer C) (a : Subgroup.center (D.rationalInvolution.Points ℝ))
    (hka : (k : D.rationalInvolution.Points ℝ) = a) (x : P.finitePart.toSubmodule) :
    P.compactAction k x = (ω a : ℂ) • x := by
  apply Subtype.ext
  change P.linearAction (k : D.rationalInvolution.Points ℝ) x = _
  rw [hka]
  exact hω a x

/-- Infinitesimally equivalent representations with nonzero finite vectors have the same
central character. -/
theorem IsInfinitesimallyEquivalent.centralCharacter_eq {P Q : RealRepresentation.{u,v,w,h} D C}
    (hPQ : P.IsInfinitesimallyEquivalent Q) [Nontrivial P.finitePart.toSubmodule]
    {ω ω' : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hω : HasCentralCharacter D.rationalInvolution P.linearAction ω)
    (hω' : HasCentralCharacter D.rationalInvolution Q.linearAction ω') : ω = ω' := by
  obtain ⟨e, hK, -⟩ := hPQ
  obtain ⟨x, hx⟩ := exists_ne (0 : P.finitePart.toSubmodule)
  refine MonoidHom.ext fun a => Units.ext ?_
  let k : D.archimedeanCentralizer C := ⟨a.1, mem_archimedeanCentralizer_of_mem_center D C a.1 a.2⟩
  have h1 := hK k x
  rw [compactAction_center hω k a rfl, compactAction_center hω' k a rfl, map_smul] at h1
  have hex : e x ≠ 0 := by rwa [ne_eq, LinearEquiv.map_eq_zero_iff]
  have h2 : ((ω a : ℂ) - (ω' a : ℂ)) • e x = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hex)

section Coefficients

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The dual infinitesimal character passes along infinitesimal equivalence. -/
theorem IsInfinitesimallyEquivalent.hasDualInfinitesimalCharacter
    {P Q : RealRepresentation.{u,v,w,h} D C} (hPQ : P.IsInfinitesimallyEquivalent Q)
    (hQ : HasDualInfinitesimalCharacter D C ρ Q) : HasDualInfinitesimalCharacter D C ρ P := by
  obtain ⟨e, -, hL⟩ := hPQ
  intro z
  obtain ⟨c, h1, h2⟩ := hQ z
  refine ⟨c, h1, LinearMap.ext fun x => e.injective ?_⟩
  have hz := lift_apply_of_intertwines P.lie Q.lie e.toLinearMap hL z x
  rw [LinearEquiv.coe_coe] at hz
  rw [hz, h2, LinearMap.smul_apply, Module.End.one_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_smul]

/-- Infinitesimally equivalent representations have relative Lie algebra cohomology of the same
dimension in every degree. -/
theorem IsInfinitesimallyEquivalent.finrank_relativeCohomology_eq
    {P Q : RealRepresentation.{u,v,w,h} D C} (hPQ : P.IsInfinitesimallyEquivalent Q) (i : ℕ) :
    Module.finrank ℂ (relativeCohomology D C ρ P i) =
      Module.finrank ℂ (relativeCohomology D C ρ Q i) := by
  obtain ⟨e, hK, hL⟩ := hPQ
  let f : coefficientIntertwiners (P.compactAction.tprod (D.coefficientKRepresentation C ρ))
      (lieTensorRepresentation P.lie (D.coefficientLie ρ))
      (Q.compactAction.tprod (D.coefficientKRepresentation C ρ))
      (lieTensorRepresentation Q.lie (D.coefficientLie ρ)) :=
    ⟨e.toLinearMap.rTensor _, mem_coefficientIntertwiners.mpr
      ⟨fun k t => by
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
            LinearEquiv.coe_coe, hK]
        | add a b ha hb => simp only [map_add, ha, hb],
       fun X t => by
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [lieTensorRepresentation_tmul, map_add, LinearMap.rTensor_tmul,
            LinearEquiv.coe_coe, hL]
        | add a b ha hb => simp only [map_add, ha, hb]⟩⟩
  have hf : Function.Bijective f.1 := (LinearEquiv.rTensor _ e).bijective
  exact (cohomologyEquivOfBijective (D.archimedeanPair C) f hf i).finrank_eq

end Coefficients

/-- The finite vectors of a real representation with irreducible finite part satisfy the
hypotheses of Schur's lemma for `(𝔤, K)`-modules. -/
theorem gkModuleDensityHyp (P : RealRepresentation.{u,v,w,h} D C)
    (hP : IsIrreducibleGKModule P.compactAction P.lie) :
    GKModuleDensity.Hyp P.compactAction P.lie where
  irreducible := hP
  admissible := isAdmissibleGKModule_compactAction D C P
  finite x := ⟨FiniteVectors.orbitSpan P.compactAction x,
    FiniteVectors.self_mem_orbitSpan P.compactAction x, P.isGKModule.1 x,
    fun k _ hw => (FiniteVectors.orbitSubrepresentation P.compactAction x).apply_mem_toSubmodule
      k hw⟩
  continuous := P.isGKModule.2.1

/-- **Schur's lemma for the finite parts.** If the finite parts of `P` and `Q` are irreducible
`(𝔤_ℂ, K_∞)`-modules, there is an intertwiner `φ₀ : P_K → Q_K`, nonzero exactly when `P` and
`Q` are infinitesimally equivalent, of which every intertwiner is a multiple. -/
theorem exists_gkIntertwiner_line (P Q : RealRepresentation.{u,v,w,h} D C)
    (hP : IsIrreducibleGKModule P.compactAction P.lie)
    (hQ : IsIrreducibleGKModule Q.compactAction Q.lie) :
    ∃ φ₀ : P.finitePart.toSubmodule →ₗ[ℂ] Q.finitePart.toSubmodule,
      (∀ i, φ₀ ∘ₗ P.gkOperators i = Q.gkOperators i ∘ₗ φ₀) ∧
      (φ₀ ≠ 0 ↔ P.IsInfinitesimallyEquivalent Q) ∧
      ∀ φ : P.finitePart.toSubmodule →ₗ[ℂ] Q.finitePart.toSubmodule,
        (∀ i, φ ∘ₗ P.gkOperators i = Q.gkOperators i ∘ₗ φ) → ∃ c : ℂ, φ = c • φ₀ := by
  classical
  have : Nontrivial P.finitePart.toSubmodule := hP.1
  by_cases hPQ : P.IsInfinitesimallyEquivalent Q
  · obtain ⟨e, hK, hL⟩ := hPQ
    refine ⟨e.toLinearMap, ?_, ⟨fun _ => ⟨e, hK, hL⟩, fun _ hzero => ?_⟩, ?_⟩
    · rintro (k | X) <;> refine LinearMap.ext fun x => ?_
      · exact hK k x
      · exact hL X x
    · obtain ⟨x, hx⟩ := exists_ne (0 : P.finitePart.toSubmodule)
      exact hx (e.injective (by rw [map_zero]; exact LinearMap.congr_fun hzero x))
    · intro φ hφ
      have hφK (k : D.archimedeanCentralizer C) (x : P.finitePart.toSubmodule) :
          φ (P.compactAction k x) = Q.compactAction k (φ x) :=
        LinearMap.congr_fun (hφ (Sum.inl k)) x
      have hφL (X : D.complexLieAlgebra) (x : P.finitePart.toSubmodule) :
          φ (P.lie X x) = Q.lie X (φ x) :=
        LinearMap.congr_fun (hφ (Sum.inr X)) x
      have heK (k : D.archimedeanCentralizer C) (y : Q.finitePart.toSubmodule) :
          e.symm (Q.compactAction k y) = P.compactAction k (e.symm y) :=
        e.injective (by rw [e.apply_symm_apply, hK, e.apply_symm_apply])
      have heL (X : D.complexLieAlgebra) (y : Q.finitePart.toSubmodule) :
          e.symm (Q.lie X y) = P.lie X (e.symm y) :=
        e.injective (by rw [e.apply_symm_apply, hL, e.apply_symm_apply])
      obtain ⟨c, hc⟩ := GKModuleDensity.exists_eq_scalar (gkModuleDensityHyp P hP)
        (e.symm.toLinearMap ∘ₗ φ) (fun k x => by simp [hφK, heK]) (fun X x => by simp [hφL, heL])
      refine ⟨c, LinearMap.ext fun x => ?_⟩
      have hx := hc x
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hx
      calc φ x = e (e.symm (φ x)) := (e.apply_symm_apply _).symm
        _ = (c • e.toLinearMap) x := by rw [hx, map_smul]; rfl
  · refine ⟨0, fun i => by simp, ⟨fun h0 => absurd rfl h0, fun h' => absurd h' hPQ⟩, ?_⟩
    intro φ hφ
    refine ⟨0, ?_⟩
    rw [zero_smul]
    by_contra hne
    have hφK (k : D.archimedeanCentralizer C) (x : P.finitePart.toSubmodule) :
        φ (P.compactAction k x) = Q.compactAction k (φ x) :=
      LinearMap.congr_fun (hφ (Sum.inl k)) x
    have hφL (X : D.complexLieAlgebra) (x : P.finitePart.toSubmodule) :
        φ (P.lie X x) = Q.lie X (φ x) :=
      LinearMap.congr_fun (hφ (Sum.inr X)) x
    have hker : LinearMap.ker φ = ⊥ := by
      rcases hP.2 (LinearMap.ker φ)
          (fun k x hx => by rw [LinearMap.mem_ker, hφK, LinearMap.mem_ker.mp hx, map_zero])
          (fun X x hx => by rw [LinearMap.mem_ker, hφL, LinearMap.mem_ker.mp hx, map_zero])
        with h0 | htop
      · exact h0
      · exact absurd (LinearMap.ker_eq_top.mp htop) hne
    have hrange : LinearMap.range φ = ⊤ := by
      rcases hQ.2 (LinearMap.range φ)
          (fun k y hy => by
            obtain ⟨x, rfl⟩ := hy
            exact ⟨P.compactAction k x, hφK k x⟩)
          (fun X y hy => by
            obtain ⟨x, rfl⟩ := hy
            exact ⟨P.lie X x, hφL X x⟩)
        with h0 | htop
      · exact absurd (LinearMap.range_eq_bot.mp h0) hne
      · exact htop
    let e := LinearEquiv.ofBijective φ
      ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
    exact hPQ ⟨e, fun k x => hφK k x, fun X x => hφL X x⟩

end RealRepresentation

end Langlands.Shimura.KottwitzReal
