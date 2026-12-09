import Langlands.Shimura.PEL.HarrisSmallAutomorphicForms

/-! # Automorphic multiplicity on a small Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal Langlands.Global _root_.Algebra
open scoped TensorProduct

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "C₀" => S.charts C

/-- The pullback of a finite adelic representation has the original vector space. -/
abbrev smallFiniteRepresentation {U : Type*} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) :
    Representation ℂ S.datum.rationalInvolution.FiniteAdelicPoints U :=
  π.comp S.finiteAdelicHomeomorph.toMonoidHom

private theorem arrowCongr_intertwines_iff {V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (e : V₀ ≃ₗ[ℂ] V₁) (a : W₀ ≃ₗ[ℂ] W₁)
    (t₀ : Module.End ℂ V₀) (t₁ : Module.End ℂ V₁)
    (b₀ : Module.End ℂ W₀) (b₁ : Module.End ℂ W₁)
    (ht : ∀ x, e (t₀ x) = t₁ (e x)) (hb : ∀ y, a (b₀ y) = b₁ (a y)) (f : V₀ →ₗ[ℂ] W₀) :
    (e.arrowCongr a f) ∘ₗ t₁ = b₁ ∘ₗ (e.arrowCongr a f) ↔ f ∘ₗ t₀ = b₀ ∘ₗ f := by
  have hleft (x : V₀) : ((e.arrowCongr a f) ∘ₗ t₁) (e x) = a ((f ∘ₗ t₀) x) := by
    simp only [LinearMap.comp_apply, ← ht, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  have hright (x : V₀) : (b₁ ∘ₗ (e.arrowCongr a f)) (e x) = a ((b₀ ∘ₗ f) x) := by
    simp only [LinearMap.comp_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply, hb]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    exact a.injective ((hleft x).symm.trans ((LinearMap.congr_fun h (e x)).trans (hright x)))
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hleft, hright, h]

private theorem arrowCongr_forall_intertwines_iff {I₀ I₁ V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (e : V₀ ≃ₗ[ℂ] V₁) (a : W₀ ≃ₗ[ℂ] W₁) (j : I₀ → I₁) (hj : Function.Surjective j)
    (t₀ : I₀ → Module.End ℂ V₀) (t₁ : I₁ → Module.End ℂ V₁)
    (b₀ : I₀ → Module.End ℂ W₀) (b₁ : I₁ → Module.End ℂ W₁)
    (ht : ∀ i x, e (t₀ i x) = t₁ (j i) (e x)) (hb : ∀ i y, a (b₀ i y) = b₁ (j i) (a y))
    (f : V₀ →ₗ[ℂ] W₀) :
    (∀ i, (e.arrowCongr a f) ∘ₗ t₁ i = b₁ i ∘ₗ (e.arrowCongr a f)) ↔
      ∀ i, f ∘ₗ t₀ i = b₀ i ∘ₗ f :=
  hj.forall.trans (forall_congr' fun i =>
    arrowCongr_intertwines_iff e a (t₀ i) (t₁ (j i)) (b₀ i) (b₁ (j i)) (ht i) (hb i) f)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U) (P : RealRepresentation D C)

set_option maxHeartbeats 4000000 in
/-- Conjugation of the three intertwining identities identifies the two multiplicity spaces. -/
def automorphicMultiplicitySpaceEquiv :
    ↥(automorphicMultiplicitySpace S.datum C₀ (S.smallRepresentation C P) (S.smallFiniteRepresentation π))
      ≃ₗ[ℂ] ↥(automorphicMultiplicitySpace D C P π) := by
  let P₀ := S.smallRepresentation C P
  let π₀ := S.smallFiniteRepresentation π
  let eV := (S.realPairEquiv C).finitePartEquiv P
  let e := TensorProduct.congr eV (LinearEquiv.refl ℂ U)
  let a := S.automorphicFormsEquiv C
  have hr (t₀ : Module.End ℂ P₀.finitePart.toSubmodule) (t₁ : Module.End ℂ P.finitePart.toSubmodule)
      (ht : ∀ x, eV (t₀ x) = t₁ (eV x)) (z : P₀.finitePart.toSubmodule ⊗[ℂ] U) :
      e (t₀.rTensor U z) = t₁.rTensor U (e z) := by
    have h : e.toLinearMap ∘ₗ t₀.rTensor U = t₁.rTensor U ∘ₗ e.toLinearMap := by
      apply TensorProduct.ext'
      intro x u
      change e (t₀.rTensor U (x ⊗ₜ u)) = t₁.rTensor U (e (x ⊗ₜ u))
      rw [LinearMap.rTensor_tmul]
      simp only [e, TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.rTensor_tmul, ht]
    exact LinearMap.congr_fun h z
  have hl (g : S.datum.rationalInvolution.FiniteAdelicPoints) (z : P₀.finitePart.toSubmodule ⊗[ℂ] U) :
      e ((π₀ g).lTensor _ z) = (π (S.finiteAdelicHomeomorph g)).lTensor _ (e z) := by
    have h : e.toLinearMap ∘ₗ (π₀ g).lTensor _ =
        (π (S.finiteAdelicHomeomorph g)).lTensor _ ∘ₗ e.toLinearMap := by
      apply TensorProduct.ext'
      intro x u
      change e ((π₀ g).lTensor _ (x ⊗ₜ u)) = (π (S.finiteAdelicHomeomorph g)).lTensor _ (e (x ⊗ₜ u))
      rw [LinearMap.lTensor_tmul]
      simp only [e, TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.lTensor_tmul]
      rfl
    exact LinearMap.congr_fun h z
  have hmem (f : P₀.finitePart.toSubmodule ⊗[ℂ] U →ₗ[ℂ] S.datum.automorphicForms C₀) :
      e.arrowCongr a f ∈ automorphicMultiplicitySpace D C P π ↔
        f ∈ automorphicMultiplicitySpace S.datum C₀ P₀ π₀ := by
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact arrowCongr_forall_intertwines_iff e a (S.archimedeanCentralizerHomeomorph C)
        (S.archimedeanCentralizerHomeomorph C).surjective
        (fun k => (P₀.compactAction k).rTensor U) (fun k => (P.compactAction k).rTensor U)
        (S.datum.automorphicKAction C₀) (D.automorphicKAction C)
        (fun k => hr _ _ ((S.realPairEquiv C).finitePartEquiv_compact P k))
        (S.automorphicFormsEquiv_compact C) f
    · let j : S.datum.complexLieAlgebra → D.complexLieAlgebra := S.complexLieEquiv
      have hj : Function.Surjective j := S.complexLieEquiv.surjective
      exact arrowCongr_forall_intertwines_iff e a j hj
        (fun X => (P₀.lie X).rTensor U) (fun X => (P.lie X).rTensor U)
        (S.datum.automorphicLie C₀) (D.automorphicLie C)
        (fun X => hr _ _ ((S.realPairEquiv C).finitePartEquiv_lie P X))
        (S.automorphicFormsEquiv_lie C) f
    · exact arrowCongr_forall_intertwines_iff e a S.finiteAdelicHomeomorph
        S.finiteAdelicHomeomorph.surjective (fun g => (π₀ g).lTensor _) (fun g => (π g).lTensor _)
        (S.datum.automorphicFiniteAction C₀) (D.automorphicFiniteAction C)
        hl (S.automorphicFormsEquiv_finite C) f
  refine (e.arrowCongr a).ofSubmodules _ _ ?_
  ext f
  obtain ⟨f, rfl⟩ := (e.arrowCongr a).surjective f
  exact ⟨fun ⟨g, hg, he⟩ => he ▸ (hmem g).mpr hg,
    fun hf => ⟨f, (hmem f).mp hf, rfl⟩⟩

/-- Both presentations give the same automorphic multiplicity. -/
theorem automorphicMultiplicity_small :
    automorphicMultiplicity S.datum C₀ (S.smallRepresentation C P) (S.smallFiniteRepresentation π) =
      automorphicMultiplicity D C P π :=
  (S.automorphicMultiplicitySpaceEquiv C π P).finrank_eq

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
