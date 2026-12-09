import Langlands.Shimura.PEL.HarrisSmallSmoothFunctions

/-! # Automorphic forms on a small Harris presentation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal Langlands.Global Langlands.FiniteVectors _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "C₀" => S.charts C

private def comapLevel {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (e : G ≃ₜ* H) (L : CompactOpenLevel H) : CompactOpenLevel G where
  openSubgroup := L.openSubgroup.comap e.toMulEquiv.toMonoidHom e.continuous
  isCompact := e.toHomeomorph.isCompact_preimage.mpr L.isCompact

private theorem isFiniteVector_iff_of_orbitEquiv {V W G H : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Monoid G] [Monoid H]
    (ρ : Representation ℂ G V) (τ : Representation ℂ H W) (e : V ≃ₗ[ℂ] W)
    (j : G → H) (hj : Function.Surjective j) (v : V)
    (h : ∀ g, e (ρ g v) = τ (j g) (e v)) : IsFiniteVector τ (e v) ↔ IsFiniteVector ρ v := by
  have hspan : (orbitSpan ρ v).map e.toLinearMap = orbitSpan τ (e v) := by
    rw [orbitSpan, orbitSpan, Submodule.map_span, ← Set.range_comp]
    congr 1
    have heq : e.toLinearMap ∘ (fun g => ρ g v) = (fun g => τ g (e v)) ∘ j := funext h
    rw [heq, hj.range_comp]
  let eq := e.ofSubmodules _ _ hspan
  change Module.Finite ℂ (orbitSpan τ (e v)) ↔ Module.Finite ℂ (orbitSpan ρ v)
  constructor
  · intro h
    let := h
    exact Module.Finite.of_surjective eq.symm.toLinearMap eq.symm.surjective
  · intro h
    let := h
    exact Module.Finite.of_surjective eq.toLinearMap eq.surjective

omit [IsScalarTower E F A] in
private theorem smoothFunctionsEquiv_realTranslation (k : S.datum.rationalInvolution.Points ℝ)
    (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv (S.datum.realTranslation k f) =
      D.realTranslation (S.pointEquiv ℝ k) (S.smoothFunctionsEquiv f) := by
  have h := S.smoothFunctionsEquiv_translation (k, 1) f
  change _ = D.smoothTranslation (S.pointEquiv ℝ k, S.finiteAdelicHomeomorph 1)
    (S.smoothFunctionsEquiv f) at h
  rw [map_one] at h
  exact h

omit [IsScalarTower E F A] in
private theorem smoothFunctionsEquiv_finiteTranslation
    (g : S.datum.rationalInvolution.FiniteAdelicPoints) (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv (S.datum.finiteTranslation g f) =
      D.finiteTranslation (S.finiteAdelicHomeomorph g) (S.smoothFunctionsEquiv f) := by
  have h := S.smoothFunctionsEquiv_translation (1, g) f
  change _ = D.smoothTranslation (S.pointEquiv ℝ 1, S.finiteAdelicHomeomorph g)
    (S.smoothFunctionsEquiv f) at h
  rw [map_one] at h
  exact h

private def envelopingCenterEquiv : S.datum.EnvelopingCenter ≃ₐ[ℂ] D.EnvelopingCenter :=
  (S.envelopingEquiv.subalgebraMap S.datum.EnvelopingCenter).trans
    (Subalgebra.equivOfEq _ _ (Subalgebra.map_center_eq S.envelopingEquiv))

/-- The pullback carries each of the defining automorphic form conditions across the comparison. -/
theorem smoothFunctionsEquiv_mem_automorphicForms_iff (f : S.datum.smoothFunctions) :
    S.smoothFunctionsEquiv f ∈ D.smoothAutomorphicForms C ↔
      f ∈ S.datum.smoothAutomorphicForms C₀ := by
  rw [D.mem_smoothAutomorphicForms_iff C, S.datum.mem_smoothAutomorphicForms_iff C₀]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · intro h γ p
      have hp := h (S.rationalSimilitudesEquiv γ) (S.adelicEquiv p)
      rwa [← S.adelicEquiv_rationalDiagonal, ← map_mul, S.smoothFunctionsEquiv_apply,
        S.smoothFunctionsEquiv_apply] at hp
    · intro h γ p
      obtain ⟨γ, rfl⟩ := S.rationalSimilitudesEquiv.surjective γ
      obtain ⟨p, rfl⟩ := S.adelicEquiv.surjective p
      rw [← S.adelicEquiv_rationalDiagonal, ← map_mul, S.smoothFunctionsEquiv_apply,
        S.smoothFunctionsEquiv_apply]
      exact h γ p
  · let e := S.finiteAdelicHomeomorph
    have hp (u : S.datum.rationalInvolution.FiniteAdelicPoints) (p : S.datum.AdelicPoints) :
        (S.smoothFunctionsEquiv f).val ((S.adelicEquiv p).1, (S.adelicEquiv p).2 * e u) =
          f.val (p.1, p.2 * u) := by
      change (S.smoothFunctionsEquiv f).val (S.pointEquiv ℝ p.1, e p.2 * e u) = _
      rw [← map_mul]
      exact S.smoothFunctionsEquiv_apply f (p.1, p.2 * u)
    constructor
    · rintro ⟨L, hL⟩
      refine ⟨comapLevel e L, fun u hu p => ?_⟩
      have h := hL (e u) hu (S.adelicEquiv p)
      rwa [hp u p, S.smoothFunctionsEquiv_apply] at h
    · rintro ⟨L, hL⟩
      refine ⟨comapLevel e.symm L, fun u hu p => ?_⟩
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨p, rfl⟩ := S.adelicEquiv.surjective p
      change e.symm (e u) ∈ L.subgroup at hu
      rw [e.symm_apply_apply] at hu
      rw [hp u p, S.smoothFunctionsEquiv_apply]
      exact hL u hu p
  · let e := S.archimedeanCentralizerHomeomorph C
    exact isFiniteVector_iff_of_orbitEquiv (S.datum.archimedeanTranslation C₀)
      (D.archimedeanTranslation C) S.smoothFunctionsEquiv e e.surjective f
      (fun k => S.smoothFunctionsEquiv_realTranslation k.val f)
  · let e := S.envelopingCenterEquiv
    exact isFiniteVector_iff_of_orbitEquiv (S.datum.centerAction C₀).toMonoidHom
      (D.centerAction C).toMonoidHom S.smoothFunctionsEquiv e e.surjective f
      (fun z => S.smoothFunctionsEquiv_enveloping C z.val f)

/-- The equivalence on the original submodules of functions defining automorphic forms. -/
def automorphicFormsEquiv : S.datum.automorphicForms C₀ ≃ₗ[ℂ] D.automorphicForms C := by
  let e := LinearEquiv.funCongrLeft ℂ ℂ S.adelicEquiv.symm.toEquiv
  refine e.ofSubmodules _ _ ?_
  ext F₁
  constructor
  · rintro ⟨F₀, hF₀, rfl⟩
    obtain ⟨f, hf, rfl⟩ := hF₀
    exact ⟨S.smoothFunctionsEquiv f, (S.smoothFunctionsEquiv_mem_automorphicForms_iff C f).mpr hf,
      rfl⟩
  · rintro ⟨f, hf, rfl⟩
    let f₀ := S.smoothFunctionsEquiv.symm f
    have he : S.smoothFunctionsEquiv f₀ = f := S.smoothFunctionsEquiv.apply_symm_apply f
    refine ⟨f₀.val, ⟨f₀, (S.smoothFunctionsEquiv_mem_automorphicForms_iff C f₀).mp (he.symm ▸ hf),
      rfl⟩, congrArg Subtype.val he⟩

@[simp]
theorem automorphicToSmooth_equiv (f : S.datum.automorphicForms C₀) :
    D.automorphicToSmooth C (S.automorphicFormsEquiv C f) =
      S.smoothFunctionsEquiv (S.datum.automorphicToSmooth C₀ f) :=
  Subtype.ext rfl

theorem automorphicFormsEquiv_lie (X : S.datum.complexLieAlgebra) (f : S.datum.automorphicForms C₀) :
    S.automorphicFormsEquiv C (S.datum.automorphicLie C₀ X f) =
      D.automorphicLie C (S.complexLieEquiv X) (S.automorphicFormsEquiv C f) := by
  apply D.automorphicToSmooth_injective C
  simp only [automorphicToSmooth_equiv, CentralSimpleUnitaryData.automorphicToSmooth_automorphicLie]
  exact S.smoothFunctionsEquiv_lie C X _

theorem automorphicFormsEquiv_compact (k : S.datum.archimedeanCentralizer C₀)
    (f : S.datum.automorphicForms C₀) :
    S.automorphicFormsEquiv C (S.datum.automorphicKAction C₀ k f) =
      D.automorphicKAction C (S.archimedeanCentralizerHomeomorph C k) (S.automorphicFormsEquiv C f) := by
  apply D.automorphicToSmooth_injective C
  simp only [automorphicToSmooth_equiv, CentralSimpleUnitaryData.automorphicToSmooth_automorphicKAction]
  exact S.smoothFunctionsEquiv_realTranslation k.val _

theorem automorphicFormsEquiv_finite (g : S.datum.rationalInvolution.FiniteAdelicPoints)
    (f : S.datum.automorphicForms C₀) :
    S.automorphicFormsEquiv C (S.datum.automorphicFiniteAction C₀ g f) =
      D.automorphicFiniteAction C (S.finiteAdelicHomeomorph g) (S.automorphicFormsEquiv C f) := by
  apply D.automorphicToSmooth_injective C
  simp only [automorphicToSmooth_equiv, CentralSimpleUnitaryData.automorphicToSmooth_automorphicFiniteAction]
  exact S.smoothFunctionsEquiv_finiteTranslation g _

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
