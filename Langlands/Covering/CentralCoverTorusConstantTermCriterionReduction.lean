import Langlands.Covering.CentralCoverTorusContinuedConstantTerm
import Langlands.Covering.CentralCoverTorusEisensteinExtension
import Langlands.Covering.CentralCoverTorusCenterFinite
import Langlands.Covering.CentralCoverTorusEisensteinReduction
import Langlands.Covering.CentralCoverUniformGrowthTaylor
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Covering.CentralCoverIntertwiningCompactAverage
import Langlands.GroupScheme.Rational.ParabolicCharacterLattice

/-! # The constant-term criterion for torus Eisenstein series from two inputs

`coverTorusConstantTermCriterionReduction` proves that detection by the constant term along
`P` (`CoverTorusConstantTermDetectionStatement`) and the continued constant term along `P`
(`CoverTorusContinuedConstantTermStatement`) imply the constant-term criterion
`CoverTorusConstantTermCriterionStatement`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct Filter Set Topology
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

section Generic

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {E : Type*}

/-- A meromorphic function on an open subset `B` of `ℂⁿ` is, near every point of `B`, a weakly
holomorphic function on `ℂⁿ` divided by a scalar holomorphic function with nonzero germ at the
point; the local data of meromorphy are extended from the subtype `B` by zero. -/
theorem exists_flatNumerator_of_isMeromorphicOn {B : TopologicalSpace.Opens (Fin n → ℂ)}
    {f : B → V} {S : Set B} (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f S) (ν₀ : B) :
    ∃ q : (Fin n → ℂ) → ℂ, ¬ q =ᶠ[𝓝 (ν₀ : Fin n → ℂ)] 0 ∧
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ IsConnected W ∧ (ν₀ : Fin n → ℂ) ∈ W ∧ W ⊆ B ∧
        DifferentiableOn ℂ q W ∧
        ∃ k : (Fin n → ℂ) → V, (∀ φ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun ν => φ (k ν)) W) ∧
          ∀ ν : B, ν ∈ S → (ν : Fin n → ℂ) ∈ W → q ν • f ν = k ν := by
  classical
  obtain ⟨-, -, -, hloc⟩ := hf
  obtain ⟨W', hW'o, hW'c, hν₀W', g, h, hg, ⟨s, hsW', hgs⟩, hh, heq⟩ := hloc ν₀
  have hWao : IsOpen (Subtype.val '' W') := B.isOpen.isOpenMap_subtype_val W' hW'o
  have hWac : IsConnected (Subtype.val '' W') :=
    hW'c.image _ continuous_subtype_val.continuousOn
  have hν₀Wa : (ν₀ : Fin n → ℂ) ∈ Subtype.val '' W' := ⟨ν₀, hν₀W', rfl⟩
  have hWaB : Subtype.val '' W' ⊆ (B : Set (Fin n → ℂ)) := by
    rintro _ ⟨t, -, rfl⟩
    exact t.2
  have hdd : DifferentiableOn ℂ (extendOpens g) (Subtype.val '' W') :=
    differentiableOn_extendOpens hW'o hg
  refine ⟨extendOpens g, ?_, Subtype.val '' W', hWao, hWac, hν₀Wa, hWaB, hdd, extendOpens h, ?_,
    ?_⟩
  · intro h0
    have hz := eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hdd hWao hWac.isPreconnected
      hν₀Wa h0 (⟨s, hsW', rfl⟩ : (s : Fin n → ℂ) ∈ Subtype.val '' W')
    rw [extendOpens_coe] at hz
    exact hgs hz
  · intro φ
    have heqk : (fun t => φ (extendOpens h t)) = extendOpens fun t => φ (h t) := by
      funext t
      simp only [extendOpens]
      split_ifs <;> simp
    rw [heqk]
    exact differentiableOn_extendOpens hW'o (hh φ)
  · intro ν hνS hνW
    obtain ⟨t, htW', htν⟩ := hνW
    obtain rfl : t = ν := Subtype.val_injective htν
    rw [extendOpens_coe, extendOpens_coe]
    exact heq t ⟨hνS, htW'⟩

/-- **Local holomorphic extension from detection.** Let `V` be a space in which weakly
holomorphic curves have Taylor coefficients, `ev x` a family of continuous linear
forms, and `CT` an operation on functions with `ct y w = CT (x ↦ ev x w) y` continuous linear.
Let `f` be meromorphic on an open `W ⊆ ℂⁿ` with domain `Dm`, with observations `ev x (f t) = c t x`
on `Dm`. Suppose that `CT (c t) = Ψ t` on `Dm ∩ Ω` with `Ψ` holomorphic on the open set `Ω`, and
that `CT` detects the line jets of every local regularization `Gr = q c` of `c`. Then near every
point of `W ∩ Ω` the family `c` agrees on `Dm` with a holomorphic family. -/
theorem exists_local_extension_of_detection
    (htaylor : ∀ (U : Set ℂ) (g : ℂ → V), IsOpen U →
      (∀ ℓ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => ℓ (g t)) U) →
      ∀ (m : ℕ), ∀ z ∈ U, ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ, ℓ w = iteratedDeriv m (fun t => ℓ (g t)) z)
    (ev : E → V →L[ℂ] ℂ) (CT : (E → ℂ) → E → ℂ) (ct : E → V →L[ℂ] ℂ) (hct : ∀ x w, ct x w = CT (fun y => ev y w) x)
    {W : TopologicalSpace.Opens (Fin n → ℂ)} {f : W → V} {Dm : Set W}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f Dm)
    {c : (Fin n → ℂ) → E → ℂ} (hfc : ∀ t ∈ Dm, ∀ x, ev x (f t) = c t x)
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {Ψ : (Fin n → ℂ) → E → ℂ}
    (hΨ : ∀ x, DifferentiableOn ℂ (fun t => Ψ t x) Ω)
    (hCT : ∀ t ∈ Dm, (t : Fin n → ℂ) ∈ Ω → ∀ x, CT (c t) x = Ψ t x)
    (hdet : ∀ (O : Set (Fin n → ℂ)) (q : (Fin n → ℂ) → ℂ) (Gr : (Fin n → ℂ) → E → ℂ),
      IsOpen O → O ⊆ W → DifferentiableOn ℂ q O →
      (∀ x, DifferentiableOn ℂ (fun t => Gr t x) O) →
      (∀ t ∈ Dm, (t : Fin n → ℂ) ∈ O → ∀ x, q t * c t x = Gr t x) →
      ∀ s ∈ O, ∀ (v : Fin n → ℂ) (m : ℕ) (b : ℕ → ℂ),
        CT (fun x => ∑ i ∈ Finset.range m, b i * lineJet Gr s v i x) = 0 →
        ∀ x, ∑ i ∈ Finset.range m, b i * lineJet Gr s v i x = 0)
    (s₁ : W) (hs₁ : (s₁ : Fin n → ℂ) ∈ Ω) :
    ∃ O : Set (Fin n → ℂ), IsOpen O ∧ (s₁ : Fin n → ℂ) ∈ O ∧ O ⊆ W ∧ O ⊆ Ω ∧
      ∃ Hx : (Fin n → ℂ) → E → ℂ, (∀ x, DifferentiableOn ℂ (fun t => Hx t x) O) ∧
        ∀ t ∈ Dm, (t : Fin n → ℂ) ∈ O → ∀ x, Hx t x = c t x := by
  classical
  obtain ⟨q, hqne, Wa, hWao, hWac, hs₁Wa, hWaW, hq, k, hk, hqk⟩ := exists_flatNumerator_of_isMeromorphicOn hf s₁
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWao.inter hΩ) _ ⟨hs₁Wa, hs₁⟩
  set B₁ := Metric.ball (s₁ : Fin n → ℂ) ε with hB₁
  have hB₁o : IsOpen B₁ := Metric.isOpen_ball
  have hB₁Wa : B₁ ⊆ Wa := fun t ht => (hball ht).1
  have hB₁Ω : B₁ ⊆ Ω := fun t ht => (hball ht).2
  have hB₁W : B₁ ⊆ W := hB₁Wa.trans hWaW
  have hs₁B : (s₁ : Fin n → ℂ) ∈ B₁ := Metric.mem_ball_self hε
  set Gr : (Fin n → ℂ) → E → ℂ := fun t x => ev x (k t) with hGr
  set Gc : (Fin n → ℂ) → E → ℂ := fun t x => ct x (k t) with hGc
  have hreg : ∀ t ∈ Dm, (t : Fin n → ℂ) ∈ Wa → ∀ x, q t * c t x = Gr t x := by
    intro t htD htWa x
    simp only [Gr, ← hqk t htD htWa, map_smul, smul_eq_mul, hfc t htD x]
  have hDmd : (W : Set (Fin n → ℂ)) ⊆ closure (Subtype.val '' Dm) := fun s hs =>
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨s, hs⟩, hf.2.1 _, rfl⟩
  have hdens : ∀ O : Set (Fin n → ℂ), IsOpen O → O ⊆ W →
      O ⊆ closure (O ∩ Subtype.val '' Dm) := fun O hO hOW x hx =>
    hO.inter_closure ⟨hx, hDmd (hOW hx)⟩
  have hcdiff : ∀ x, DifferentiableOn ℂ (fun t => c t x) (Subtype.val '' Dm) := by
    intro x
    refine (differentiableOn_extendOpens hf.1 (hf.2.2.1 (ev x))).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [extendOpens_coe, hfc t ht x]
  have hDmo : IsOpen (Subtype.val '' Dm) := W.isOpen.isOpenMap_subtype_val _ hf.1
  -- detection hypothesis of the division theorem
  have hdetB : ∀ ν ∈ B₁, ∀ e' : Fin n → ℂ, ∀ (N : ℕ) (cc : ℕ → ℂ),
      (∀ y, ∑ i ∈ Finset.range N, cc i * lineJet Gc ν e' i y = 0) →
        ∀ x, ∑ i ∈ Finset.range N, cc i * lineJet Gr ν e' i x = 0 := by
    intro ξ hξ e' N cc h0
    have hU' : IsOpen {t : ℂ | ξ + t • e' ∈ B₁} :=
      hB₁o.preimage (f := fun t : ℂ => ξ + t • e') (by fun_prop)
    have h0' : (0 : ℂ) ∈ {t : ℂ | ξ + t • e' ∈ B₁} := by simpa using hξ
    have hline : ∀ ℓ : V →L[ℂ] ℂ,
        DifferentiableOn ℂ (fun t : ℂ => ℓ (k (ξ + t • e'))) {t : ℂ | ξ + t • e' ∈ B₁} :=
      fun ℓ => ((hk ℓ).mono hB₁Wa).comp (by fun_prop) (fun _ ht => ht)
    choose w hw using fun i : ℕ => htaylor _ _ hU' hline i 0 h0'
    have hjetG : ∀ i x, lineJet Gr ξ e' i x = ev x (w i) := fun i x => (hw i (ev x)).symm
    have hjetC : ∀ i y, lineJet Gc ξ e' i y = ct y (w i) := fun i y => (hw i (ct y)).symm
    set ψ : V := ∑ i ∈ Finset.range N, cc i • w i with hψ
    have hψev : ∀ x, ev x ψ = ∑ i ∈ Finset.range N, cc i * lineJet Gr ξ e' i x := by
      intro x
      simp only [hψ, map_sum, map_smul, smul_eq_mul, hjetG]
    have hfun : (fun x => ∑ i ∈ Finset.range N, cc i * lineJet Gr ξ e' i x) =
        fun x => ev x ψ := funext fun x => (hψev x).symm
    have hCT0 : CT (fun x => ∑ i ∈ Finset.range N, cc i * lineJet Gr ξ e' i x) = 0 := by
      funext y
      rw [hfun, ← hct, Pi.zero_apply]
      simp only [hψ, map_sum, map_smul, smul_eq_mul, ← hjetC]
      exact h0 y
    exact hdet B₁ q Gr hB₁o hB₁W (hq.mono hB₁Wa) (fun x => (hk (ev x)).mono hB₁Wa)
      (fun t htD htB x => hreg t htD (hB₁Wa htB) x) ξ hξ e' N cc hCT0
  -- divisibility of the constant term
  have hctB : ∀ y, ∃ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h B₁ ∧
      ∀ ν ∈ B₁, (fun _ => (1 : ℂ)) ν * Gc ν y = q ν * h ν := by
    intro y
    refine ⟨fun t => Ψ t y, (hΨ y).mono hB₁Ω, ?_⟩
    have hEq : EqOn (fun ν => Gc ν y) (fun ν => q ν * Ψ ν y) B₁ := by
      refine EqOn.of_subset_closure (s := B₁ ∩ Subtype.val '' Dm) ?_ ?_ ?_ inter_subset_left
        (hdens B₁ hB₁o hB₁W)
      · rintro _ ⟨hB, t, htD, rfl⟩
        simp only [Gc]
        rw [← hqk t htD (hB₁Wa hB), map_smul, smul_eq_mul, hct]
        have hc : (fun z => ev z (f t)) = c t := funext (hfc t htD)
        rw [hc, hCT t htD (hB₁Ω hB)]
      · exact ((hk (ct y)).mono hB₁Wa).continuousOn
      · exact ((hq.mono hB₁Wa).mul ((hΨ y).mono hB₁Ω)).continuousOn
    intro ν hν
    rw [one_mul]
    exact hEq hν
  have hpne : ∃ᶠ t in 𝓝 (s₁ : Fin n → ℂ), q t ≠ 0 := by
    intro h
    apply hqne
    filter_upwards [h] with t ht
    simpa using ht
  obtain ⟨W₂, hW₂, H, hH, hpH, -⟩ := exists_lineJet_division (G := Gr) (Gc := Gc)
    (a := fun _ => (1 : ℂ)) (p := q) hB₁o hs₁B (fun x => (hk (ev x)).mono hB₁Wa)
    (fun y => (hk (ct y)).mono hB₁Wa) (differentiableOn_const 1) (hq.mono hB₁Wa) hpne hdetB hctB
  set O := interior W₂ ∩ B₁ with hO
  have hOo : IsOpen O := isOpen_interior.inter hB₁o
  have hOB : O ⊆ B₁ := inter_subset_right
  refine ⟨O, hOo, ⟨mem_interior_iff_mem_nhds.mpr hW₂, hs₁B⟩, hOB.trans hB₁W, hOB.trans hB₁Ω,
    H, fun x => (hH x).mono fun t ht => interior_subset ht.1, ?_⟩
  intro t htD htO x
  obtain ⟨s, hsWa, hqs⟩ : ∃ s ∈ Wa, q s ≠ 0 :=
    (hpne.and_eventually (hWao.mem_nhds hs₁Wa)).exists.imp fun s hs => ⟨hs.2, hs.1⟩
  set S := O ∩ Subtype.val '' Dm with hS
  have hSo : IsOpen S := hOo.inter hDmo
  have hSWa : S ⊆ Wa := fun t ht => hB₁Wa (hOB ht.1)
  have hEq : EqOn (fun t => H t x) (fun t => c t x) S := by
    refine EqOn.of_subset_closure (s := S ∩ {t | q t ≠ 0}) ?_ ?_ ?_ inter_subset_left
      (subset_closure_inter_ne_zero hq hWao hWac.isPreconnected ⟨s, hsWa, hqs⟩ hSo hSWa)
    · rintro t' ⟨⟨htO', t'', ht''D, rfl⟩, hq'⟩
      have h1 := hpH t'' (interior_subset htO'.1) x
      have h2 := hreg t'' ht''D (hB₁Wa (hOB htO')) x
      simp only [one_mul] at h1
      exact mul_left_cancel₀ hq' (h1.trans h2.symm)
    · exact ((hH x).mono fun t ht => interior_subset ht.1.1).continuousOn
    · exact ((hcdiff x).mono inter_subset_right).continuousOn
  exact hEq ⟨htO, t, htD, rfl⟩

end Generic

section Frechet

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {d N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}
  {rho : MatrixRepresentation G (Fin N)} {hN : 0 < N} {hrho : IsClosedSubgroup rho}

/-- **A common domain for local Fréchet germs.** Let `c` be a family of functions on the
covering, parametrized by a finite-dimensional complex vector space `X`, which near every point
of every linear coordinate system is the value, on the domain of holomorphy of a meromorphic germ
in a space of uniform moderate growth of finite level, of that germ, with a property `Q` there.
Then there is a set `U₁`, open and dense in coordinates, on which `c` has the property `Q`, and
near every point of every coordinate system `c` is the value of a meromorphic germ with domain of
holomorphy exactly the part of `U₁` in the chart. -/
theorem exists_frechetGerms_on_commonDomain {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (hπ : IsFiniteCentralCovering π) {c : X → E → ℂ}
    (Q : (E → ℂ) → Prop)
    (hloc : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ (f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) (D : Set W),
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D ∧
            ∀ s ∈ D, UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
              c (e s) ∧ Q (c (e s))) :
    ∃ U₁ : Set X, IsOpenDenseInCoordinates U₁ ∧ (∀ lam ∈ U₁, Q (c lam)) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
        ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
          ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
            ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
              let D' : Set W := {s | e s.val ∈ U₁}
              IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                  (f s) = c (e s.val) := by
  classical
  set n₀ := Module.finrank ℂ X
  set e₀ : (Fin n₀ → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm with he₀
  choose W₀ hW₀ R₀ L₀ hL₀ f₀ D₀ hf₀ heq₀ using hloc n₀ e₀
  set Ω : Set (Fin n₀ → ℂ) := ⋃ t, Subtype.val '' D₀ t with hΩ
  set U₁ : Set X := e₀.symm ⁻¹' Ω with hU₁
  have hΩo : IsOpen Ω :=
    isOpen_iUnion fun t => (W₀ t).isOpen.isOpenMap_subtype_val _ (hf₀ t).1
  have hΩd : Dense Ω := fun t =>
    closure_mono (subset_iUnion (fun t => Subtype.val '' D₀ t) t)
      (image_closure_subset_closure_image continuous_subtype_val
        ⟨⟨t, hW₀ t⟩, (hf₀ t).2.1 _, rfl⟩)
  have hcΩ : ∀ x, DifferentiableOn ℂ (fun s => c (e₀ s) x) Ω := by
    intro x s hs
    obtain ⟨t, ht⟩ := mem_iUnion.mp hs
    have hd := (Langlands.Analysis.IsMeromorphicOn.hasLocalDenominators_of_eqOn (hf₀ t)
      (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho (R₀ t) (L₀ t) x)
      (Ψ := fun s => c (e₀ s) x) (D := Subtype.val '' D₀ t)
      (fun s => Subtype.val_injective.mem_set_image.symm)
      (fun s hs => congrFun (heq₀ t s hs).1 x)).2
    have hopen : IsOpen ((W₀ t : Set (Fin n₀ → ℂ)) ∩ Subtype.val '' D₀ t) :=
      (W₀ t).isOpen.inter ((W₀ t).isOpen.isOpenMap_subtype_val _ (hf₀ t).1)
    have hsW : s ∈ (W₀ t : Set (Fin n₀ → ℂ)) ∩ Subtype.val '' D₀ t := by
      obtain ⟨s', hs', rfl⟩ := ht
      exact ⟨s'.2, s', hs', rfl⟩
    exact ((hd s hsW).differentiableAt (hopen.mem_nhds hsW)).differentiableWithinAt
  -- transport to an arbitrary coordinate system
  have hT (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) :
      IsOpen (e ⁻¹' U₁) ∧ Dense (e ⁻¹' U₁) ∧
        ∀ x, DifferentiableOn ℂ (fun s => c (e s) x) (e ⁻¹' U₁) := by
    let T : (Fin n → ℂ) ≃L[ℂ] (Fin n₀ → ℂ) := (e.trans e₀.symm).toContinuousLinearEquiv
    have hTapp : ∀ s, T s = e₀.symm (e s) := fun s => rfl
    have hpre : e ⁻¹' U₁ = T ⁻¹' Ω := by
      ext s
      simp only [hU₁, mem_preimage, hTapp]
    refine ⟨hpre ▸ hΩo.preimage T.continuous, hpre ▸ hΩd.preimage T.toHomeomorph.isOpenMap,
      fun x => ?_⟩
    rw [hpre]
    have hcomp : (fun s => c (e s) x) = (fun s => c (e₀ s) x) ∘ T := by
      funext s
      simp only [Function.comp_apply, hTapp, LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact (hcΩ x).comp T.differentiable.differentiableOn (fun s hs => hs)
  refine ⟨U₁, fun n e => ⟨(hT n e).1, (hT n e).2.1⟩, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨t, s, hs, hs'⟩ := mem_iUnion.mp (show e₀.symm lam ∈ Ω from hlam)
    have h := (heq₀ t s hs).2
    rwa [hs', LinearEquiv.apply_symm_apply] at h
  · intro n e s₀
    obtain ⟨W, hs₀W, R, L, hL, f, D, hf, heq⟩ := hloc n e s₀
    obtain ⟨hTo, hTd, hTc⟩ := hT n e
    obtain ⟨f', hf', hf'obs, -⟩ :=
      Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations
        (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL)
        (fun x => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L x)
        (fun w hw => UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
          (funext fun x => hw x))
        hf hTo hTd (Φ := fun s x => c (e s) x) hTc
        (fun t ht _ x => congrFun (heq t ht).1 x)
    exact ⟨W, hs₀W, R, L, hL, f', hf', fun s hs => funext fun x => hf'obs s hs x⟩

end Frechet

/-- Detection by the constant term along `P` and the continued constant term along `P` give
the constant-term criterion for split torus Eisenstein series on finite central coverings. -/
theorem coverTorusConstantTermCriterion_of_inputs
    (hdet : CoverTorusConstantTermDetectionStatement.{u, v})
    (hct : CoverTorusContinuedConstantTermStatement.{u, v}) :
    CoverTorusConstantTermCriterionStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU K hK
    N d rho hN hrho hsmooth hcalc hKmax H χ hχ φ hφ E' hE' D hD hInt
  classical
  have : FiniteDimensional ℂ (ComplexCharacterParameter F P) := by
    have := (r.rationalCharacters_free_finite hG).2
    exact Module.Finite.base_change ℤ ℂ _
  have : IsClosedImmersion (iU ≫ p).hom.hom.left :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  have : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
  have : CompactSpace
      (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iU ≫ p))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU ≫ p) hU.1.smooth
      hU.1.connectedSpace hU.1.isUnipotent
  -- Step 1: a common domain of holomorphy `U₁` for the given continuation `E'`
  obtain ⟨U₁, hU₁, hQ, hgermE⟩ := exists_frechetGerms_on_commonDomain hπ (c := E')
    (fun f => IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range
      (K.comap (ofInfinite F G).toMonoidHom) rho f) hE'.2
  have hcontE : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (eisensteinSeries hK π σ φ) E' U₁ :=
    ⟨fun x => isMeromorphicInCoordinatesOn_of_frechetGerms hgermE x, hE'.1⟩
  -- Step 2: the Weyl data and the continued constant term along `P`
  obtain ⟨k, π', w, c, H', χ', hmul, hπ', hw, hχ', hH', hχχ', hform⟩ :=
    hct F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho hsmooth hcalc
      hKmax H χ hχ φ hφ
  have hMc : ∀ i : Fin k, ∃ Mc : ComplexCharacterParameter F P → E → ℂ,
      IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
        (intertwiningOperator hK hK π σ iU l iU jU (c i) π' (w i) φ) Mc D := by
    intro i
    obtain ⟨Mc, hMc⟩ := hInt P M U A p iU l a r hA hT π' (w i) (c i) hU hmul hπ' (hw i) jU hjU
      hK (H' i) (χ' i) (hχ' i) (hH' i) (hχχ' i)
    exact ⟨Mc φ, (hMc φ (Set.mem_singleton φ)).1⟩
  choose Mc hMc using hMc
  set Ψ : ComplexCharacterParameter F P → E → ℂ := fun lam x =>
    ∑ i, hK.heightPower (weylParameter l (c i) π' lam) (π x) * Mc i lam x with hΨ
  have hformE : ∀ lam ∈ U₁, lam ∈ D → ∀ x,
      coverParabolicConstantTerm iU hU jU (E' lam) x = Ψ lam x :=
    fun lam h1 h2 x => hform E' U₁ hcontE Mc (fun _ => D) hMc lam h1 (fun _ => h2) x
  have hΨdiff : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (x : E),
      DifferentiableOn ℂ (fun s => Ψ (e s) x) (e ⁻¹' D) := by
    intro n e x
    refine DifferentiableOn.fun_sum fun i _ => ?_
    exact ((hK.differentiable_heightPower ((weylParameter l (c i) π').comp e.toLinearMap)
      (π x)).differentiableOn).mul
      (differentiableOn_of_isHolomorphicOn (((hMc i).1 x).2 n e).2.2.1)
  -- Step 3: local holomorphic extensions at the points of `D`
  have hjH := IsUnipotentLift.comp_inclusion_adelicPointsRange p iU hjU
  have hlocext : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₁ : Fin n → ℂ), e s₁ ∈ D →
      ∃ O : Set (Fin n → ℂ), IsOpen O ∧ s₁ ∈ O ∧ O ⊆ e ⁻¹' D ∧
        ∃ Hx : (Fin n → ℂ) → E → ℂ, (∀ x, DifferentiableOn ℂ (fun t => Hx t x) O) ∧
          ∀ t ∈ O, e t ∈ U₁ → ∀ x, Hx t x = E' (e t) x := by
    intro n e s₁ hs₁
    obtain ⟨W, hs₁W, R, L, hL, f, hf, hfeq⟩ := hgermE n e s₁
    obtain ⟨O, hOo, hs₁O, hOW, hOD, Hx, hHx, hagree⟩ :=
      exists_local_extension_of_detection
        (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL)
        (fun x => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L x)
        (coverParabolicConstantTerm iU hU jU)
        (fun x => UniformGrowthFrechetSpace.constantTermEvaluation (iU ≫ p) hsmooth hcalc rho
          hN hrho R L hπ.isCoveringMap hjH x)
        (fun x w => rfl) hf (c := fun t => E' (e t)) (fun t ht x => congrFun (hfeq t ht) x)
        (Ω := e ⁻¹' D) (hD n e).1 (Ψ := fun t => Ψ (e t)) (hΨdiff n e)
        (fun t ht htD x => hformE (e t) ht htD x)
        (fun O q Gr hO hOW hq hGr hreg s hs v m b h0 =>
          hdet F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho hsmooth
            hcalc hKmax H χ hχ φ hφ E' U₁ hcontE n e O q Gr hO hq hGr
            (fun s' hs' he x => hreg ⟨s', hOW hs'⟩ he hs' x) s hs v m b h0)
        ⟨s₁, hs₁W⟩ hs₁
    exact ⟨O, hOo, hs₁O, hOD, Hx, hHx, fun t ht he x => hagree ⟨t, hOW ht⟩ he ht x⟩
  -- Step 4: the continuation `E''`, defined through the local extensions in one chart `e₀`
  set n₀ := Module.finrank ℂ (ComplexCharacterParameter F P)
  set e₀ : (Fin n₀ → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P :=
    (Module.finBasis ℂ (ComplexCharacterParameter F P)).equivFun.symm with he₀
  have he₀D : ∀ lam ∈ D, e₀ (e₀.symm lam) ∈ D := fun lam h => by
    rwa [LinearEquiv.apply_symm_apply]
  choose O₀ hO₀o hO₀s hO₀D Hx₀ hHx₀ hagree₀ using hlocext n₀ e₀
  let E'' : ComplexCharacterParameter F P → E → ℂ := fun lam =>
    if h : lam ∈ D then Hx₀ (e₀.symm lam) (he₀D lam h) (e₀.symm lam) else E' lam
  have hE''D : ∀ lam (h : lam ∈ D), E'' lam = Hx₀ (e₀.symm lam) (he₀D lam h) (e₀.symm lam) :=
    fun lam h => by simp only [E'', h, ↓reduceDIte]
  have hE''nD : ∀ lam, lam ∉ D → E'' lam = E' lam := fun lam h => by
    simp only [E'', h, ↓reduceDIte]
  have hmono : ∀ {R R' : ℝ} {lam : ComplexCharacterParameter F P}, R ≤ R' →
      r.IsRegularParameter hA hT R' lam → r.IsRegularParameter hA hT R lam :=
    fun hRR' h α hα => hRR'.trans_lt (h α hα)
  -- agreement of `E''` with every local extension
  have hP1 : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (O : Set (Fin n → ℂ)) (Hx : (Fin n → ℂ) → E → ℂ),
      IsOpen O → O ⊆ e ⁻¹' D → (∀ x, DifferentiableOn ℂ (fun t => Hx t x) O) →
      (∀ t ∈ O, e t ∈ U₁ → ∀ x, Hx t x = E' (e t) x) → ∀ t ∈ O, ∀ x, E'' (e t) x = Hx t x := by
    intro n e O Hx hOo hOD hHx hag t ht x
    have hD' : e t ∈ D := hOD ht
    set s := e₀.symm (e t) with hs
    rw [hE''D (e t) hD']
    let T : (Fin n₀ → ℂ) ≃L[ℂ] (Fin n → ℂ) := (e₀.trans e.symm).toContinuousLinearEquiv
    have hTapp : ∀ y, T y = e.symm (e₀ y) := fun y => rfl
    have heT : ∀ y, e (T y) = e₀ y := fun y => by rw [hTapp, LinearEquiv.apply_symm_apply]
    set O' := O₀ s (he₀D (e t) hD') ∩ T ⁻¹' O with hO'
    have hO'o : IsOpen O' := (hO₀o _ _).inter (hOo.preimage T.continuous)
    have hTs : T s = t := by rw [hTapp, hs, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    have hsO' : s ∈ O' := ⟨hO₀s _ _, by rw [mem_preimage, hTs]; exact ht⟩
    have hEq : EqOn (fun y => Hx₀ s (he₀D (e t) hD') y x) (fun y => Hx (T y) x) O' := by
      refine EqOn.of_subset_closure (s := O' ∩ e₀ ⁻¹' U₁) ?_ ?_ ?_ inter_subset_left
        (fun y hy => hO'o.inter_closure ⟨hy, (hU₁ n₀ e₀).2 y⟩)
      · rintro y ⟨⟨hy₀, hyT⟩, hyU⟩
        simp only
        rw [hagree₀ _ _ y hy₀ hyU x, hag (T y) hyT (by rw [heT]; exact hyU) x, heT]
      · exact ((hHx₀ _ _ x).mono inter_subset_left).continuousOn
      · exact ((hHx x).comp T.differentiable.differentiableOn
          (fun y hy => hy.2)).continuousOn
    have := hEq hsO'
    simp only at this
    rw [this, hTs]
  have hP2 : ∀ lam ∈ U₁, E'' lam = E' lam := by
    intro lam hlam
    by_cases hD' : lam ∈ D
    · funext x
      rw [hE''D lam hD']
      have := hagree₀ (e₀.symm lam) (he₀D lam hD') (e₀.symm lam) (hO₀s _ _)
        (by rw [LinearEquiv.apply_symm_apply]; exact hlam) x
      rwa [LinearEquiv.apply_symm_apply] at this
    · exact hE''nD lam hD'
  have hE''diff : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (x : E),
      DifferentiableOn ℂ (fun s => E'' (e s) x) (e ⁻¹' D) := by
    intro n e x s₁ hs₁
    obtain ⟨O, hOo, hs₁O, hOD, Hx, hHx, hag⟩ := hlocext n e s₁ hs₁
    have heq : (fun t => E'' (e t) x) =ᶠ[𝓝 s₁] fun t => Hx t x :=
      eventually_of_mem (hOo.mem_nhds hs₁O) fun t ht => hP1 n e O Hx hOo hOD hHx hag t ht x
    exact ((((hHx x) s₁ hs₁O).differentiableAt (hOo.mem_nhds hs₁O)).congr_of_eventuallyEq
      heq).differentiableWithinAt
  -- Step 5: Fréchet germs of `E''` with domain of holomorphy `D`
  have hgerm'' : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₀ : Fin n → ℂ), ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                E'' (e s.val) := by
    intro n e s₀
    obtain ⟨W, hs₀W, R, L, hL, f, hf, hfeq⟩ := hgermE n e s₀
    obtain ⟨f', hf', hf'obs, -⟩ :=
      Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations
        (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL)
        (fun x => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L x)
        (fun w hw => UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
          (funext fun x => hw x))
        hf (hD n e).1 (hD n e).2 (Φ := fun s x => E'' (e s) x) (fun x => hE''diff n e x)
        (fun t ht _ x => by
          change UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f t) x = _
          rw [hfeq t ht, hP2 _ ht])
    exact ⟨W, hs₀W, R, L, hL, f', hf', fun s hs => funext fun x => hf'obs s hs x⟩
  -- Conclusion
  refine ⟨E'', ⟨fun x => isMeromorphicInCoordinatesOn_of_frechetGerms hgerm'' x, ?_⟩, ?_,
    hgerm''⟩
  · obtain ⟨R₁, hR₁⟩ := hE'.1
    obtain ⟨R₂, hR₂⟩ := exists_regular_differentiableOn_eisensteinSeries r hA hT hG hU hπ hσ hjU
      hK rho hφ.1.1.1 hφ.1.1.2.2.2
    refine ⟨max R₁ R₂, fun lam hlam => ?_⟩
    have h1 : r.IsRegularParameter hA hT R₁ lam :=
      hmono (le_max_left _ _) hlam
    by_cases hD' : lam ∈ D
    · funext x
      rw [hE''D lam hD']
      set s := e₀.symm lam with hs
      set O' := O₀ s (he₀D lam hD') ∩ {y | r.IsRegularParameter hA hT (max R₁ R₂) (e₀ y)}
        with hO'
      have hO'o : IsOpen O' :=
        (hO₀o _ _).inter (isOpen_setOf_isRegularParameter r hA hT hG (max R₁ R₂) e₀)
      have hsR : r.IsRegularParameter hA hT (max R₁ R₂) (e₀ s) := by
        rw [hs, LinearEquiv.apply_symm_apply]
        exact hlam
      have hsO' : s ∈ O' := ⟨hO₀s _ _, hsR⟩
      have hEq : EqOn (fun y => Hx₀ s (he₀D lam hD') y x)
          (fun y => eisensteinSeries hK π σ φ (e₀ y) x) O' := by
        refine EqOn.of_subset_closure (s := O' ∩ e₀ ⁻¹' U₁) ?_ ?_ ?_ inter_subset_left
          (fun y hy => hO'o.inter_closure ⟨hy, (hU₁ n₀ e₀).2 y⟩)
        · rintro y ⟨⟨hy₀, hyR⟩, hyU⟩
          simp only
          rw [hagree₀ _ _ y hy₀ hyU x,
            hR₁ _ (hmono (le_max_left _ _) hyR)]
        · exact ((hHx₀ _ _ x).mono inter_subset_left).continuousOn
        · exact ((hR₂ n₀ e₀ x).mono fun y hy =>
            hmono (le_max_right _ _) hy.2).continuousOn
      have := hEq hsO'
      simp only at this
      rw [this, hs, LinearEquiv.apply_symm_apply]
    · rw [hE''nD lam hD']
      exact hR₁ lam h1
  · intro lam hlam
    obtain ⟨W, hsW, R, L, hL, f, -, hfeq⟩ := hgerm'' n₀ e₀ (e₀.symm lam)
    have hmem : (⟨e₀.symm lam, hsW⟩ : W) ∈ {s : W | e₀ s.val ∈ D} := he₀D lam hlam
    have hval := hfeq _ hmem
    simp only [LinearEquiv.apply_symm_apply] at hval
    rw [← hval]
    refine UniformGrowthFrechetSpace.isCoverSmoothAutomorphicFunctionOn_toFun hcalc rho σ hN hrho
      R L hL (f _) ?_
    rw [hval]
    exact forall_isCenterFinite_of_frechetGerms hcalc rho σ hN hrho hπ hgerm'' hU₁
      (fun lam' hlam' _ => by rw [hP2 lam' hlam']; exact (hQ lam' hlam').2.2.2.1) lam hlam

/-- The reduction of the constant-term criterion to two inputs: detection by the constant term
along `P` (`CoverTorusConstantTermDetectionStatement`) and the continued constant term along `P`
(`CoverTorusContinuedConstantTermStatement`) imply `CoverTorusConstantTermCriterionStatement`. -/
def CoverTorusConstantTermCriterionReductionStatement : Prop :=
  CoverTorusConstantTermDetectionStatement.{u, v} →
    CoverTorusContinuedConstantTermStatement.{u, v} →
      CoverTorusConstantTermCriterionStatement.{u, v}

/-- `CoverTorusConstantTermCriterionReductionStatement` holds. -/
theorem coverTorusConstantTermCriterionReduction :
    CoverTorusConstantTermCriterionReductionStatement.{u, v} :=
  fun hdet hct => coverTorusConstantTermCriterion_of_inputs hdet hct

end Langlands.Covering.CentralCover
