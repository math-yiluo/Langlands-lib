import Langlands.Stabilization.Local.TwistedEllipticQuotient
import Langlands.Stabilization.Local.TwistedCuspidalProof
import Langlands.Stabilization.Local.TwistedThetaSpectrumProof
import Langlands.Stabilization.Local.TwistedTransferSpectrumProof
import Langlands.Stabilization.Local.HeightChangeProof

/-! # The spectral estimates descend to forms modulo induction -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z

private theorem descend_coefficients {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {H : Type*} (d : H → (A →ₗ[ℂ] B))
    (Z : Submodule ℂ (Module.Dual ℂ B)) (hz : ∀ χ ∈ Z, ∀ f a, χ (d a f) = 0) :
    ∃! Q : (Module.Dual ℂ B ⧸ Z) →ₗ[ℂ] A →ₗ[ℂ] (H → ℂ),
      ∀ χ f a, Q (Z.mkQ χ) f a = χ (d a f) := by
  let e : Module.Dual ℂ B →ₗ[ℂ] A →ₗ[ℂ] (H → ℂ) := {
    toFun := fun χ => LinearMap.pi fun a => χ.comp (d a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h : Z ≤ LinearMap.ker e := by
    intro χ hχ
    exact LinearMap.ext fun f => funext (hz χ hχ f)
  refine ⟨Z.liftQ e h, fun _ _ _ => rfl, ?_⟩
  intro Q hQ
  apply LinearMap.ext
  intro y
  obtain ⟨χ, rfl⟩ := Z.mkQ_surjective y
  exact LinearMap.ext fun f => funext (hQ χ f)

theorem twistedEllipticQuotient : TwistedEllipticQuotientStatement.{v,w,z} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R B I J hi hj exp Z
  have hz (χ : Dist M.tests) (hχ : χ ∈ Z) (f : tests t B.param.P.value) (a : HeightImage M.α) :
      χ ((sourceChart M).component a (epsilon C B.coord f)) = 0 := by
    induction hχ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨Y, W, K, E, V, n, i, d, Λ, l, T, τ, -, rfl⟩ := hψ
      change τ (T.c ((sourceChart M).component a (epsilon C B.coord f))) = 0
      rw [((twistedCuspidal R B I J hi hj exp) T).2 f a, map_zero]
    | zero => rfl
    | add _ _ _ _ h h' => exact (congrArg₂ (· + ·) h h').trans (add_zero _)
    | smul c _ _ h => exact (congrArg (c • ·) h).trans (smul_zero _)
  refine ⟨descend_coefficients (fun a => ((sourceChart M).component a).comp (epsilon C B.coord))
    Z hz, ?_⟩
  obtain ⟨rep, ⟨c, hc⟩, -⟩ := (twistedMeasuredDefect R).2.2 B I J hi hj exp
  obtain ⟨u, hu⟩ := rep.2.2.2.2
  refine ⟨u, fun f => ⟨(hu f).1, (hu f).2, ?_⟩⟩
  intro Y hY V _ _ Λ full e a T κ r k aligned rat ordinary elliptic W π hπ
  obtain ⟨T'⟩ := (Epsilon.heightChange.{0,0,0,z,0,0} orbitalQuotient (chart (G ⊥)) a).1
  let p := S.compactTheta (O.φ ⊥) ⊤ (R.top f.val)
  let q := R.endoscopicClass f.val
  let common : Set (W.compact.Q →ₗ[ℂ] ℂ) := (ordinary ⊓ elliptic : Submodule ℂ (Dist M.tests))
    |>.carrier
  have ord : HasSpectrum W r common (T.classes (R.bottom.symm p)) := by
    let traces : Set (W.compact.Q →ₗ[ℂ] ℂ) := Set.range fun i => (Y.trace ⊥ i).comp k
    have ht := (twistedThetaSpectrum Y O hY ⊥ full a T' r rat).2 ⊤ (R.top f.val)
    have htr : HasSpectrum W r traces (T.classes (R.bottom.symm p)) := by
      apply has_iff.mpr
      rintro _ ⟨i, rfl⟩
      have eq : classCoefficient W ((Y.trace ⊥ i).comp k) (T.classes (R.bottom.symm p)) =
          classCoefficient ((chart (G ⊥)).reindex a).orb (Y.trace ⊥ i) (T'.classes p) := by
        funext y
        have left := T.component (e.symm y) (R.bottom.symm p)
        have right := T'.component (a.symm y) p
        rw [e.apply_symm_apply] at left
        rw [a.apply_symm_apply] at right
        exact congrArg (Y.trace ⊥ i) ((congrArg k left).trans ((aligned y p).trans right.symm))
      rw [eq]
      exact has_iff.mp ht _ (Submodule.subset_span ⟨i, rfl⟩)
    have hs := ((EndoscopicSpectrum.linear fourierSeries full r).2 W traces).2 _ htr
    exact has_iff.mpr fun ψ hψ => has_iff.mp hs ψ hψ.1
  have endo : HasSpectrum W r common (T.classes q) := by
    have ht := (twistedTransferSpectrum C.E full e T r q).2
    have incl : elliptic ≤ Submodule.span ℂ {χ | SpectralExpansion C.E e r q χ} :=
      Submodule.span_mono fun _ hχ => Or.inl hχ
    exact has_iff.mpr fun ψ hψ => has_iff.mp ht ψ (incl hψ.2)
  have eq : T.classes (epsilon C B.coord f) =
      T.classes (R.bottom.symm p) - T.classes q + W.ofCompact (c f) := by
    have eq' : R.difference f.val = R.bottom.symm p - q := R.bottom.symm.map_sub _ _
    exact (congrArg T.classes (hc f).1).trans ((map_add T.classes _ _).trans
      (congrArg₂ (· + ·) ((congrArg T.classes eq').trans (map_sub T.classes _ _))
        (T.compact (c f))))
  have base := (((EpsilonSpectrum.epsilonSpectrum (EndoscopicSpectrum.linear fourierSeries)
    orbitalClassCoefficient).2 full r W common).2 _ _ _ _ eq ord endo).1
  let family : Set (W.compact.Q →ₗ[ℂ] ℂ) := (π : Set (Dist M.tests))
  have hs : HasSpectrum W r family (T.classes (epsilon C B.coord f)) := by
    apply has_iff.mpr
    intro χ hχ
    obtain ⟨ρ, hρ, ψ, hψ, rfl⟩ := Submodule.mem_sup.mp (hπ hχ)
    have he : classCoefficient W (ρ + ψ) (T.classes (epsilon C B.coord f)) =
        classCoefficient W ρ (T.classes (epsilon C B.coord f)) := by
      funext y
      obtain ⟨x, rfl⟩ := e.surjective y
      let b := W.component (e x) (T.classes (epsilon C B.coord f))
      have hb : ψ b = 0 := (congrArg ψ (T.component x (epsilon C B.coord f))).trans (hz ψ hψ f x)
      exact (congrArg (ρ b + ·) hb).trans (add_zero _)
    rw [he]
    exact has_iff.mp base ρ hρ
  refine ⟨hs, ?_⟩
  have localClass : W.almost.classOf (T.test (u f)) = T.classes (epsilon C B.coord f) :=
    (T.classOf (u f)).symm.trans (congrArg T.classes (hu f).1)
  have spec := (congrArg (HasSpectrum W r family) localClass).mpr hs
  refine ⟨(hu f).2.imp fun K hK => ?_, ?_, ?_, ?_⟩
  · rw [T.val]
    exact hK
  · intro j hj'
    change W.almost.eval j (W.almost.classOf (T.test (u f))) = _
    rw [localClass]
    exact (T.eval j _).trans (rep.1 f j hj')
  · rintro _ ⟨ψ, hψ, rfl⟩
    erw [← (orbitalClassCoefficient W).1 ψ (T.test (u f))]
    exact spec.1 ψ hψ
  · intro ψ hψ
    obtain ⟨g, hg, hg'⟩ := spec.2 ψ hψ
    refine ⟨g, hg, ?_⟩
    unfold spectralFunction
    erw [← (orbitalClassCoefficient W).1 ψ (T.test (u f))]
    exact hg'

end Langlands.Stabilization.Local.Twisted
