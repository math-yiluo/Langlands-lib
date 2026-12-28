import Langlands.Stabilization.Ordinary.Spectral.RadiusDetermination
import Langlands.Stabilization.Ordinary.Spectral.RadiusModels
import Langlands.Stabilization.Spectral.AdelicSpectralIdentityProof

/-! # The two discrete comparisons from identities at occupied radii -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeRegroup
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe r u v w v' w' z

variable {F : Type} [Field F] [NumberField F]

section Spectrum
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {N : AdelicSpectralNorms D}
  {B : AdelicEndoscopicFamily.{v,w,v',w',u} S} {d : I → ℂ} {t : ℝ}

/-- Imaginary sizes of the infinitesimal characters of nonzero constituents. -/
def radii (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)
    (a : I → ℂ) : Set ℝ :=
  (N.imaginarySize ∘ S.infinitesimal) '' Function.support a

theorem radii_nonneg (ht : t ∈ radii S N d) : 0 ≤ t := by
  obtain ⟨i, _, rfl⟩ := ht
  obtain ⟨_, _, _, _, _, _, hh⟩ := N.spec
  obtain ⟨⟨Λ, hΛ⟩, hsize⟩ := hh (S.infinitesimal i)
  rw [Function.comp_apply, (hsize Λ hΛ).2]
  exact Real.sqrt_nonneg _

theorem identity_iff_project (h : B.Inputs N) (hd : S.IsSemiFinite N d) :
    Identity B N d t ↔ project S N t d = project S N t B.coefficients := by
  rw [identity_iff h]
  refine ⟨project_eq hd (adelicDiscreteDecomposition B N h).1, fun he => ?_⟩
  rw [← trace_project, ← trace_project S N t B.coefficients, he]

theorem identity_iff_pairs (h : B.Inputs N) (hd : S.IsSemiFinite N d) :
    Identity B N d t ↔
      ∀ V, ram ⊆ V → ∀ ν, N.imaginarySize ν = t → ∀ c, S.part d V ν c = B.atPair V ν c := by
  refine ⟨fun hi V hV ν hν c => ?_, of_pairs h hd⟩
  rw [← part_project S N d V c hν, (identity_iff_project h hd).mp hi,
    part_project S N B.coefficients V c hν, ((adelicDiscreteDecomposition B N h).2.2.1 V hV).1 ν c]

/-- Failure at a given size is detected by an individual coefficient on its fibre. -/
theorem missed_radius (h : B.Inputs N) (hd : S.IsSemiFinite N d) :
    t ∈ radii S N (d - B.coefficients) ↔ ¬ Identity B N d t := by
  rw [identity_iff_project h hd]
  constructor
  · rintro ⟨i, hi, rfl⟩ he
    apply hi
    rw [Pi.sub_apply, sub_eq_zero]
    simpa [project] using congrFun he i
  · intro hne
    by_contra hn
    apply hne
    funext i
    by_cases hi : N.imaginarySize (S.infinitesimal i) = t
    · have he : d i = B.coefficients i := by
        by_contra hne'
        exact hn ⟨i, sub_ne_zero.mpr hne', hi⟩
      simp [project, hi, he]
    · simp [project, hi]

/-- A cover by tests is needed only at sizes occupied on at least one side. -/
theorem occupied_iff (h : B.Inputs N) (hd : S.IsSemiFinite N d) :
    (∀ t ∈ radii S N d ∪ radii S N B.coefficients, Identity B N d t) ↔
      d = B.coefficients := by
  constructor
  · intro hall
    funext i
    by_contra hne
    have hn := (missed_radius h hd (t := N.imaginarySize (S.infinitesimal i))).mp
      ⟨i, sub_ne_zero.mpr hne, rfl⟩
    apply hn
    apply hall
    by_cases hi : d i = 0
    · exact Or.inr ⟨i, fun he => hne (hi.trans he.symm), rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
  · rintro rfl t _
    exact (identity_iff h).mpr rfl

theorem comparison (h : B.Inputs N) (hd : S.IsSemiFinite N d) :
    (∀ t, 0 ≤ t → Identity B N d t) ↔ B.SpectralIdentity d := by
  constructor
  · intro hall
    have he := (occupied_iff h hd).mp fun t ht => hall t
      (Or.elim ht radii_nonneg radii_nonneg)
    rw [he]
    exact fun V hV => ((adelicDiscreteDecomposition B N h).2.2.1 V hV).1
  · exact fun hp _ _ => of_pairs h hd fun V hV ν _ => hp V hV ν

end Spectrum

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} {i : Idx}
  {P : D.Principal i} [LocallyOfFiniteType (D.X i).G.X.hom] [IsAffineHom (D.X i).G.X.hom]
  {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,z} S} {N : AdelicSpectralNorms T} {d : I → ℂ}

/-- With a realization by the discrete operators, the identity on ordinary
tests gives the spherical and unit pair traces as well as the coefficients
and the summed distribution. The display at zero supplies exhaustiveness
even when both spectra vanish. -/
theorem OrdinaryCover.validate (C₀ : OrdinaryCover P B N d 0)
    (covers : ∀ t ∈ radii S N d ∪ radii S N B.coefficients, Nonempty (OrdinaryCover P B N d t))
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (hD : D.Inputs)
    (hB : B.Inputs N) (sizes : PreservesSize B N)
    (M : AdelicDiscreteModel T) (hm : M.Realizes K S N d) :
    d = B.coefficients ∧ B.SpectralIdentity d ∧ B.UnitTraceIdentity M ∧
      B.TraceIdentity M ∧ S.trace d = B.distribution := by
  have he : d = B.coefficients := by
    apply (occupied_iff hB hm.1).mp
    intro t ht
    obtain ⟨C⟩ := covers t ht
    exact C.identity hq hD hB (Or.elim ht radii_nonneg radii_nonneg) sizes
  have hw := adelicSpectralIdentity B M N d hm hB C₀.full
  have hp := hw.2.1.mpr he
  have hu := hw.2.2.1.mpr hp
  refine ⟨he, hp, hu, hw.2.2.2.1.mpr hu, ?_⟩
  rw [he, (adelicDiscreteDecomposition B N hB).2.1]

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius

#check Langlands.Stabilization.Ordinary.Spectral.FixedRadius.radii
