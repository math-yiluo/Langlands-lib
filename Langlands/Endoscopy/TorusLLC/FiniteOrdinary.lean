import Langlands.Endoscopy.TorusLLC.FiniteMatchLaws

/-! # A finite splitting criterion for the ordinary correspondence -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois NormalizedTwoCocycle GroupExtensionPushout
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hs : IsSplitTorus (baseChanged F K T).toGrp)
    {W : Type} [Group W] [TopologicalSpace W] (projW : W →ₜ* Gal(AlgebraicClosure F/F))
    {q : W →* Gal(K/F)}
    (hq : ∀ (w : W) (x : K), projW w (algebraMap K (AlgebraicClosure F) x) =
      algebraMap K (AlgebraicClosure F) (q w x))
    [FiniteDimensional F K] (s : Section q) (r : q.ker →* Kˣ)
    (hr : ∀ (w : W) (n : q.ker), r (conjugateKernel q w n) = q w • r n)

local notation "M" => cocharacterLattice (baseChanged F K T)
local notation "D" => latticeRepresentation F K T
local notation "ρ" => torusAction F (AlgebraicClosure F) T
local notation "Ω" => AlgebraicClosure F

variable [IsGalois F K] [IsAffine T.X.left]

/-- Evaluate a cocharacter on the kernel via reciprocity and take its rational norm. -/
def normProbe (a : q.ker →* Kˣ) (ν : M) : q.ker →* TorusPoints F T :=
  (GaloisPoint.norm F K T).comp ((unitPoint F K T ν).comp a)

variable [TopologicalSpace F] [IsTopologicalGroup W]
    (ho : IsOpen (q.ker : Set W))
    (ht : ∀ χ : TorusPoints F T →* ℂˣ, Continuous χ ↔ ∀ ν,
      Continuous (fun n => χ (normProbe F K T r ν n)))

include ho hq hr ht in
lemma continuous_factorDual (χ : TorusPoints F T →ₜ* ℂˣ) (φ : Points F K T →* ℂˣ)
    (hφ : ∀ x, χ x = φ (GaloisPoint.extend F K T.toGrp x)) :
    Continuous (factorDual F K T hs s r φ) := by
  let Z := factorDual F K T hs s r φ
  have hk : Continuous (fun n : q.ker => Z n) := by
    apply (continuous_iff_coord F K T hs _).mpr
    intro ν
    have e : (fun n : q.ker => coord F K T (Z n) ν) = fun n => χ (normProbe F K T r ν n) := by
      funext n
      exact (factorDual_kernel F K T hs s r hr φ n ν).trans (hφ _).symm
    rw [e]
    exact (ht χ.toMonoidHom).mp χ.continuous ν
  apply continuous_iff_continuousAt.mpr
  intro w
  let e : q.ker → W := fun n => n.val * w
  have he : _root_.Topology.IsOpenEmbedding e :=
    (Homeomorph.mulRight w).isOpenEmbedding.comp ho.isOpenEmbedding_subtypeVal
  have hc : Continuous (Z ∘ e) := by
    have h : Z ∘ e = fun n => Z n.val * Z w := by
      funext n
      change factorDual F K T hs s r φ (n.val * w) = _
      rw [factorDual_mul F K T hs projW hq s r hr, smul_kernel F K T hs projW q hq]
    rw [h]
    exact hk.mul continuous_const
  have h := he.continuousAt_iff.mp (hc.continuousAt (x := 1))
  rw [show e 1 = w from one_mul w] at h
  exact h

include ho hq hr ht in
theorem exists_ordinary (hsurj : Function.Surjective r)
    (hc : Tate.IsTateClass (coefficientRepresentation Gal(K/F) Kˣ)
      (cohomologyClass (s.cocycle r hr)))
    (hk : ∀ (z : ordinaryCocycles ρ projW) (n : q.ker), r n = 1 → z.val n = 1) :
    ∃ L : ordinaryCocycles ρ projW →* (TorusPoints F T →ₜ* ℂˣ),
      IsOrdinaryTorusLLC ρ projW L ∧ ∀ z, Matches F K T hs projW s r z (L z).toMonoidHom := by
  choose χ hχ using fun z =>
    (existsUnique_matches F K T hs projW hq s r hr hsurj hc z (hk z)).exists
  have hcont (z) : Continuous (χ z) := by
    apply (ht (χ z)).mpr
    intro ν
    have e : (fun n => χ z (normProbe F K T r ν n)) =
        fun n : q.ker => coord F K T (z.val n) ν :=
      funext fun n => (Matches.kernel F K T hs projW hq s r hr (hχ z) n ν).symm
    rw [e]
    exact (continuous_coord F K T ν).comp (z.val.continuous.comp continuous_subtype_val)
  let f : ordinaryCocycles ρ projW → (TorusPoints F T →ₜ* ℂˣ) := fun z => ⟨χ z, hcont z⟩
  let L := MonoidHom.mk' f (by
    intro z u
    exact DFunLike.ext _ _ fun x => DFunLike.congr_fun
      (Matches.mul_eq F K T hs projW s r (hχ z) (hχ u) (hχ (z * u))) x)
  refine ⟨L, ⟨?_, ?_, fun z => Matches.bounded_iff F K T hs projW hq s r hr hsurj (hχ z)⟩, hχ⟩
  · intro ψ
    obtain ⟨φ, hφ⟩ := exists_point_extension F K T ψ.toMonoidHom
    let z : ordinaryCocycles ρ projW :=
      ⟨⟨factorDual F K T hs s r φ, continuous_factorDual F K T hs projW hq s r hr ho ht ψ φ hφ⟩,
        factorDual_mul F K T hs projW hq s r hr φ⟩
    have e := (hχ z φ).mpr ⟨1, fun w => by rw [one_mul, inv_one, smul_one, mul_one]; rfl⟩
    exact ⟨z, DFunLike.ext _ _ fun x => (e x).trans (hφ x).symm⟩
  · intro z z'
    rw [← Matches.eq_iff F K T hs projW s r (hχ z) (hχ z')]
    exact ⟨fun h => MonoidHom.ext fun x => DFunLike.congr_fun h x,
      fun h => DFunLike.ext _ _ fun x => DFunLike.congr_fun h x⟩

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
