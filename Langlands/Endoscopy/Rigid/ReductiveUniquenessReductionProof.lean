import Langlands.Endoscopy.Rigid.FundamentalTorusStatement
import Langlands.Endoscopy.Rigid.PairingKernelProof
import Langlands.Endoscopy.Rigid.YbarPlusTorNormProof
import Langlands.Endoscopy.LocalDuality.TorusRestriction

/-! # Kaletha §4.2, Step 3, from Corollary 3.7(2)

`reductiveIsomorphismUniquenessReduction` proves `ReductiveIsomorphismUniquenessReductionStatement`:
the surjectivity of `H¹(u → W, Z_S → S) → H¹(u → W, Z → G)` for some object `[Z_S → S]` of `𝒯`
mapping to `[Z → G]` makes a family `Ȳ_{+,tor}(Z → G) → H¹_ab(u → W, Z → G)` with the
properties of `IsKalethaReductiveFamily` unique. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

namespace ReductiveUniquenessReduction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- For a morphism `f̄ : S̄ → Ḡ` from an object `[Z_S → S]` of `𝒯` to an object `[Z → G]` of
`𝓡`, every element `y` of `Ȳ_{+,tor}(Z_S → S)` has a representative `ȳ ∈ X_*(S̄)` whose image
in `π₁(Ḡ)` lies in `Ȳ_{+,tor}(Z → G)`: take `ȳ` killed by the norm of a level that splits `S̄`
and acts trivially on `π₁(Ḡ)` (Fact 4.1, `ybarPlusTorNorm`); the map `X_*(S̄) → π₁(Ḡ)` is
Galois equivariant, so the image of `ȳ` is killed by the same norm. -/
theorem exists_image (T : TorusObject F) (hT : T.IsValid K) (X : ReductiveObject F)
    (hX : X.IsValid K) (fbar : T.Sbar.toGrp ⟶ X.Gbar) (y : YbarPlusTor (K := K) T.q) :
    ∃ (ybar : Ylat F K T.Sbar) (y' : YbarPlusTorRed hX), YbarPlus.mk T.q ybar = y.val ∧
      Submodule.Quotient.mk (fundamentalGroupMap F K T.Sbar.toGrp X.Gbar
        hT.isTorus_bar.isConnectedReductive_of_fieldSplitting hX.reductive_bar fbar
        (LocalDuality.torusToFundamental F K T.Sbar hT.isTorus_bar ybar)) = y'.val := by
  have : IsGalois F K := IsSepClosure.isGalois
  obtain ⟨i₁, hi₁⟩ := PairingKernel.exists_trivial_level hX
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level (K := K) hT.isTorus_bar
  let i : Level F K := i₁.sup ⟨N, 1⟩
  obtain ⟨ybar, hy, hnorm⟩ :=
    (ybarPlusTorNorm F K T hT i (fun σ hσ m => hN σ hσ.2 m)).1 y
  let φ := LocalDuality.torusFundamentalMap F K T.Sbar hT.isTorus_bar X.Gbar hX.reductive_bar fbar
  have hφ : ∀ σ x, φ (LocalDuality.torusAction F K T.Sbar σ x) =
      fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ (φ x) :=
    fun σ x => LinearMap.congr_fun (φ.isIntertwining' σ) x
  have hm : IsNormZero hX (φ ybar) := by
    refine ⟨i, fun σ hσ m => hi₁ σ hσ.1 m, ?_⟩
    simp only [← hφ]
    rw [← map_sum, hnorm, map_zero]
  exact ⟨ybar, ⟨Submodule.Quotient.mk (φ ybar), Submodule.subset_span ⟨_, hm, rfl⟩⟩, hy, rfl⟩

end ReductiveUniquenessReduction

open ReductiveUniquenessReduction in
/-- **Kaletha 2016, §4.2, Step 3**, from Corollary 3.7(2). Given `y ∈ Ȳ_{+,tor}(Z → G)`, write
`ι(y)` as the image of a class `x` of `H¹(u → W, Z_S → S)` and let `y_S = ι_T⁻¹(x)`. A
representative of `y_S` gives `y' ∈ Ȳ_{+,tor}(Z → G)` (`exists_image`), and the extension
property of both families gives `ι(y') = [x] = ι'(y')`. Injectivity of `ι` gives `y = y'`. -/
theorem reductiveIsomorphismUniquenessReduction :
    ReductiveIsomorphismUniquenessReductionStatement.{u} := by
  intro hS F K _ _ _ _ inv hinv W hW iotaT _ iota iota' hiota hiota' X hX y
  obtain ⟨T, hT, f, fbar, g, hz, hq, -, -, hsurj⟩ := hS F K inv hinv W hW X hX
  obtain ⟨c, hc⟩ := Quot.exists_rep (iota X hX y)
  obtain ⟨xS, rfl⟩ := hsurj c
  obtain ⟨ybar, y', hy, hy'⟩ := exists_image T hT X hX fbar ((iotaT T hT).symm xS)
  have h1 := hiota.extends_torus T hT X hX f fbar g hz hq _ y' ybar hy hy'
  have h2 := hiota'.extends_torus T hT X hX f fbar g hz hq _ y' ybar hy hy'
  simp only [Equiv.apply_symm_apply] at h1 h2
  have hyy : y = y' := (iota X hX).injective (hc.symm.trans h1)
  rw [hyy]
  exact h1.symm.trans h2

end Langlands.Endoscopy.Rigid
