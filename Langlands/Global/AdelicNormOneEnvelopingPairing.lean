import Langlands.Global.AdelicNormOneDirectionalPairing
import Langlands.Algebra.EnvelopingFormalAdjoint

/-! # Formal adjunction on the norm-one rational quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped Classical CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Geometry.Manifold InfiniteAdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Algebra Langlands.Algebra.SignedCartanCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G
local notation "S" => FinitePlotSmoothRationalFunctions F G

private local instance : AddCommGroup (FinitePlotSmoothRationalFunctions F G) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The adjoint in the complexified enveloping algebra of a real Lie algebra acting by
norm-one archimedean directions gives the transpose on the norm-one quotient at any
fixed central slice, provided all paired enveloping translates are integrable. -/
def NormOneEnvelopingPairingStatement : Prop :=
  IsConnectedReductive G → ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth), IsClosedSubgroup rho →
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    let := smoothLieGroup F G hsmooth
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L]
      (j : L →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)),
    (∀ X χ, infiniteCharacterLogDifferential F G hsmooth χ (j X) = 0) →
    ∀ (a : Subgroup.center A) (f g : S),
    let p := normOnePairingSlice a.val
    let act := ComplexLieExtension.enveloping ((realFinitePlotSmoothLieAction F G hsmooth hcalc).comp j)
    (∀ u v, Integrable (fun q => p (act u f) q * star (p (act v g) q)) nu) →
    ∀ u, (∫ q, p (act u f) q * star (p g q) ∂nu) =
      ∫ q, p f q * star (p (act (envelopingFormalAdjoint u) g) q) ∂nu

set_option maxHeartbeats 1600000 in
/-- Adjunction on the real generators and all paired translates gives adjunction for
arbitrary complex enveloping elements. -/
theorem normOneEnvelopingPairing_of_generators {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (act : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L) →ₐ[ℂ] Module.End ℂ S)
    (a : A) (f g : S) :
    let p := normOnePairingSlice a
    let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
    let B (u v : U) := ∫ q, p (act u f) q * star (p (act v g) q) ∂nu
    (∀ u v, Integrable (fun q => p (act u f) q * star (p (act v g) q)) nu) →
    (∀ (X : L) u v, B (realGenerator X * u) v = -B u (realGenerator X * v)) →
    ∀ z, B z 1 = B 1 (envelopingFormalAdjoint z) := by
  intro p U B hint hAdj
  let adj := envelopingFormalAdjoint (L := L)
  have hAddLeft (u v w : U) : B (u + v) w = B u w + B v w := by
    unfold B
    rw [← integral_add (hint u w) (hint v w)]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
  have hAddRight (u v w : U) : B u (v + w) = B u v + B u w := by
    unfold B
    rw [← integral_add (hint u v) (hint u w)]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, star_add, mul_add]
  have hSmulLeft (c : ℂ) (u v : U) : B (c • u) v = c * B u v := by
    unfold B
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hSmulRight (c : ℂ) (u v : U) : B u (c • v) = star c * B u v := by
    unfold B
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul]
      ring
  let C : Subalgebra ℂ U := {
    carrier := {z | ∀ u v, B (z * u) v = B u (adj z * v)}
    add_mem' := by
      intro x y hx hy u v
      rw [add_mul, hAddLeft, hx u v, hy u v]
      dsimp only [adj]
      rw [envelopingFormalAdjoint_add (L := L) x y, add_mul, hAddRight]
    mul_mem' := by
      intro x y hx hy u v
      rw [mul_assoc, hx (y * u) v, hy u (adj x * v)]
      dsimp only [adj]
      rw [envelopingFormalAdjoint_mul (L := L) x y, mul_assoc]
    algebraMap_mem' := by
      intro c u v
      dsimp only [adj]
      rw [envelopingFormalAdjoint_algebraMap (L := L) c]
      simp only [← Algebra.smul_def, hSmulLeft, hSmulRight, star_star] }
  have hGen (X : L) : realGenerator X ∈ C := by
    intro u v
    change B (realGenerator X * u) v = B u (envelopingFormalAdjoint (realGenerator X) * v)
    rw [envelopingFormalAdjoint_realGenerator, neg_mul, ← neg_one_smul ℂ, hSmulRight,
      star_neg, star_one, neg_one_mul]
    exact hAdj X u v
  have hLe : Algebra.adjoin ℂ (Set.range (UniversalEnvelopingAlgebra.ι ℂ : ℂ ⊗[ℝ] L → U)) ≤ C := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨Z, rfl⟩
    induction Z using TensorProduct.inductionOn with
    | tmul z X =>
      rw [ι_tmul, ← realGenerator_apply]
      exact C.smul_mem (hGen X) z
    | add V W hV hW =>
      change UniversalEnvelopingAlgebra.ι ℂ (V + W) ∈ C
      rw [map_add]
      exact C.add_mem hV hW
  rw [LieCasimir.enveloping_adjoin_range] at hLe
  intro u
  have hu : u ∈ C := hLe (show u ∈ (⊤ : Subalgebra ℂ U) from trivial)
  change ∀ v w, B (u * v) w = B v (adj u * w) at hu
  simpa only [mul_one] using hu 1 1

set_option maxHeartbeats 1600000 in
theorem normOneEnvelopingPairing : NormOneEnvelopingPairingStatement (F := F) (G := G) := by
  intro hG N d rho hsmooth hcalc hρ _ _ _ _ L _ _ j hj a f g p act hint
  let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
  let B (u v : U) := ∫ q, p (act u f) q * star (p (act v g) q) ∂nu
  have hAdj (X : L) (u v : U) : B (realGenerator X * u) v = -B u (realGenerator X * v) := by
    let D := finitePlotSmoothDifferentialAction F G hsmooth (j X)
    have hAct : act (realGenerator X) = D :=
      ComplexLieExtension.enveloping_real_generator _ _
    have hdu : D (act u f) = act (realGenerator X * u) f := by
      rw [map_mul, Module.End.mul_apply, hAct]
    have hdv : D (act v g) = act (realGenerator X * v) g := by
      rw [map_mul, Module.End.mul_apply, hAct]
    have hpair := normOneDirectionalPairing hG rho hsmooth hρ (j X) (hj X)
      a (act u f) (act v g) (hint u v)
      (by simpa only [← hdu] using hint (realGenerator X * u) v)
      (by simpa only [← hdv] using hint u (realGenerator X * v))
    change (∫ q, p (D (act u f)) q * star (p (act v g) q) ∂nu) =
      -(∫ q, p (act u f) q * star (p (D (act v g)) q) ∂nu) at hpair
    simpa only [hdu, hdv] using hpair
  intro u
  have h := normOneEnvelopingPairing_of_generators act a.val f g hint hAdj u
  simpa only [map_one, Module.End.one_apply] using h

end Langlands.Global.AdelicGroupPoints
