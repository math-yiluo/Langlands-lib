import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Topology.LocallyConstant.Basic
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction
import Langlands.Shimura.Unitary.RealSplitting

/-! # Betti cohomology of the complex Harris CM Shimura varieties

For a Harris CM datum with signature charts `C`, a level `U` of the Library's small CM levels and
an algebraic representation `ρ` of the similitude group over a number field `K` on a finite
dimensional `K`-vector space `W`, this file defines

* the complex points `Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / U` (`cmHarrisComplexPoints`), the level-`U`
  space of the Library's tower `HarrisSignatureCharts.tower`;
* the sheaf of `K`-vector spaces `𝒲` on `Sh_U(ℂ)` attached to `W` (`cmHarrisLocalSystem`): its
  sections over an open `V` are the locally constant functions `f` on the preimage of `V` in
  `X × G(𝔸_f)` with `f(γ x, γ g k) = ρ(γ) f(x, g)` for `γ ∈ G(ℚ)` and `k ∈ U`;
* the Betti cohomology `H^i(Sh_U(ℂ), 𝒲)` (`cmHarrisBettiCohomology`), the ordinary sheaf
  cohomology of `𝒲`;
* for an embedding `K → ℂ`, the representation of the matrix-model real group `G(ℝ)` on
  `ℂ ⊗_K W` (`cmHarrisRealCoefficientRep`), the coefficient of Matsushima's formula.

Kottwitz (1992), printed p. 655, attaches to a representation of `G` on a finite dimensional
vector space over a number field `L` a local system of `L`-vector spaces on `S_K(ℂ)`;
Harris–Taylor (2001), §III.1, printed p. 92, describes `X_U(ℂ)` as a finite disjoint union of
double quotients of this form. See `HarrisTaylorCMBettiCohomology.md`.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

/-- The complex points `Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / U` of level `U`: the level space of the
Library's tower `C.tower` at the compact open subgroup of `G(𝔸_f)` underlying `U`. -/
abbrev cmHarrisComplexPoints : TopCat :=
  C.tower.obj (CompactOpenLevel.inverseOpposite U.obj)

/-- The quotient map `X × G(𝔸_f) → Sh_U(ℂ)`, `(x, g) ↦ [x, g]`. -/
def cmHarrisComplexProjection :
    C.Domain × D.rationalInvolution.FiniteAdelicPoints → cmHarrisComplexPoints D C U :=
  LevelSpace.mk (ι := D.rationalInvolution.finiteAdelicDiagonal)
    (CompactOpenLevel.inverseOpposite U.obj).subgroup

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem continuous_cmHarrisComplexProjection :
    Continuous (cmHarrisComplexProjection D C U) :=
  LevelSpace.continuous_mk _

/-- The action `γ ↦ ρ(γ)` of the rational similitudes `G(ℚ)` on `W`, through the diagonal
inclusion `G(ℚ) → G(K)`. -/
def cmHarrisRationalAction : D.rationalInvolution.similitudes →* (W ≃ₗ[K] W) :=
  ρ.rationalAction.comp (D.rationalInvolution.diagonalPoints K)

/-- The sections over a set `V ⊆ Sh_U(ℂ)` of the sheaf attached to `W`: the locally constant
functions `f` on the preimage of `V` in `X × G(𝔸_f)` with `f(γ x, γ g k) = ρ(γ) f(x, g)` for all
`γ ∈ G(ℚ)` and `k ∈ U` such that both points lie in the preimage. -/
def cmHarrisLocalSections (V : Set (cmHarrisComplexPoints D C U)) :
    Submodule K (cmHarrisComplexProjection D C U ⁻¹' V → W) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (p q : cmHarrisComplexProjection D C U ⁻¹' V) (γ : D.rationalInvolution.similitudes)
      (k : D.rationalInvolution.FiniteAdelicPoints),
      k ∈ (CompactOpenLevel.inverseOpposite U.obj).subgroup →
      (q : C.Domain × D.rationalInvolution.FiniteAdelicPoints).1 =
        γ • (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints).1 →
      (q : C.Domain × D.rationalInvolution.FiniteAdelicPoints).2 =
        D.rationalInvolution.finiteAdelicDiagonal γ *
          (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints).2 * k →
      f q = cmHarrisRationalAction D ρ γ (f p)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun p q γ k hk h₁ h₂ => by
    simp [hf.2 p q γ k hk h₁ h₂, hg.2 p q γ k hk h₁ h₂]⟩
  smul_mem' c f hf := ⟨hf.1.comp (c • ·), fun p q γ k hk h₁ h₂ => by
    simp [hf.2 p q γ k hk h₁ h₂]⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
theorem mem_cmHarrisLocalSections {V : Set (cmHarrisComplexPoints D C U)}
    (f : cmHarrisComplexProjection D C U ⁻¹' V → W) :
    f ∈ cmHarrisLocalSections D C ρ U V ↔ IsLocallyConstant f ∧
      ∀ (p q : cmHarrisComplexProjection D C U ⁻¹' V) (γ : D.rationalInvolution.similitudes)
        (k : D.rationalInvolution.FiniteAdelicPoints),
        k ∈ (CompactOpenLevel.inverseOpposite U.obj).subgroup →
        (q : C.Domain × D.rationalInvolution.FiniteAdelicPoints).1 =
          γ • (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints).1 →
        (q : C.Domain × D.rationalInvolution.FiniteAdelicPoints).2 =
          D.rationalInvolution.finiteAdelicDiagonal γ *
            (p : C.Domain × D.rationalInvolution.FiniteAdelicPoints).2 * k →
        f q = cmHarrisRationalAction D ρ γ (f p) :=
  Iff.rfl

/-- Restriction of sections from `V` to a subset `V' ⊆ V`. -/
def cmHarrisLocalSectionsRestrict {V V' : Set (cmHarrisComplexPoints D C U)} (h : V' ⊆ V) :
    cmHarrisLocalSections D C ρ U V →ₗ[K] cmHarrisLocalSections D C ρ U V' where
  toFun f := ⟨fun p => (f : cmHarrisComplexProjection D C U ⁻¹' V → W)
      (Set.inclusion (Set.preimage_mono h) p),
    f.2.1.comp_continuous (continuous_inclusion _),
    fun _ _ γ k hk h₁ h₂ => f.2.2 _ _ γ k hk h₁ h₂⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The presheaf of `K`-vector spaces `V ↦ cmHarrisLocalSections V` on the open sets of
`Sh_U(ℂ)`. -/
def cmHarrisLocalSystemPresheaf :
    (Opens (cmHarrisComplexPoints D C U))ᵒᵖ ⥤ ModuleCat.{0} K where
  obj V := ModuleCat.of K (cmHarrisLocalSections D C ρ U (V.unop : Set _))
  map i := ModuleCat.ofHom (cmHarrisLocalSectionsRestrict D C ρ U i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf `𝒲` of `K`-vector spaces on `Sh_U(ℂ)` attached to `W`: the sheafification of
`cmHarrisLocalSystemPresheaf`. -/
def cmHarrisLocalSystem : TopCat.Sheaf (ModuleCat.{0} K) (cmHarrisComplexPoints D C U) :=
  (presheafToSheaf (Opens.grothendieckTopology (cmHarrisComplexPoints D C U))
    (ModuleCat.{0} K)).obj (cmHarrisLocalSystemPresheaf D C ρ U)

/-- The Betti cohomology `H^i(Sh_U(ℂ), 𝒲)`, the `i`-th sheaf cohomology of
`cmHarrisLocalSystem`, as a `K`-vector space. -/
def cmHarrisBettiCohomology (i : ℕ) : ModuleCat.{0} K :=
  (Langlands.Cohomology.TopologicalDerivedSections.ordinaryCohomology
    (cmHarrisComplexPoints D C U) K i).obj (cmHarrisLocalSystem D C ρ U)

open scoped Classical in
/-- For an embedding `K → ℂ` (the `K`-algebra structure of `ℂ`), the homomorphism from the
matrix-model real group `G(ℝ)` of the charts (the similitudes of
`harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished`, the target of `realSimilitudesEquiv`)
to the complex points of `G_K = G ×_ℚ K`: inverse of `realSimilitudesEquiv`, then
`G(ℝ) → G(ℂ)`, then the identification `G(ℂ) = G_K(ℂ)` of the iterated scalar extension. -/
def cmHarrisRealCoefficientMap [Algebra K ℂ] :
    (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).similitudes →*
      (D.rationalInvolution.baseChange K).Points ℂ :=
  (AlgebraInvolution.baseChangeTowerSimilitudes K ℂ D.rationalInvolution).toMonoidHom.comp
    ((D.rationalInvolution.pointsMap (Complex.ofRealAm.restrictScalars ℚ)).comp
      (C.realSimilitudesEquiv D.totallyRealBasis).symm.toMonoidHom)

open scoped Classical in
/-- For an embedding `K → ℂ`, the representation of the matrix-model real group `G(ℝ)` (the
similitudes of `harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished`) on `ℂ ⊗_K W` obtained
from `ρ` through `cmHarrisRealCoefficientMap`. -/
def cmHarrisRealCoefficientRep [Algebra K ℂ] :
    Representation ℂ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).similitudes
      (ℂ ⊗[K] W) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((ρ.act ℂ).comp (cmHarrisRealCoefficientMap D C))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
