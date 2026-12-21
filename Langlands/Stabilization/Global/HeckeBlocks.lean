import Langlands.Stabilization.Global.HeckeParameter

/-! # Assembly of the standard labels of proper factors -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u
variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}

namespace HeckeParameter

/-- Project away from the single global split-centre direction *after* taking
all blocks. Each complex embedding contributes with weight one. -/
def radius (K : Type) [Field K] [NumberField K] (N : ℕ)
    (a : EmbeddingIndex K → Multiset ℂ) : ℝ := by
  letI := Fintype.ofFinite (EmbeddingIndex K)
  let d : ℝ := Fintype.card (EmbeddingIndex K)
  let mean := (∑ j, ((a j).map Complex.im).sum) / (d * N)
  exact Real.sqrt ((∑ j, ((a j).map fun z => (z.im - mean) ^ 2).sum) / d)

variable (P : HeckeParameter Z K A N)

/-- The simultaneous image of the radius and the global Satake class. -/
def Occurs (t : ℝ) (c : Z.U.CA Z.D) : Prop :=
  ∃ ψ : LinearParameters A N, P.t ψ = t ∧ P.c ψ = c

/-- The ambient standard summands detect semisimple conjugacy over Frobenius
at almost every place. For restriction of scalars use every place above it. -/
def Separates : Prop :=
  ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, ∀ x y : FrobeniusLift (Z.U.L v).toMatrixLGroup,
    (∀ w : FinitePlacesAbove K v,
      let j := P.std.index v hv w
      let f := w.val.asIdeal.inertiaDeg (𝓞 F)
      Matrix.charpoly ((x.val.val ^ f).submatrix j j) =
        Matrix.charpoly ((y.val.val ^ f).submatrix j j)) →
    Quotient.mk (frobeniusConjugacy _) x = Quotient.mk _ y

/-- The shifted infinitesimal coordinates for an arbitrary GL block sum. -/
def arch (s : FormalSum A.Class) (j : EmbeddingIndex K) : Multiset ℂ :=
  s.bind fun b =>
    (↑(exponents b.n) : Multiset ℚ).bind fun e =>
      Finset.univ.val.map fun i : Fin b.m =>
        LinearParameters.shifted (P.cuspidal b.m b.label j) i + (e : ℂ)

/-- The unramified polynomial for an arbitrary GL block sum. -/
def poly (s : FormalSum A.Class) (w : FinitePlace K) : Polynomial ℂ :=
  (s.map fun b =>
    ((exponents b.n).map fun e =>
      Matrix.charpoly (((Real.rpow (Ideal.absNorm w.asIdeal) (-(e : ℝ)) : ℝ) : ℂ) •
        (lWeil (P.finite w b.m b.label).val frobenius).val)).prod).prod

/-- The local comparison required at the ambient label. Only one representative
of the global class, and only almost all its finite places, are needed. -/
def Reads (t : ℝ) (c : Z.U.CA Z.D) (a : EmbeddingIndex K → Multiset ℂ)
    (p : FinitePlace K → Polynomial ℂ) : Prop :=
  radius K N a = t ∧ ∃ S, ∃ b : Z.U.CAAt Z.D S, classOf b = c ∧
    ∀ᶠ v in cofinite, ∀ hv : v ∉ S, ∀ w : FinitePlacesAbove K v,
      ∀ x : FrobeniusLift (Z.U.L v).toMatrixLGroup, Quotient.mk _ x = b.val.value v hv →
      let j := P.std.index v (fun h => hv (b.val.good h)) w
      Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) = p w.val

/-- Standard transfer from two complementary positive-degree factors.
The parameters are expressed after any twists in the two standard embeddings. -/
def ProductBlocks (t : ℝ) (c : Z.U.CA Z.D) (s r : FormalSum A.Class) : Prop :=
  0 < GlobalGL.degree s ∧ 0 < GlobalGL.degree r ∧ GlobalGL.degree s + GlobalGL.degree r = N ∧
  SelfDual A s ∧ SelfDual A r ∧
  P.Reads t c (fun j => P.arch s j + P.arch r j) (fun w => P.poly s w * P.poly r w)

/-- A positive GL part, its (conjugate) dual, and a residual classical part.
The last part may be empty. -/
def LeviBlocks (t : ℝ) (c : Z.U.CA Z.D) (s r : FormalSum A.Class) : Prop :=
  0 < GlobalGL.degree s ∧ 2 * GlobalGL.degree s + GlobalGL.degree r = N ∧ SelfDual A r ∧
  P.Reads t c (fun j => P.arch s j + P.arch (dual A s) j + P.arch r j)
    (fun w => P.poly s w * P.poly (dual A s) w * P.poly r w)

end HeckeParameter

/-- Assembly and strict descent for the proper product and proper Levi terms
in the preliminary comparison. -/
def HeckeBlocksStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N),
  P.Separates → ∀ t c,
    (∀ ψ : LinearParameters A N,
      P.Reads t c (P.arch ψ.val.val) (P.poly ψ.val.val) ↔ P.t ψ = t ∧ P.c ψ = c) ∧
    (∀ s r, P.ProductBlocks t c s r → degree s < N ∧ degree r < N ∧
      ∃ ψ : LinearParameters A N, ψ.val.val = s + r ∧ P.t ψ = t ∧ P.c ψ = c) ∧
    (∀ s r, P.LeviBlocks t c s r → degree s < N ∧ degree r < N ∧
      ∃ ψ : LinearParameters A N, ψ.val.val = s + dual A s + r ∧ P.t ψ = t ∧ P.c ψ = c) ∧
    (¬ P.Occurs t c → ∀ s r, ¬ P.ProductBlocks t c s r ∧ ¬ P.LeviBlocks t c s r)

end Langlands.Stabilization.Global
