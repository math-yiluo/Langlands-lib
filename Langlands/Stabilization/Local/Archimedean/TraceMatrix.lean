import Langlands.Stabilization.Local.Archimedean.TraceEstimates
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Change of basis and transfer in spectral expansions, IX.8.5 (3)–(6) -/
noncomputable section
open MeasureTheory
namespace Langlands.Stabilization.Local.Archimedean

/-- Measured spectral spaces with test characters. The indices include the
choice of affine space and may include a finite outer summation. -/
structure TraceSpaces (F : Type) where
  I : Type
  X : I → Type
  [norm : ∀ i, NormedAddCommGroup (X i)]
  [space : ∀ i, NormedSpace ℝ (X i)]
  [meas : ∀ i, MeasurableSpace (X i)]
  μ : ∀ i, Measure (X i)
  χ : F → ∀ i, X i → ℂ

attribute [instance] TraceSpaces.norm TraceSpaces.space TraceSpaces.meas
namespace TraceSpaces
variable {F : Type} (S : TraceSpaces F)

abbrev Coeff := ∀ i, S.X i → ℂ

def Represents (u : S.Coeff) (J : F → ℂ) : Prop := ∀ f,
  (∀ i, Integrable (fun x => u i x * S.χ f i x) (S.μ i)) ∧
  HasSum (fun i => ∫ x, u i x * S.χ f i x ∂S.μ i) (J f)

def FiniteSupport : Prop := ∀ f, {i | S.χ f i ≠ 0}.Finite

/-- Each edge is one term in the expansion of a source character into
target characters. Both rows and columns are finite. -/
structure Matrix (U : TraceSpaces F) where
  E : Type
  src : E → S.I
  dst : E → U.I
  [rows : ∀ i, Finite (src ⁻¹' {i})]
  [cols : ∀ j, Finite (dst ⁻¹' {j})]
  c : E → ℂ
  move : ∀ i (e : src ⁻¹' {i}), S.X i ≃ᵐ U.X (dst e.val)
  preserve : ∀ i e, MeasurePreserving (move i e) (S.μ i) (U.μ (dst e.val))
  affine : ∀ i e, ∃ (g : U.X (dst e.val) ≃ₗᵢ[ℝ] S.X i) (b : S.X i),
    ∀ y, (move i e).symm y = g y + b
  character : ∀ f i x, S.χ f i x = ∑' e : src ⁻¹' {i},
    c e.val * U.χ f (dst e.val) (move i e x)

attribute [instance] Matrix.rows Matrix.cols
namespace Matrix
variable {S} {U : TraceSpaces F} (M : S.Matrix U)

def term (u : S.Coeff) (i : S.I) (e : M.src ⁻¹' {i}) : U.X (M.dst e.val) → ℂ :=
  fun y => M.c e.val * u i ((M.move i e).symm y)

def edge (u : S.Coeff) (e : M.E) := M.term u (M.src e) ⟨e, rfl⟩

def column (u : S.Coeff) (j : U.I) (e : M.dst ⁻¹' {j}) : U.X j → ℂ :=
  (show M.dst e.val = j from e.property) ▸ M.edge u e.val

def push (u : S.Coeff) (j : U.I) : U.X j → ℂ := fun y =>
  ∑' e : M.dst ⁻¹' {j}, M.column u j e y

def Products (u : S.Coeff) : Prop := ∀ f e,
  Integrable (fun y => M.edge u e y * U.χ f (M.dst e) y) (U.μ (M.dst e))

end Matrix
end TraceSpaces

def TraceMatrixStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} →
  ∀ {F T : Type} (P : TraceControl T) {S U : TraceSpaces F} (M : S.Matrix U),
    U.FiniteSupport → ∀ (u : T → S.Coeff) (J : T → F → ℂ),
    (∀ i, P.Rapid (fun a => u a i)) → (∀ a, M.Products (u a)) →
    (∀ a, S.Represents (u a) (J a)) →
    (∀ j, P.Rapid (fun a => M.push (u a) j)) ∧
    (∀ a, U.Represents (M.push (u a)) (J a))

end Langlands.Stabilization.Local.Archimedean
