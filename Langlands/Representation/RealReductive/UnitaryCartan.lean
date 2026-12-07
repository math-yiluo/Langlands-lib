import Langlands.Shimura.Unitary.Domain
import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The diagonal compact Cartan subgroup of a product of unitary groups

For a finite type `ι`, `n : ℕ` and `p : ι → ℕ`, the group `∏_i U(p_i, n - p_i)` is the
unitary group of the product of the signature involutions on `ι → M_n(ℂ)`. This file
defines its diagonal torus in angle coordinates, the Vandermonde product, the collision
roots of a torus point and the derivative in their directions, Haar measures normalized by
one trace-form density, orbital measures, stable classes with their stable and signed
stable orbital integrals, and the compact-form measures at a torus point. It states
Shelstad's smooth extension of stable orbital integrals to the diagonal torus, Harish-Chandra's
limit formula for the derivative of a normalized orbital integral, and Shelstad's limit
formula for stable orbital integrals at a singular torus point, and does not prove them.

No bound on `p` is imposed: if `p i ≥ n`, the signature matrix of the factor `i` is the
identity, and the factor is `U(n)`, as for `p i = n`.
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Filter Topology Langlands.Shimura
  Langlands.TraceFormula Langlands.QuotientIntegration
open scoped ContDiff

noncomputable section

section Group

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The algebra `ι → M_n(ℂ)`. -/
abbrev ProductMatrices : Type _ := ι → Matrix (Fin n) (Fin n) ℂ

/-- The factorwise signature adjoint `X_i ↦ J_{p_i} X_i^* J_{p_i}`. -/
def productUnitaryInvolution (p : ι → ℕ) : AlgebraInvolution ℝ (ProductMatrices ι n) :=
  AlgebraInvolution.pi fun i => signatureAdjoint n (p i)

/-- The group `∏_i U(p_i, n - p_i)`, as the unitary group of
`productUnitaryInvolution ι n p`. -/
abbrev productUnitaryGroup (p : ι → ℕ) : Subgroup (ProductMatrices ι n)ˣ :=
  (productUnitaryInvolution ι n p).unitary

variable (p : ι → ℕ)

instance productUnitaryGroup.instMeasurableSpace :
    MeasurableSpace (productUnitaryGroup ι n p) := borel _

instance productUnitaryGroup.instBorelSpace : BorelSpace (productUnitaryGroup ι n p) := ⟨rfl⟩

/-- The matrices of a point of the group. -/
def unitaryMatrices (g : productUnitaryGroup ι n p) : ProductMatrices ι n :=
  ((g : (ProductMatrices ι n)ˣ) : ProductMatrices ι n)

/-- Test functions: compactly supported, and the restriction of a smooth function of the
matrix entries. -/
def IsTestFunction (f : productUnitaryGroup ι n p → ℂ) : Prop :=
  HasCompactSupport f ∧ ∃ F : (ι → Fin n → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ F ∧
    ∀ g, f g = F fun i a b => unitaryMatrices ι n p g i a b

/-- Regular points: every factor has `n` distinct eigenvalues. -/
def IsRegularPoint (γ : productUnitaryGroup ι n p) : Prop :=
  ∀ i, (unitaryMatrices ι n p γ i).charpoly.roots.Nodup

/-- Elliptic points: every eigenvalue of every factor has absolute value one. -/
def IsEllipticPoint (γ : productUnitaryGroup ι n p) : Prop :=
  ∀ i, ∀ z ∈ (unitaryMatrices ι n p γ i).charpoly.roots, ‖z‖ = 1

/-- Stable conjugacy: conjugacy in `∏_i GL_n(ℂ)`. -/
def IsStablyConjugate (γ δ : productUnitaryGroup ι n p) : Prop :=
  IsConj (γ : (ProductMatrices ι n)ˣ) (δ : (ProductMatrices ι n)ˣ)

end Group

section Torus

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- Angle coordinates on the diagonal torus. -/
abbrev TorusAngles : Type _ := ι × Fin n → ℝ

/-- The point `e^{iθ}` of the circle. -/
def circlePoint (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem circlePoint_add (x y : ℝ) : circlePoint (x + y) = circlePoint x * circlePoint y := by
  simp only [circlePoint, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem circlePoint_zero : circlePoint 0 = 1 := by simp [circlePoint]

theorem star_circlePoint (x : ℝ) : star (circlePoint x) = circlePoint (-x) := by
  simp only [circlePoint, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

/-- The diagonal matrices `diag(e^{iθ(i,1)}, …, e^{iθ(i,n)})`. -/
def angleMatrices (θ : TorusAngles ι n) : ProductMatrices ι n :=
  fun i => Matrix.diagonal fun k => circlePoint (θ (i, k))

omit [Fintype ι] [DecidableEq ι] in
theorem angleMatrices_add (θ θ' : TorusAngles ι n) :
    angleMatrices ι n (θ + θ') = angleMatrices ι n θ * angleMatrices ι n θ' := by
  funext i
  simp only [angleMatrices, Pi.mul_apply, Matrix.diagonal_mul_diagonal, Pi.add_apply,
    circlePoint_add]

omit [Fintype ι] [DecidableEq ι] in
theorem angleMatrices_zero : angleMatrices ι n 0 = 1 := by
  funext i
  simp only [angleMatrices, Pi.zero_apply, circlePoint_zero, Pi.one_apply]
  exact Matrix.diagonal_one

/-- The diagonal unit with angles `θ`. -/
def angleUnit (θ : TorusAngles ι n) : (ProductMatrices ι n)ˣ where
  val := angleMatrices ι n θ
  inv := angleMatrices ι n (-θ)
  val_inv := by rw [← angleMatrices_add, add_neg_cancel, angleMatrices_zero]
  inv_val := by rw [← angleMatrices_add, neg_add_cancel, angleMatrices_zero]

variable (p : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
theorem angleUnit_mem (θ : TorusAngles ι n) : angleUnit ι n θ ∈ productUnitaryGroup ι n p := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext i
  ext a b
  change (angleMatrices ι n θ i * signatureAdjoint n (p i) (angleMatrices ι n θ i)) a b =
    (1 : Matrix (Fin n) (Fin n) ℂ) a b
  rw [Matrix.mul_apply]
  simp only [ComplexMatrix.signatureAdjoint_entry, angleMatrices, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      simp only [ite_true, Matrix.one_apply_eq, star_circlePoint]
      have h := (circlePoint_add (θ (i, a)) (-θ (i, a))).symm
      rw [add_neg_cancel, circlePoint_zero] at h
      split_ifs <;> linear_combination h
    · simp [Matrix.one_apply_ne hab, Ne.symm hab]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The torus point with angles `θ`. -/
def torusPoint (θ : TorusAngles ι n) : productUnitaryGroup ι n p :=
  ⟨angleUnit ι n θ, angleUnit_mem ι n p θ⟩

/-- The angle parametrization of the diagonal torus, as a homomorphism. -/
def torusPointHom : Multiplicative (TorusAngles ι n) →* productUnitaryGroup ι n p where
  toFun θ := torusPoint ι n p θ.toAdd
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact angleMatrices_zero ι n
  map_mul' θ θ' := by
    apply Subtype.ext
    apply Units.ext
    exact angleMatrices_add ι n θ.toAdd θ'.toAdd

/-- The diagonal torus `T`. -/
def diagonalTorus : Subgroup (productUnitaryGroup ι n p) := (torusPointHom ι n p).range

/-- The Vandermonde product `V(θ) = ∏_i ∏_{k<l} (e^{iθ(i,k)} - e^{iθ(i,l)})`. -/
def vandermonde (θ : TorusAngles ι n) : ℂ :=
  ∏ i : ι, ∏ k : Fin n, ∏ l : Fin n,
    if k < l then circlePoint (θ (i, k)) - circlePoint (θ (i, l)) else 1

/-- The collision roots `(i, k, l)`, `k < l`, of the torus point with angles `θ`. -/
def collisionRoots (θ : TorusAngles ι n) : Finset (ι × Fin n × Fin n) :=
  Finset.univ.filter fun r =>
    r.2.1 < r.2.2 ∧ circlePoint (θ (r.1, r.2.1)) = circlePoint (θ (r.1, r.2.2))

/-- The direction `e_{ik} - e_{il}` of a root. -/
def rootDirection (r : ι × Fin n × Fin n) : TorusAngles ι n :=
  Pi.single (r.1, r.2.1) 1 - Pi.single (r.1, r.2.2) 1

/-- `∂(ϖ_z) F (θ)`: the derivative of `F` at `θ` in the directions of the collision roots of
`z = torusPoint θ₀`. -/
def collisionDerivative (θ₀ : TorusAngles ι n) (F : TorusAngles ι n → ℂ)
    (θ : TorusAngles ι n) : ℂ :=
  iteratedFDeriv ℝ (collisionRoots ι n θ₀).card F θ
    fun j => rootDirection ι n ((collisionRoots ι n θ₀).equivFin.symm j)

/-- `q(G_z)` for a torus point: the collisions `(i, k, l)` with `k < p_i ≤ l`. -/
def noncompactCollisionCount (θ : TorusAngles ι n) : ℕ :=
  (Finset.univ.filter fun r : ι × Fin n × Fin n =>
    r.2.1.val < p r.1 ∧ p r.1 ≤ r.2.2.val ∧
      circlePoint (θ (r.1, r.2.1)) = circlePoint (θ (r.1, r.2.2))).card

/-- The stabilizer `W_ℂ(z)` of `z = torusPoint θ₀` in `∏_i S_n`. -/
def complexStabilizer (θ₀ : TorusAngles ι n) : Finset (ι → Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun w => ∀ i k, circlePoint (θ₀ (i, w i k)) = circlePoint (θ₀ (i, k))

/-- The stabilizer `W(G_z, T)`: the elements of `W_ℂ(z)` preserving the signature blocks. -/
def realStabilizer (θ₀ : TorusAngles ι n) : Finset (ι → Equiv.Perm (Fin n)) :=
  (complexStabilizer ι n θ₀).filter fun w => ∀ i k, ((w i k).val < p i ↔ k.val < p i)

/-- The ratio `|W(G_z, T)| / |W_ℂ(z)|`. -/
def weylRatio (θ₀ : TorusAngles ι n) : ℝ :=
  ((realStabilizer ι n p θ₀).card : ℝ) / (complexStabilizer ι n θ₀).card

/-- The Lie algebra of the diagonal torus: the diagonal matrices with imaginary entries. -/
def torusLie : Submodule ℝ (ProductMatrices ι n) :=
  Submodule.span ℝ (Set.range fun r : ι × Fin n =>
    (Pi.single r.1 (Matrix.diagonal (Pi.single r.2 Complex.I)) : ProductMatrices ι n))

end Torus

section Measures

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℕ)

/-- Haar density at the identity for the trace form `B(X, Y) = ∑_i Re tr(X_i Y_i)`: the
measure of the exponential of a coordinate box of side `2ε` in any real basis of `V`, divided
by the coordinate volume of the box, tends to `c` times the `B`-density of the basis. -/
def HasTraceDensity {H : Type*} [MeasurableSpace H] (μH : Measure H)
    (matrices : H → ProductMatrices ι n) (V : Submodule ℝ (ProductMatrices ι n)) (c : ℝ) :
    Prop :=
  ∀ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
    Tendsto (fun ε : ℝ =>
      (μH (matrices ⁻¹' ((fun X : V => NormedSpace.exp (X : ProductMatrices ι n)) ''
        {X | ∀ i, |b.repr X i| < ε}))).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(Matrix.of fun i j =>
        ∑ τ : ι, (Matrix.trace ((b i : ProductMatrices ι n) τ *
          (b j : ProductMatrices ι n) τ)).re).det|))

/-- The Lie algebra `{X | σ_p(X) = -X, Xδ = δX}` of the centralizer of `δ`. -/
def centralizerLie (δ : ProductMatrices ι n) : Submodule ℝ (ProductMatrices ι n) :=
  LinearMap.ker (LinearMap.id + (productUnitaryInvolution ι n p).linear) ⊓
    (Subalgebra.centralizer ℝ {δ}).toSubmodule

/-- The centralizer of a point. -/
abbrev pointCentralizer (δ : productUnitaryGroup ι n p) :
    Subgroup (productUnitaryGroup ι n p) :=
  twistedCentralizer (MonoidHom.id _) δ

instance (δ : productUnitaryGroup ι n p) : MeasurableSpace (pointCentralizer ι n p δ) := borel _

instance (δ : productUnitaryGroup ι n p) : BorelSpace (pointCentralizer ι n p δ) := ⟨rfl⟩

instance (δ : productUnitaryGroup ι n p) :
    MeasurableSpace (LeftQuotient (pointCentralizer ι n p δ)) := borel _

instance (δ : productUnitaryGroup ι n p) :
    BorelSpace (LeftQuotient (pointCentralizer ι n p δ)) := ⟨rfl⟩

/-- The measures of an orbit: a Haar measure on the centralizer of `δ` with trace density
`c`, and the compatible measure on the space of left cosets. -/
structure OrbitMeasures (μG : Measure (productUnitaryGroup ι n p))
    (δ : productUnitaryGroup ι n p) (c : ℝ) where
  /-- The Haar measure on the centralizer. -/
  centralizer : Measure (pointCentralizer ι n p δ)
  [haar : IsHaarMeasure centralizer]
  [rightInvariant : IsMulRightInvariant centralizer]
  density : HasTraceDensity ι n centralizer (fun h => unitaryMatrices ι n p h.1)
    (centralizerLie ι n p (unitaryMatrices ι n p δ)) c
  /-- The measure on the space of left cosets of the centralizer. -/
  quotient : Measure (LeftQuotient (pointCentralizer ι n p δ))
  compatible : IsCompatible (pointCentralizer ι n p δ) μG centralizer quotient

/-- A complete set of representatives of the conjugacy classes in the stable class of `γ`,
with orbit measures of density `c`. -/
structure StableClassMeasures (μG : Measure (productUnitaryGroup ι n p))
    (γ : productUnitaryGroup ι n p) (c : ℝ) where
  /-- The number of conjugacy classes. -/
  size : ℕ
  /-- The representatives. -/
  representatives : Fin size → productUnitaryGroup ι n p
  stablyConjugate (j : Fin size) : IsStablyConjugate ι n p γ (representatives j)
  distinct : Pairwise fun j k => ¬ IsConj (representatives j) (representatives k)
  exhaustive (δ : productUnitaryGroup ι n p) : IsStablyConjugate ι n p γ δ →
    ∃ j, IsConj (representatives j) δ
  /-- The orbit measures. -/
  orbit (j : Fin size) : OrbitMeasures ι n p μG (representatives j) c

variable {ι n p} in
/-- The stable orbital integral `SO_γ(f) = ∑_j O_{δ_j}(f)`. -/
def StableClassMeasures.stableOrbitalIntegral {μG : Measure (productUnitaryGroup ι n p)}
    {γ : productUnitaryGroup ι n p} {c : ℝ} (M : StableClassMeasures ι n p μG γ c)
    (f : productUnitaryGroup ι n p → ℂ) : ℂ :=
  ∑ j, orbitalIntegral (M.representatives j) (M.orbit j).quotient f

/-- A complete set of torus representatives of the conjugacy classes in the stable class of
the torus point with angles `θ₀`, with orbit measures of density `c`. -/
structure TorusStableClassMeasures (μG : Measure (productUnitaryGroup ι n p))
    (θ₀ : TorusAngles ι n) (c : ℝ) where
  /-- The number of conjugacy classes. -/
  size : ℕ
  /-- The angles of the representatives. -/
  angles : Fin size → TorusAngles ι n
  stablyConjugate (j : Fin size) :
    IsStablyConjugate ι n p (torusPoint ι n p θ₀) (torusPoint ι n p (angles j))
  distinct : Pairwise fun j k =>
    ¬ IsConj (torusPoint ι n p (angles j)) (torusPoint ι n p (angles k))
  exhaustive (δ : productUnitaryGroup ι n p) :
    IsStablyConjugate ι n p (torusPoint ι n p θ₀) δ →
      ∃ j, IsConj (torusPoint ι n p (angles j)) δ
  /-- The orbit measures. -/
  orbit (j : Fin size) : OrbitMeasures ι n p μG (torusPoint ι n p (angles j)) c

variable {ι n p} in
/-- Shelstad's signed stable orbital integral `∑_j (-1)^{q(G_{δ_j})} O_{δ_j}(f)`. -/
def TorusStableClassMeasures.signedStableOrbitalIntegral
    {μG : Measure (productUnitaryGroup ι n p)} {θ₀ : TorusAngles ι n} {c : ℝ}
    (M : TorusStableClassMeasures ι n p μG θ₀ c) (f : productUnitaryGroup ι n p → ℂ) : ℂ :=
  ∑ j, (-1 : ℂ) ^ noncompactCollisionCount ι n p (M.angles j) *
    orbitalIntegral (torusPoint ι n p (M.angles j)) (M.orbit j).quotient f

instance : MeasurableSpace (diagonalTorus ι n p) := borel _

instance : BorelSpace (diagonalTorus ι n p) := ⟨rfl⟩

/-- The definite signature `p_i = n`, for which the group is the compact form
`Ḡ = ∏_i U(n)`. -/
abbrev definiteSignature : ι → ℕ := fun _ => n

/-- Haar measures of trace density `c` on `T` and on the centralizer `Ḡ_z` of
`z = torusPoint θ₀` in `Ḡ = ∏_i U(n)`. -/
structure CompactFormMeasures (θ₀ : TorusAngles ι n) (c : ℝ) where
  /-- The Haar measure on the torus. -/
  torus : Measure (diagonalTorus ι n (definiteSignature ι n))
  [torusHaar : IsHaarMeasure torus]
  torusDensity : HasTraceDensity ι n torus
    (fun t => unitaryMatrices ι n (definiteSignature ι n) t.1) (torusLie ι n) c
  /-- The Haar measure on the compact centralizer. -/
  centralizer : Measure (pointCentralizer ι n (definiteSignature ι n)
    (torusPoint ι n (definiteSignature ι n) θ₀))
  [haar : IsHaarMeasure centralizer]
  density : HasTraceDensity ι n centralizer
    (fun h => unitaryMatrices ι n (definiteSignature ι n) h.1)
    (centralizerLie ι n (definiteSignature ι n)
      (unitaryMatrices ι n (definiteSignature ι n) (torusPoint ι n (definiteSignature ι n) θ₀))) c

variable {ι n} in
/-- `vol(T \ Ḡ_z) = μ(Ḡ_z) / μ(T)`. -/
def CompactFormMeasures.volume {θ₀ : TorusAngles ι n} {c : ℝ}
    (N : CompactFormMeasures ι n θ₀ c) : ℝ :=
  (N.centralizer Set.univ).toReal / (N.torus Set.univ).toReal

end Measures

section Statements

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℕ)

/-- The stable orbital integrals vanish at the regular points that are not elliptic. -/
def HasNonEllipticStableVanishing (μG : Measure (productUnitaryGroup ι n p)) (c : ℝ)
    (f : productUnitaryGroup ι n p → ℂ) : Prop :=
  ∀ γ, IsRegularPoint ι n p γ → ¬ IsEllipticPoint ι n p γ →
    ∀ M : StableClassMeasures ι n p μG γ c, M.stableOrbitalIntegral f = 0

/-- Shelstad's smooth extension: under the non-elliptic vanishing, the stable orbital
integral on the regular part of the diagonal torus extends smoothly to the torus. -/
def UnitaryStableSmoothExtensionStatement : Prop :=
  ∀ (μG : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μG] (c : ℝ), 0 < c →
  ∀ f, IsTestFunction ι n p f → HasNonEllipticStableVanishing ι n p μG c f →
    ∃ F : TorusAngles ι n → ℂ, ContDiff ℝ ∞ F ∧
      ∀ θ, vandermonde ι n θ ≠ 0 →
        ∀ M : StableClassMeasures ι n p μG (torusPoint ι n p θ) c,
          F θ = M.stableOrbitalIntegral f

/-- Harish-Chandra's limit formula for the derivative in the collision directions of the
Vandermonde-normalized orbital integral at a torus point. -/
def UnitaryOrbitalDerivativeLimitStatement : Prop :=
  ∀ (μG : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μG] (c : ℝ), 0 < c →
  ∀ f, IsTestFunction ι n p f → ∀ (θ₀ : TorusAngles ι n)
    (Mz : OrbitMeasures ι n p μG (torusPoint ι n p θ₀) c) (N : CompactFormMeasures ι n θ₀ c),
    ∃ Φ : TorusAngles ι n → ℂ,
      (∀ θ, vandermonde ι n θ ≠ 0 → ∀ M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c,
        Φ θ = vandermonde ι n θ * orbitalIntegral (torusPoint ι n p θ) M.quotient f) ∧
      ContDiffOn ℝ ∞ Φ {θ | vandermonde ι n θ ≠ 0} ∧
      collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ ≠ 0 ∧
      Tendsto (collisionDerivative ι n θ₀ Φ) (𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀)
        (𝓝 ((-1 : ℂ) ^ noncompactCollisionCount ι n p θ₀ * (weylRatio ι n p θ₀ : ℂ) *
          collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * (N.volume : ℂ) *
          orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f))

/-- Shelstad's limit formula: under the non-elliptic vanishing, the stable orbital integral
at regular torus points tends to `vol(T \ Ḡ_z)` times the signed stable orbital integral at
the torus point `z`. -/
def UnitaryStableOrbitalLimitStatement : Prop :=
  ∀ (μG : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μG] (c : ℝ), 0 < c →
  ∀ f, IsTestFunction ι n p f → HasNonEllipticStableVanishing ι n p μG c f →
  ∀ (θ₀ : TorusAngles ι n) (Mz : TorusStableClassMeasures ι n p μG θ₀ c)
    (N : CompactFormMeasures ι n θ₀ c) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ θ, dist θ θ₀ < δ →
      vandermonde ι n θ ≠ 0 → ∀ M : StableClassMeasures ι n p μG (torusPoint ι n p θ) c,
        ‖M.stableOrbitalIntegral f - (N.volume : ℂ) * Mz.signedStableOrbitalIntegral f‖ < ε

end Statements

end

end Langlands.RealReductive
