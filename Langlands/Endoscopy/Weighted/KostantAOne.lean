import Langlands.Endoscopy.Weighted.RegularParameter
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.AOnePair
import Langlands.GroupScheme.SpecialLinearTorus

/-! # A quadratic regular parameter for the split special linear group of degree two -/

noncomputable section

universe u

open AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.Nonstandard.AOne
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.KostantAOne

variable (F : Type u) [Field F]

/-- The split group on the two-dimensional defining representation. -/
abbrev group := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)

variable {k : Type*} [Field k]

/-- The diagonal tangent with weight-one coordinate `x`. -/
def cartan (x : k) : Matrix (Fin 2) (Fin 2) k := !![x, 0; 0, -x]

/-- The companion matrix of `T² - d`. -/
def companion (d : k) : Matrix (Fin 2) (Fin 2) k := !![0, d; 1, 0]

/-- The translate by the lowering matrix of the trace-zero centralizer of the raising matrix. -/
def InSlice (Y : Matrix (Fin 2) (Fin 2) k) : Prop :=
  Y.trace = 0 ∧ Commute !![0, (1 : k); 0, 0] (Y - companion 0)

/-- Upper, then lower unipotent factor. -/
def lift (x : k) : Matrix (Fin 2) (Fin 2) k :=
  !![1, -x; 0, 1] * !![1, 0; (2 * x)⁻¹, 1]

/-- The coroot at the root value `2x` followed by the pinned reflection. -/
def correction (x : k) : Matrix (Fin 2) (Fin 2) k :=
  !![2 * x, 0; 0, (2 * x)⁻¹] * !![0, 1; -1, 0]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The trivial splitting quotient of the split group. -/
def splitQuotient : UnramifiedQuotient F Unit where
  proj := 1
  surj := fun _ => ⟨1, rfl⟩
  open_ker := by
    rw [MonoidHom.ker_one, Subgroup.coe_top]
    exact isOpen_univ
  inertia := fun _ _ => rfl

/-- The full-root Levi and trivial pinned action. -/
abbrev Parameter := RegularParameter (splitQuotient F) (1 : Unit →* based.datum.Aut) Set.univ

local notation "K" => SeparableClosure F

/-- Every geometric Cartan lift has the same square. One automorphism exchanges both
lifts, so neither one descends as a point of the split Cartan. -/
def QuadraticOrbit (b : Parameter F) : Prop :=
  b.Integral ∧
  (∀ X : ToralPoint based K, toralOrbit Set.univ X = b.val ↔
    X (1 : ℤ) ^ 2 = algebraMap F K (LocalField.uniformizer F)) ∧
  ∃ σ : Gal(K/F), ∀ X : ToralPoint based K, toralOrbit Set.univ X = b.val →
    changePoint 1 (galoisValues σ) X = -X ∧ changePoint 1 (galoisValues σ) X ≠ X

/-- The rational Lie vector is the unique slice value at the prescribed invariant
in matrix coordinates. Its extension is an actual adjoint translate of each Cartan
lift, and the displayed normalized transporter changes by the root correction. -/
def Realizes (b : Parameter F) (y : RationalLie.Space (group F)) : Prop :=
  SpecialLinear.lieMatrix y = companion (LocalField.uniformizer F) ∧
  ∀ X : ToralPoint based K, toralOrbit Set.univ X = b.val →
    let x := X (1 : ℤ)
    let Y := (GeometricLie.extend K (group F) y).val
    (∀ Z : Matrix (Fin 2) (Fin 2) K,
      InSlice Z ∧ Z.det = (cartan x).det ↔ Z = SpecialLinear.lieMatrix Y) ∧
    ∃ (H : Additive (lieKernel (group F) K)) (g : GeometricLie.Points K (group F)),
      SpecialLinear.lieMatrix H = cartan x ∧
      (SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of F K) g).val =
        lift x ∧ adjoint (group F) K g H = Y ∧
      ∀ σ : Gal(K/F), σ x = -x → (lift x).map σ = lift x * correction x

/-- A fixed regular integral orbit without a rational Cartan representative has
an explicit rational Kostant representative in the Lie algebra of `SL₂`. -/
def QuadraticDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NeZero (2 : F)],
    ∃ (b : Parameter F) (y : RationalLie.Space (group F)), QuadraticOrbit F b ∧ Realizes F b y

end Langlands.Endoscopy.Weighted.KostantAOne
