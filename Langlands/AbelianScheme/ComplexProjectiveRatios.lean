import Langlands.AbelianScheme.ComplexExponentialStatement
import Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension
import Langlands.AlgebraicGeometry.ProjectiveSpace.ChartPointCoordinates
import Langlands.AlgebraicGeometry.ProjectiveSpace.TwistOne
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues
import Langlands.AlgebraicGeometry.PointTopology.SchemeLocalSections

/-! # Projective ratio coordinates on the complex points of an abelian scheme

A morphism `e` from an abelian scheme `X` over `Spec ℂ` to projective space `ℙᴺ` over `Spec ℂ`
gives each complex point normalized homogeneous coordinates, hence a
`ProjectiveRatioSystem` on the complex points. Its ratio coordinates are the local values of
the pulled-back sections `Xᵢ / Xⱼ`, its charts are open for the complex point topology, and the
points at which a homogeneous form vanishes are the complex points of a Zariski closed set. -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Langlands.AbelianScheme.complexPointTopology

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.ProjectiveSpace
open Langlands.AlgebraicGeometry.PointTopology Langlands.Analysis.SeveralComplex

namespace ComplexProjectiveRatios

variable {X : AbelianScheme ComplexBase}

/-- The set of complex points lying in an open subset of the underlying scheme is open for
the complex point topology. -/
theorem isOpen_pointLocus (U : X.X.left.Opens) :
    IsOpen {p : ComplexPoints X | p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U} := by
  let : TopologicalSpace (RingPoint ℂ X.X ℂ) := schemePointTopology ℂ X.X ℂ
  refine isOpen_induced_iff.mpr ⟨_, isOpen_schemePointLocus ℂ ℂ X.X U, ?_⟩
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, rationalPointEquiv_left]
  constructor
  · intro h
    exact h ⟨IsLocalRing.closedPoint ℂ, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) x _
    rwa [hx]

/-- The set of complex points lying in a closed subset of the underlying scheme is closed
for the complex point topology. -/
theorem isClosed_pointLocus {Z : Set X.X.left} (hZ : IsClosed Z) :
    IsClosed {p : ComplexPoints X | p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ Z} := by
  have h := isOpen_pointLocus (X := X) ⟨Zᶜ, hZ.isOpen_compl⟩
  rw [← isOpen_compl_iff]
  exact h

variable {N : ℕ} (e : X.X.left ⟶ ProjectiveSpace ℂ N)
  (he : e ≫ projectiveSpaceToSpec ℂ N = X.X.hom)

/-- The image in projective space of a complex point. -/
abbrev pointImage (p : ComplexPoints X) : Spec (CommRingCat.of ℂ) ⟶ ProjectiveSpace ℂ N :=
  p.toMul.left ≫ e

include he in
theorem pointImage_comp_toSpec (p : ComplexPoints X) :
    pointImage e p ≫ projectiveSpaceToSpec ℂ N = 𝟙 _ := by
  rw [Category.assoc, he]
  exact Over.w p.toMul

/-- Normalized homogeneous coordinates of the image of a complex point. -/
def coords (p : ComplexPoints X) : Fin (N + 1) → ℂ :=
  pointCoordinates N (pointImage e p) (pointImage_comp_toSpec e he p)

/-- The ratio coordinates `xᵢ / xⱼ` of the images of the complex points. -/
def ratioSystem : ProjectiveRatioSystem (ComplexPoints X) N where
  chart j := {p | coords e he p j ≠ 0}
  ratio j i p := coords e he p i / coords e he p j
  exists_mem_chart p := ⟨pointChartIndex N _ (pointImage_comp_toSpec e he p), by
    simp [coords]⟩
  ratio_self j p hp := div_self hp
  ratio_mul j l i p hj hl := by
    simp only [Set.mem_ofPred_eq] at hj hl
    field_simp
  mem_chart_of_ratio_ne_zero j l p hj h := by
    intro h0
    apply h
    simp [h0]

theorem mem_chart_iff (p : ComplexPoints X) (j : Fin (N + 1)) :
    p ∈ (ratioSystem e he).chart j ↔
      p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j := by
  rw [Scheme.Hom.mem_preimage]
  exact (mem_coordinateOpen_iff N (pointImage e p) (pointImage_comp_toSpec e he p) j).symm

theorem isOpen_chart (j : Fin (N + 1)) :
    IsOpen ((ratioSystem e he).chart j) := by
  have h := isOpen_pointLocus (X := X) (e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j)
  convert h using 1
  ext p
  exact mem_chart_iff e he p j

/-- The pulled-back ratio section `Xᵢ / Xⱼ` on the preimage of the chart `D₊(Xⱼ)`. -/
def ratioSection (j i : Fin (N + 1)) :
    Γ(X.X.left, e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j) :=
  e.app _ (projectiveSpaceCoordinateRatio ℂ N j i)

/-- **Ratio coordinates are local values.** On the chart `j`, the ratio coordinate `xᵢ / xⱼ`
is the value of the pulled-back section `Xᵢ / Xⱼ`. -/
theorem ratio_eq_complexLocalValue (p : ComplexPoints X) (j i : Fin (N + 1))
    (hp : p ∈ (ratioSystem e he).chart j) :
    (ratioSystem e he).ratio j i p =
      complexLocalValue X p (e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j)
        (ratioSection e j i) := by
  have hmem := (mem_chart_iff e he p j).mp hp
  have hj : coords e he p j ≠ 0 := hp
  unfold complexLocalValue
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  rw [PointManifold.pointEval_germ_eq_appLE]
  have hcomp : p.toMul.left.appLE (e ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j) ⊤
      (Scheme.preimage_eq_top_of_closedPoint_mem p.toMul.left hmem).ge (ratioSection e j i) =
      (pointImage e p).appLE (projectiveSpaceCoordinateOpen ℂ N j) ⊤
        ((Scheme.preimage_eq_top_of_closedPoint_mem p.toMul.left hmem).ge)
        (projectiveSpaceCoordinateRatio ℂ N j i) := by
    rw [ratioSection, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  rw [hcomp]
  have key : ∀ (q : Spec (CommRingCat.of ℂ) ⟶ ProjectiveSpace ℂ N)
      (hq : q = chartPoint N j (coordinateChartMap N (coords e he p) j hj))
      (hle : ⊤ ≤ q ⁻¹ᵁ projectiveSpaceCoordinateOpen ℂ N j),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (q.appLE (projectiveSpaceCoordinateOpen ℂ N j) ⊤ hle
          (projectiveSpaceCoordinateRatio ℂ N j i)) =
        coords e he p i / coords e he p j := by
    rintro q rfl hle
    rw [← coordinateChartMap_ratio N (coords e he p) j hj i]
    exact chartPoint_appLE_awayToSection N j _ hle _
  exact (key _ (chartPoint_coordinateChartMap N _ _ j hj).symm _).symm

/-- At a point of the chart `j`, a homogeneous form vanishes on the ratio coordinates exactly
when it lies in the homogeneous prime of the image point. -/
theorem eval_ratio_eq_zero_iff (p : ComplexPoints X) (j : Fin (N + 1))
    (hp : p ∈ (ratioSystem e he).chart j) {P : MvPolynomial (Fin (N + 1)) ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    MvPolynomial.eval (fun i => (ratioSystem e he).ratio j i p) P = 0 ↔
      P ∈ (e (p.toMul.left (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal := by
  have hj : coords e he p j ≠ 0 := hp
  have hfun : (fun i => (ratioSystem e he).ratio j i p) = (coords e he p j)⁻¹ • coords e he p := by
    funext i
    change coords e he p i / coords e he p j = _
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hfun, eval_smul_of_isHomogeneous hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hj))]
  exact (hasCoordinates_pointCoordinates N (pointImage e p) (pointImage_comp_toSpec e he p) k P
    hP).symm

/-- A homogeneous form vanishes at a complex point exactly when the image of the point avoids
the basic open of the form. -/
theorem mem_vanishing_singleton_iff (p : ComplexPoints X) {P : MvPolynomial (Fin (N + 1)) ℂ}
    {k : ℕ} (hP : P.IsHomogeneous k) :
    P ∈ (ratioSystem e he).vanishing {p} ↔
      p.toMul.left (IsLocalRing.closedPoint ℂ) ∉
        e ⁻¹ᵁ Proj.basicOpen (projectiveSpaceGrading ℂ N) P := by
  rw [Scheme.Hom.mem_preimage, ← mem_asHomogeneousIdeal_iff_not_mem_basicOpen,
    ProjectiveRatioSystem.mem_vanishing]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (ratioSystem e he).exists_mem_chart p
    exact (eval_ratio_eq_zero_iff e he p j hj hP).mp (h p rfl j hj)
  · rintro h _ rfl j hj
    exact (eval_ratio_eq_zero_iff e he _ j hj hP).mpr h

/-- **Vanishing passes to the Zariski closure.** If a homogeneous form vanishes at every point
of `S`, it vanishes at every complex point lying in the Zariski closure of the image of `S`. -/
theorem mem_vanishing_of_mem_closure {S : Set (ComplexPoints X)}
    {P : MvPolynomial (Fin (N + 1)) ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (hS : P ∈ (ratioSystem e he).vanishing S) (p : ComplexPoints X)
    (hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈
      closure ((fun q : ComplexPoints X => q.toMul.left (IsLocalRing.closedPoint ℂ)) '' S)) :
    P ∈ (ratioSystem e he).vanishing {p} := by
  rw [mem_vanishing_singleton_iff e he p hP]
  have hcl : IsClosed ((e ⁻¹ᵁ Proj.basicOpen (projectiveSpaceGrading ℂ N) P : Set X.X.left)ᶜ) :=
    (e ⁻¹ᵁ Proj.basicOpen (projectiveSpaceGrading ℂ N) P).isOpen.isClosed_compl
  refine closure_minimal ?_ hcl hp
  rintro _ ⟨q, hq, rfl⟩
  have hq' : P ∈ (ratioSystem e he).vanishing {q} := fun y hy j hj => hS y (hy ▸ hq) j hj
  exact (mem_vanishing_singleton_iff e he q hP).mp hq'

end ComplexProjectiveRatios

end Langlands.AbelianScheme
