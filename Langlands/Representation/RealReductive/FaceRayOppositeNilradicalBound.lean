import Langlands.Representation.RealReductive.ContractingFaceRayCoefficient
import Langlands.Representation.RealReductive.FaceRayBoundSubmodule
import Langlands.Representation.RealReductive.FaceRayVanishing

/-! # Vanishing of neutral terms under opposite-nilradical differentiation -/

noncomputable section

open Filter Polynomial
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

local instance oppositeNilradicalNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance oppositeNilradicalNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- Every neutral term at the identity right compact factor vanishes
after differentiation of the source vector in the opposite nilradical. -/
def FaceRayOppositeNilradicalBoundStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    let V := harishChandraSpace R π.toFrechet
    let f (x y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
    ∀ (E : ∀ x y, CompatibleFaceExpansion h (f x y)) (x y : V)
      (X : R.lieAlgebra), (X : 𝔸) ∈ P.oppositeNilradical →
      let I := Set.range fun p : R.maximalCompact × P.zeroLeviSubgroup => (p.1, p.2, 1)
      (E x (harishChandraRealDerivative R π.toFrechet X y)).face.HasNeutralPolynomialBound I 0 ∅

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
theorem faceRayOppositeNilradicalBound : FaceRayOppositeNilradicalBoundStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π hu ha V f E x y X hX I
  obtain ⟨W, hW, _, _⟩ := faceRayBoundSubmodule hmin hH₀ π hu ha x (E x) 0 ∅ Set.finite_empty
  let D : R.lieAlgebra →ₗ[ℝ] V :=
    { toFun := fun Z => harishChandraRealDerivative R π.toFrechet Z y
      map_add' := fun Z Z' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c Z => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let K := (W.restrictScalars ℝ).comap D
  let incl := R.lieAlgebra.toSubmodule.subtype
  have hsub : P.oppositeNilradical ≤ K.map incl := by
    apply iSup_le
    intro α
    apply iSup_le
    intro hα A hA
    let Z : R.lieAlgebra := ⟨A, (P.mem_rootSpace.mp hA).1⟩
    refine ⟨Z, (hW (D Z)).mpr ?_, rfl⟩
    let C := E x (D Z)
    have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hβ => hβ.2
    let B := C.face.neutralExponents P.regularElement
    apply (C.face.hasNeutralPolynomialBound_iff_separatedRays C.faceNonpos I 0 ∅
      (C.finite_neutralExponents hreg)).mpr
    rintro H hH hsep ν hν _ ⟨⟨k₁, m⟩, rfl⟩
    have hB : C.face.neutralExponents H = B :=
      C.face.neutralExponents_eq_of_nonpos C.faceNonpos hH hreg
    have hpos : 0 < -α H := by
      simpa only [LinearMap.neg_apply] using
        hH (-α) ⟨P.isRoot_neg hα.1, by simpa only [LinearMap.neg_apply] using neg_pos.mpr hα.2⟩
    have hbr : ⁅P.splitLieMap H, Z⁆ = -(-α H) • Z := by
      apply Subtype.ext
      change (H : 𝔸) * A - A * (H : 𝔸) = -(-α H) • A
      rw [neg_neg]
      exact (P.mem_rootSpace.mp hA).2 H
    let xK := harishChandraKAction R π.toFrechet k₁⁻¹ x
    let test := harishChandraRealDerivative R π.toFrechet (R.adjoint (m : G) Z) xK
    let C' := E test y
    have ht := contractingFaceRayCoefficient (P := P) π hu xK y H hH Z (-α H) hpos hbr m
      C'.face C'.isFaceExpansion (fun ξ hξ => C'.faceNonpos ξ hξ H hH)
    have hmove (z : π.Space) : @inner ℂ π.Space _ x.val (π.action (k₁ : G) z) =
        @inner ℂ π.Space _ xK.val z :=
      Archimedean.FormalAdjointCommutant.inner_map_right π.action hu (k₁ : G) x.val z
    have he (t : ℝ) :
        normalizedFaceValue (f xK (D Z)) (1, m, 1) H t =
          normalizedFaceValue (f x (D Z)) (k₁, m, 1) H t := by
      simp only [normalizedFaceValue, f, Subgroup.coe_one, one_mul, mul_one, mul_assoc,
        map_mul, mul_apply_eq_comp, hmove]
    have hz := faceRayVanishing C.face (f x (D Z)) C.isFaceExpansion C.faceFinite H hH
      (fun ξ hξ => C.faceNonpos ξ hξ.1 H hH) (hB.symm ▸ hsep) (k₁, m, 1) (ht.congr he) ν hν
    rw [hz]
    simp
  obtain ⟨Z, hZ, heq⟩ := hsub hX
  have hZX : Z = X := Subtype.ext heq
  exact (hW (D X)).mp (hZX ▸ hZ)

end Langlands.RealReductive.CoefficientExpansion
