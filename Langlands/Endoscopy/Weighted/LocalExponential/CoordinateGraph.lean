import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateSeries
import Langlands.GroupScheme.Lie.RepresentationDerivationPower
import Langlands.GroupScheme.Lie.ConjugationSemisimple
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality

/-! # Reconstructing rational points and tangent vectors from matrix series -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme GroupScheme.Lie GroupScheme.MatrixRepresentation
open Langlands.AlgebraicGeometry.PointTopology

universe u

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {n : ℕ}

private def coordinates (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] :
    rationalPoints G ≃ (coordinateAlgebra G →ₐ[K] K) :=
  (rationalPointEquiv K G.X).trans (pointCoordinates G)

private theorem coordinates_entry (g : rationalPoints G) (ρ : MatrixRepresentation G (Fin n))
    (i j : Fin n) :
    coordinates G g (ρ.coordinateMatrix i j) = (ρ.rationalMatrix g).val i j := by
  have h : rationalPointEquiv K G.X g = rationalAffinePoint g := by
    apply Over.OverMorphism.ext
    rw [rationalPointEquiv_left]
    exact (Category.id_comp _).symm
  change pointCoordinates G (rationalPointEquiv K G.X g) (ρ.coordinateMatrix i j) = _
  rw [h, rationalMatrix_eq_affineMatrix]
  exact congrArg (fun M => M i j) (coordinateMatrix_map ρ (rationalAffinePoint g))

private theorem coefficient_induction (P : coordinateAlgebra G → Prop)
    (entry : ∀ (n) (ρ : MatrixRepresentation G (Fin n)) i j, P (ρ.coordinateMatrix i j))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (k : K) a, P a → P (k • a)) (c : coordinateAlgebra G) : P c := by
  obtain ⟨n,ρ,h⟩ := exists_representation_coefficient_span G c
  refine Submodule.span_induction (p := fun a _ => P a) ?_ zero
    (fun a b _ _ => add a b) (fun k a _ => smul k a) h
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact entry n ρ i j

private theorem divided_power_entry (X : Additive (lieKernel G K))
    (ρ : MatrixRepresentation G (Fin n)) (i j : Fin n) (m : ℕ) :
    (m.factorial : K)⁻¹ * coordinateOrigin G
      (((translationDerivation G X.toMul).toLinearMap ^ m) (ρ.coordinateMatrix i j)) =
      ((m.factorial : K)⁻¹ • ρ.kernelDifferential K X ^ m) i j := by
  have h : ((coordinateMatrix ρ).map
      ((translationDerivation G X.toMul).toLinearMap ^ m)).map (coordinateOrigin G) =
      ρ.kernelDifferential K X ^ m := by
    rw [coordinateMatrix_translationDerivation_pow, Matrix.map_mul,
      coordinateMatrix_origin, mul_one, kernelDifferential_apply]
    ext a b
    exact (coordinateOrigin G).commutes _
  rw [← h]
  rfl

omit [Field K] in
theorem tendsto_entries [TopologicalSpace K] {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin n) (Fin n) K} {x : Matrix (Fin n) (Fin n) K} :
    Tendsto f l (𝓝 x) ↔ ∀ i j, Tendsto (fun m => f m i j) l (𝓝 (x i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

private theorem hasSum_entries [TopologicalSpace K]
    {f : ℕ → Matrix (Fin n) (Fin n) K} {x : Matrix (Fin n) (Fin n) K} :
    HasSum f x ↔ ∀ i j, HasSum (fun m => f m i j) (x i j) := by
  simp only [HasSum, tendsto_entries, Matrix.sum_apply]

theorem rational_ext (g h : rationalPoints G)
    (he : ∀ n (ρ : MatrixRepresentation G (Fin n)),
      (ρ.rationalMatrix g).val = (ρ.rationalMatrix h).val) : g = h := by
  apply (coordinates G).injective
  apply AlgHom.ext
  refine coefficient_induction (fun c => coordinates G g c = coordinates G h c)
    ?_ (by simp) ?_ ?_
  · intro n ρ i j
    rw [coordinates_entry, coordinates_entry, he]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro k a ha
    rw [map_smul, map_smul, ha]

section Forward

variable [UniformSpace K] [IsUniformAddGroup K] [NonarchimedeanRing K] [T2Space K] [CharZero K]

theorem exists_rational_exp (X : Additive (lieKernel G K))
    (h : ∀ n (ρ : MatrixRepresentation G (Fin n)),
      Summable (fun m : ℕ => (m.factorial : K)⁻¹ • ρ.kernelDifferential K X ^ m)) :
    ∃! g, IsLieExponential G X g := by
  let D := translationDerivation G X.toMul
  let ε := coordinateOrigin G
  have hs : ∀ c, Summable fun m : ℕ => (m.factorial : K)⁻¹ * ε ((D.toLinearMap ^ m) c) := by
    refine coefficient_induction (fun c => Summable fun m : ℕ =>
      (m.factorial : K)⁻¹ * ε ((D.toLinearMap ^ m) c)) ?_ (by simp) ?_ ?_
    · intro n ρ i j
      exact ((hasSum_entries.mp (h n ρ).hasSum i j).summable).congr
        fun m => (divided_power_entry X ρ i j m).symm
    · intro a b ha hb
      exact (ha.add hb).congr fun m => by simp only [map_add, mul_add]
    · intro k a ha
      refine (ha.mul_left k).congr fun m => ?_
      simp only [map_smul, smul_eq_mul]
      ring
  obtain ⟨e,he⟩ := exists_exp_character D ε hs
  let g := (coordinates G).symm e
  have hg : IsLieExponential G X g := by
    intro n ρ
    apply hasSum_entries.mpr
    intro i j
    rw [← coordinates_entry, show coordinates G g = e from (coordinates G).apply_symm_apply e]
    exact (he _).congr_fun fun m => (divided_power_entry X ρ i j m).symm
  exact ⟨g, hg, fun g' hg' => rational_ext g' g fun n ρ => (hg' n ρ).unique (hg n ρ)⟩

end Forward

section Inverse

local instance originAlgebra : Algebra (coordinateAlgebra G) K :=
  (coordinateOrigin G).toRingHom.toAlgebra

local instance originTower : IsScalarTower K (coordinateAlgebra G) K :=
  IsScalarTower.of_algHom (coordinateOrigin G)

private theorem differential_entry (X : Additive (lieKernel G K))
    (ρ : MatrixRepresentation G (Fin n)) (i j : Fin n) :
    kernelDerivationEquiv G X.toMul (ρ.coordinateMatrix i j) =
      ρ.kernelDifferential K X i j := by
  rw [kernelDifferential_apply, tangentMatrix_eq_coordinateMatrix]
  rfl

theorem tangent_ext (X Y : Additive (lieKernel G K))
    (he : ∀ n (ρ : MatrixRepresentation G (Fin n)),
      ρ.kernelDifferential K X = ρ.kernelDifferential K Y) : X = Y := by
  apply Additive.toMul.injective
  apply (kernelDerivationEquiv G).injective
  apply Derivation.ext
  refine coefficient_induction (fun c => kernelDerivationEquiv G X.toMul c =
    kernelDerivationEquiv G Y.toMul c) ?_ (by simp) ?_ ?_
  · intro n ρ i j
    rw [differential_entry, differential_entry, he]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro k a ha
    rw [Derivation.map_smul, Derivation.map_smul, ha]

private theorem quotient_entry (g : rationalPoints G) (t : K)
    (ρ : MatrixRepresentation G (Fin n)) (i j : Fin n) :
    t⁻¹ * (coordinates G g (ρ.coordinateMatrix i j) - coordinateOrigin G (ρ.coordinateMatrix i j)) =
      (t⁻¹ • ((ρ.rationalMatrix g).val - 1)) i j := by
  rw [coordinates_entry, show coordinateOrigin G (ρ.coordinateMatrix i j) =
    (1 : Matrix (Fin n) (Fin n) K) i j from congrArg (fun M => M i j) ρ.coordinateMatrix_origin]
  rfl

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

theorem exists_tangent_limit (g : ℕ → rationalPoints G) (t : ℕ → K)
    (ht : Tendsto t atTop (𝓝 0)) (hne : ∀ m, t m ≠ 0)
    (h : ∀ n (ρ : MatrixRepresentation G (Fin n)), ∃ x,
      Tendsto (fun m => (t m)⁻¹ • ((ρ.rationalMatrix (g m)).val - 1)) atTop (𝓝 x)) :
    ∃ X, ∀ n (ρ : MatrixRepresentation G (Fin n)),
      Tendsto (fun m => (t m)⁻¹ • ((ρ.rationalMatrix (g m)).val - 1))
        atTop (𝓝 (ρ.kernelDifferential K X)) := by
  let ε := coordinateOrigin G
  let e := fun m => coordinates G (g m)
  have hl : ∀ c, ∃ x, Tendsto (fun m => (t m)⁻¹ * (e m c - ε c)) atTop (𝓝 x) := by
    refine coefficient_induction (fun c =>
      ∃ x, Tendsto (fun m => (t m)⁻¹ * (e m c - ε c)) atTop (𝓝 x)) ?_ ⟨0, by simp⟩ ?_ ?_
    · intro n ρ i j
      obtain ⟨x,hx⟩ := h n ρ
      exact ⟨x i j, (tendsto_entries.mp hx i j).congr'
        (Eventually.of_forall fun m => (quotient_entry (g m) (t m) ρ i j).symm)⟩
    · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨x+y, (hx.add hy).congr' (Eventually.of_forall fun m => ?_)⟩
      simp only [map_add]
      ring
    · rintro k a ⟨x,hx⟩
      refine ⟨k*x, (hx.const_mul k).congr' (Eventually.of_forall fun m => ?_)⟩
      simp only [map_smul, smul_eq_mul]
      ring
  obtain ⟨d,hd⟩ := exists_limit_derivation ε e t ht hne hl
  let X := Additive.ofMul ((kernelDerivationEquiv G).symm d)
  have hX : kernelDerivationEquiv G X.toMul = d := (kernelDerivationEquiv G).apply_symm_apply _
  refine ⟨X, fun n ρ => tendsto_entries.mpr fun i j => ?_⟩
  rw [← differential_entry, hX]
  exact (hd _).congr' (Eventually.of_forall fun m => quotient_entry (g m) (t m) ρ i j)

end Inverse

end Langlands.Endoscopy.Weighted.LocalExp
