import Langlands.GroupScheme.Products
import Langlands.GroupScheme.Multiplicative
import Langlands.GroupScheme.MatrixRepresentation.SchemeAction
import Langlands.GroupScheme.QuasiAffineHomogeneousOrbit

/-! # From a line stabilizer to a quasi-affine homogeneous quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Matrix CategoryTheory.MonObj Classical

namespace Langlands.GroupScheme.CharacterOrbit

open MatrixRepresentation HomogeneousQuotientFromEmbedding

private theorem scaled_orbit_eq_iff {A : Type*} [CommRing A]
    {n : Type} [Fintype n] [DecidableEq n] (g h : GL n A) (a b : Aˣ) (v : n → A) :
    (↑(a⁻¹) : A) • ((g : Matrix n n A) *ᵥ v) =
      (↑(b⁻¹) : A) • ((h : Matrix n n A) *ᵥ v) ↔
    (↑(g⁻¹ * h) : Matrix n n A) *ᵥ v = (↑(a⁻¹ * b) : A) • v := by
  change a⁻¹ • ((g : Matrix n n A) *ᵥ v) = b⁻¹ • ((h : Matrix n n A) *ᵥ v) ↔ _
  rw [eq_inv_smul_iff, ← mul_smul, mul_comm b, eq_comm]
  change (h : Matrix n n A) *ᵥ v = (↑(a⁻¹ * b) : A) • ((g : Matrix n n A) *ᵥ v) ↔ _
  rw [← Matrix.mulVec_smul, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  constructor
  · intro he
    rw [he, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro he
    rw [← he, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

variable {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)}
  (i : H ⟶ G) (χ : H ⟶ (Gm (Spec R)).toGrp)
  {n : Type} [Fintype n] [DecidableEq n] (j : n) (ρ : MatrixRepresentation G n)

/-- Projection to the first factor is separated and its composite with the graph
is the original closed immersion. -/
theorem graph_closed (hi : IsClosedSubgroup i) : IsClosedSubgroup (lift i χ) := by
  have : IsAffineHom (Gm (Spec R)).X.hom := by
    have : IsAffineHom Gm.overSpecZ.{u}.hom := by
      unfold Gm.overSpecZ
      dsimp
      infer_instance
    change IsAffineHom (Limits.pullback.snd Gm.overSpecZ.hom (Gm.toSpecZ (Spec R)))
    infer_instance
  have : IsSeparated (fst G.X (Gm (Spec R)).X).left := by
    change IsSeparated (Limits.pullback.fst G.X.hom (Gm (Spec R)).X.hom)
    infer_instance
  have he : (lift i χ).hom.hom.left ≫ (fst G.X (Gm (Spec R)).X).left = i.hom.hom.left := by
    change (lift i χ ≫ fst G (Gm (Spec R)).toGrp).hom.hom.left = _
    rw [lift_fst]
  have : IsClosedImmersion ((lift i χ).hom.hom.left ≫ (fst G.X (Gm (Spec R)).X).left) := by
    rw [he]
    exact hi
  exact IsClosedImmersion.of_comp _ (fst G.X (Gm (Spec R)).X).left

/-- The orbit morphism of the coordinate vector for the representation scaled
by the inverse of the multiplicative group coordinate. -/
def orbit : (G ⊗ (Gm (Spec R)).toGrp).X ⟶ coefficientSpace n R :=
  coefficientPoint _
    ((↑((Gm.pointsEquiv (Spec R) _ (snd G.X (Gm (Spec R)).X))⁻¹) : Γ((G ⊗ (Gm (Spec R)).toGrp).X.left, ⊤)) •
      ((ρ.pointMatrix _ (fst G.X (Gm (Spec R)).X) : Matrix n n Γ((G ⊗ (Gm (Spec R)).toGrp).X.left, ⊤)) *ᵥ Pi.single j 1))

private theorem orbit_coordinates (T : Over (Spec R)) (x : T ⟶ (G ⊗ (Gm (Spec R)).toGrp).X) :
    coefficientCoordinates (x ≫ orbit j ρ) =
      (↑((Gm.pointsEquiv (Spec R) T (productPointsEquiv G (Gm (Spec R)).toGrp T x).2)⁻¹) : Γ(T.left, ⊤)) •
        ((ρ.pointMatrix T (productPointsEquiv G (Gm (Spec R)).toGrp T x).1 : Matrix n n Γ(T.left, ⊤)) *ᵥ
          Pi.single j 1) := by
  rw [coefficientCoordinates_comp, orbit, coefficientCoordinates_coefficientPoint,
    productPointsEquiv_fst, productPointsEquiv_snd, Gm.pointsEquiv_naturality,
    pointMatrix_naturality]
  funext k
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul, map_mul, ← map_inv]
  rfl

variable
  (hline : ∀ (T : Over (Spec R)) (x : T ⟶ G.X),
    x ∈ (SubgroupFunctor.range i).carrier T ↔
      ∃ u : Γ(T.left, ⊤)ˣ,
        (ρ.pointMatrix T x : Matrix n n Γ(T.left, ⊤)) *ᵥ Pi.single j 1 =
          (u : Γ(T.left, ⊤)) • (Pi.single j (1 : Γ(T.left, ⊤)) : n → Γ(T.left, ⊤)))
  (hχ : ∀ (T : Over (Spec R)) (y : T ⟶ H.X),
    (ρ.pointMatrix T (y ≫ i.hom.hom) : Matrix n n Γ(T.left, ⊤)) *ᵥ Pi.single j 1 =
      (↑(Gm.pointsEquiv (Spec R) T (y ≫ χ.hom.hom)) : Γ(T.left, ⊤)) •
        (Pi.single j (1 : Γ(T.left, ⊤)) : n → Γ(T.left, ⊤)))

private theorem graph_coordinates (T : Over (Spec R)) (y : T ⟶ H.X) :
    productPointsEquiv G (Gm (Spec R)).toGrp T (y ≫ (lift i χ).hom.hom) =
      (y ≫ i.hom.hom, y ≫ χ.hom.hom) := by
  apply Prod.ext
  · rw [productPointsEquiv_fst, Category.assoc]
    change y ≫ (lift i χ ≫ fst G (Gm (Spec R)).toGrp).hom.hom = _
    rw [lift_fst]
  · rw [productPointsEquiv_snd, Category.assoc]
    change y ≫ (lift i χ ≫ snd G (Gm (Spec R)).toGrp).hom.hom = _
    rw [lift_snd]

include hline hχ in
private theorem graph_iff (T : Over (Spec R)) (x : T ⟶ (G ⊗ (Gm (Spec R)).toGrp).X) :
    x ∈ (SubgroupFunctor.range (lift i χ)).carrier T ↔
      (ρ.pointMatrix T (productPointsEquiv G (Gm (Spec R)).toGrp T x).1 :
        Matrix n n Γ(T.left, ⊤)) *ᵥ Pi.single j 1 =
        (↑(Gm.pointsEquiv (Spec R) T (productPointsEquiv G (Gm (Spec R)).toGrp T x).2) :
          Γ(T.left, ⊤)) • (Pi.single j (1 : Γ(T.left, ⊤)) : n → Γ(T.left, ⊤)) := by
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    rw [graph_coordinates]
    exact hχ T y
  · intro h
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp ((hline T _).mpr ⟨_, h⟩)
    refine ⟨y, (productPointsEquiv G (Gm (Spec R)).toGrp T).injective ?_⟩
    rw [graph_coordinates]
    refine Prod.ext hy ((Gm.pointsEquiv (Spec R) T).injective (Units.ext ?_))
    have he := hχ T y
    rw [hy] at he
    simpa using congrFun (he.symm.trans h) j

include hline hχ in
/-- The fibres of the orbit map on tests are the orbits under right multiplication by the graph. -/
theorem orbit_eq_iff (T : Over (Spec R)) (g h : T ⟶ (G ⊗ (Gm (Spec R)).toGrp).X) :
    g ≫ orbit j ρ = h ≫ orbit j ρ ↔
      g⁻¹ * h ∈ (SubgroupFunctor.range (lift i χ)).carrier T := by
  rw [← (coefficientCoordinates_injective T).eq_iff, orbit_coordinates, orbit_coordinates,
    graph_iff i χ j ρ hline hχ, map_mul, map_inv, Prod.fst_mul, Prod.fst_inv,
    Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, map_mul, map_inv]
  exact scaled_orbit_eq_iff _ _ _ _ _

include hline hχ in
/-- The graph of the character on the distinguished line has quasi-affine quotient. -/
theorem exists_quotient [Smooth (G ⊗ (Gm (Spec R)).toGrp).X.hom]
    [IsAffineHom (G ⊗ (Gm (Spec R)).toGrp).X.hom]
    (hi : IsClosedSubgroup i) (hH : Smooth H.X.hom) :
    ∃ Q : HomogeneousQuotient (lift i χ), Q.scheme.left.IsQuasiAffine := by
  obtain ⟨Q, _, hQ⟩ :=
    RelativeHomogeneousQuotient.exists_quasiAffine_quotient_of_quasiAffine_map_kernel
      (lift i χ) (graph_closed i χ hi) hH (coefficientSpace n R) (orbit j ρ)
      (orbit_eq_iff i χ j ρ hline hχ)
  exact ⟨Q, hQ⟩

end Langlands.GroupScheme.CharacterOrbit
