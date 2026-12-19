import Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignStatement
import Langlands.GroupScheme.Dynamic.AdjointDeterminantWeight
import Langlands.GroupScheme.Dynamic.ParabolicCharacters
import Langlands.GroupScheme.Dynamic.AdjointDeterminantCentralizerRestrictionProof
import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.Representation.Plancherel.RationalCompactLatticePolynomialBoundProof

/-! # Proof of the sign of the adjoint determinant on Iwasawa factors -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.Dynamic

open _root_.Langlands.GroupScheme.GeneralLinear

section Valuation

/-- An eigenvalue, on a nonzero vector, of a matrix with integral entries is integral. -/
theorem valuation_le_one_of_mulVec_eq_smul {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {n : Type*} [Fintype n]
    (M : Matrix n n K) (hM : ∀ i j, M i j ∈ v.integer) {x : n → K} (hx : x ≠ 0) {c : K}
    (h : M *ᵥ x = c • x) : v c ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h'
    exact hx (funext fun j => not_not.mp fun hj => h' ⟨j, hj⟩)
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j))
    ⟨i, Finset.mem_univ _⟩
  have hpos : v (x i₀) ≠ 0 := by
    intro h0
    have := hmax i (Finset.mem_univ _)
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact hi this
  have key : v c * v (x i₀) ≤ 1 * v (x i₀) := by
    rw [one_mul, ← map_mul]
    have := congrFun h i₀
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_le v fun j _ => ?_
    rw [map_mul]
    calc v (M i₀ j) * v (x j) ≤ 1 * v (x i₀) :=
          mul_le_mul' (hM i₀ j) (hmax j (Finset.mem_univ _))
      _ = v (x i₀) := one_mul _
  exact le_of_mul_le_mul_right key (zero_lt_iff.mpr hpos)

end Valuation

section Exterior

/-- The exterior matrix of an invertible matrix with entries in a subring has entries in
that subring. -/
theorem exteriorGL_apply_mem {A : Type*} [CommRing A] (S : Subring A) {N d : ℕ}
    (g : GL (Fin N) A) (hg : ∀ i j, (g : Matrix (Fin N) (Fin N) A) i j ∈ S)
    (s t : Set.powersetCard (Fin N) d) :
    Chevalley.exteriorGL N d A g s t ∈ S := by
  rw [Chevalley.exteriorGL_apply]
  let M : Matrix (Fin d) (Fin d) S := Matrix.of fun i j =>
    ⟨g (Set.powersetCard.ofFinEmbEquiv.symm s j) (Set.powersetCard.ofFinEmbEquiv.symm t i),
      hg _ _⟩
  have hM : (Matrix.of fun i j : Fin d =>
      g (Set.powersetCard.ofFinEmbEquiv.symm s j)
        (Set.powersetCard.ofFinEmbEquiv.symm t i)) = M.map S.subtype := by
    ext i j
    rfl
  have hdet := RingHom.map_det S.subtype M
  rw [RingHom.mapMatrix_apply] at hdet
  rw [hM, ← hdet]
  exact (M.det).2

/-- The weight matrix of an exterior power is the exterior matrix of the weight matrix. -/
theorem weightMatrix_exteriorRepresentation {R : CommRingCat.{u}} {G : GroupScheme (Spec R)}
    {N d : ℕ} (ρ : MatrixRepresentation G (Fin N)) (ψ : (Gm (Spec R)).toGrp ⟶ G) :
    weightMatrix (ψ ≫ Chevalley.exteriorRepresentation N d R ρ) =
      Chevalley.exteriorGL N d (LaurentPolynomial R) (weightMatrix (ψ ≫ ρ)) := by
  have hW : ∀ {n : Type} [Fintype n] [DecidableEq n]
      (χ : (Gm (Spec R)).toGrp ⟶ groupScheme n R),
      weightMatrix χ = GeneralLinear.affinePointsEquiv n R
        (CommAlgCat.of R (LaurentPolynomial R))
        ((Gm.algebraPointsEquiv (LaurentPolynomial R)).symm (cocharacterLaurentUnit R) ≫
          χ.hom.hom) := by
    intros
    rfl
  rw [hW, hW, Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    ← MatrixRepresentation.affineMatrix_apply, ← MatrixRepresentation.affineMatrix_apply]
  exact Chevalley.exteriorRepresentation_affineMatrix ρ _ _

/-- If the weight projectors of a cocharacter in a representation have entries in a subring
`O` of the field, so do its weight projectors in every exterior power. -/
theorem weightProjector_exteriorRepresentation_mem {F : Type u} [Field F] (O : Subring F)
    {G : GroupScheme (Spec (CommRingCat.of F))} {N d : ℕ}
    (ρ : MatrixRepresentation G (Fin N)) (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (h : ∀ (a : ℤ) (i j : Fin N), weightProjector (ψ ≫ ρ) a i j ∈ O) (a : ℤ)
    (s t : Set.powersetCard (Fin N) d) :
    weightProjector (ψ ≫ Chevalley.exteriorRepresentation N d (CommRingCat.of F) ρ) a s t ∈
      O := by
  let S : Subring (LaurentPolynomial F) := (AddMonoidAlgebra.mapRingHom ℤ O.subtype).range
  have hS : ∀ p : LaurentPolynomial F, (∀ b, p.coeff b ∈ O) → p ∈ S := by
    intro p hp
    have hp' : p ∈ Set.range (AddMonoidAlgebra.map (M := ℤ) (O.subtype : O →+ F)) := by
      rw [AddMonoidAlgebra.range_map]
      intro b
      exact ⟨⟨_, hp b⟩, rfl⟩
    obtain ⟨q, hq⟩ := hp'
    exact ⟨q, hq⟩
  have hS' : ∀ p ∈ S, ∀ b, p.coeff b ∈ O := by
    rintro p ⟨q, rfl⟩ b
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact (q.coeff b).2
  rw [weightProjector_apply, weightMatrix_exteriorRepresentation]
  exact hS' _ (exteriorGL_apply_mem S _ (fun i j => hS _ fun b => h b i j) s t) a

end Exterior

section RationalMatrices

variable {F : Type u} [Field F]

/-- The matrix of a rational point `g ∈ G(F)` in a matrix representation `ρ`, computed on the
self-coefficient test `F`. -/
def rationalPointMatrix {G : GroupScheme (Spec (CommRingCat.of F))} {n : Type} [Fintype n]
    [DecidableEq n] (ρ : MatrixRepresentation G n) : rationalPoints G →* Matrix n n F :=
  (Units.coeHom _).comp ((ρ.affineMatrix (CommAlgCat.of (CommRingCat.of F) F)).comp
    (AffineWeil.sectionsCoeffEquiv F G).toMonoidHom)

theorem rationalPointMatrix_apply {G : GroupScheme (Spec (CommRingCat.of F))} {n : Type}
    [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n) (g : rationalPoints G) :
    rationalPointMatrix ρ g =
      (ρ.affineMatrix (CommAlgCat.of (CommRingCat.of F) F)
        (AffineWeil.sectionsCoeffEquiv F G g) : Matrix n n F) :=
  rfl

/-- The self-coefficient affine point of a rational point evaluates a character exactly as
the rational point does. -/
theorem affinePointsEquiv_sectionsCoeffEquiv_character
    {P : GroupScheme (Spec (CommRingCat.of F))} (δ : rationalCharacters P)
    (p : rationalPoints P) :
    (@Units.val (CommAlgCat.of (CommRingCat.of F) F) _
      (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
        (op (CommAlgCat.of (CommRingCat.of F) F))).hom
        (AffineWeil.sectionsCoeffEquiv F P p ≫ δ.toMul.hom.hom)) : F) =
      (rationalCharacterEval δ p : F) := by
  rw [rationalCharacterEval_apply]
  change (Gm.affinePointsEquiv _ ((ringTestSelfIso F).hom ≫ p ≫ δ.toMul.hom.hom) : F) = _
  rw [Gm.affinePointsEquiv_naturality_of_left (𝟙 (CommRingCat.of F)) _
    (by rw [Spec.map_id]; rfl)]
  rfl

end RationalMatrices

section Sign

variable {F : Type u} [Field F]
  {G P Z U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom U.X.hom] [IsAffine P.X.left] [IsAffine Z.X.left]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {iP : P ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
  (hP : (parabolic χ).IsRepresentedBy iP) (hZ : (centralizer χ).IsRepresentedBy iZ)
  (hU : (unipotent χ).IsRepresentedBy iU) {N d : ℕ} (cG : Lie.FiniteCoordinates G N)
  (c : Lie.FiniteCoordinates U d)

include hP hU in
/-- A rational point of the parabolic acts on the determinant vector of `Lie U` through the
adjoint determinant character. -/
theorem rationalPointMatrix_mulVec_parabolic (p : rationalPoints P) :
    rationalPointMatrix (adjointExteriorRepresentation cG (d := d))
        (rationalPoints.map iP p) *ᵥ
        adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F) =
      (rationalCharacterEval (adjointDeterminantCharacter hP hU c) p : F) •
        adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F) := by
  have h := adjointExteriorCoordinates_character_action hP hU cG c
    (CommAlgCat.of (CommRingCat.of F) F) (AffineWeil.sectionsCoeffEquiv F P p)
  rw [MatrixRepresentation.affineAction_apply, affinePointsEquiv_sectionsCoeffEquiv_character,
    ← AffineWeil.sectionsCoeffEquiv_target] at h
  exact h

include hP hU in
/-- A rational point of the unipotent radical fixes the determinant vector of `Lie U`. -/
theorem rationalPointMatrix_mulVec_unipotent {u : rationalPoints G}
    (hu : u ∈ (unipotent χ).rationalPoints) :
    rationalPointMatrix (adjointExteriorRepresentation cG (d := d)) u *ᵥ
        adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F) =
      adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F) := by
  set e := adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F)
  set ρ := adjointExteriorRepresentation cG (d := d)
  obtain ⟨w, hw⟩ := exists_weightProjector_mulVec_adjointExteriorCoordinates hP hU cG c
    (cocharacterToParabolic hP)
  rw [cocharacterToParabolic_comp hP] at hw
  set π := weightProjector (χ ≫ ρ) w
  have hπ : π *ᵥ e = e := by simpa using hw w
  have hUu := MatrixRepresentation.weightProjector_mul_affineMatrix_mul_of_mem_unipotent ρ χ
    (A := F) (AffineWeil.sectionsCoeffEquiv F G u)
    ((unipotent χ).comp_mem (ringTestSelfIso F).hom hu) w
  have hmap : ∀ X : Matrix (Set.powersetCard (Fin N) d) (Set.powersetCard (Fin N) d) F,
      X.map (algebraMap F F) = X := fun X => by ext; rfl
  simp only [hmap] at hUu
  have hUu' : π * rationalPointMatrix ρ u * π = π := hUu
  have hpar : u ∈ (parabolic χ).rationalPoints := unipotent_le_parabolic χ _ hu
  rw [SubgroupFunctor.rationalPoints_eq_range hP] at hpar
  obtain ⟨p, rfl⟩ := hpar
  have ha := rationalPointMatrix_mulVec_parabolic hP hU cG c p
  rw [ha]
  set δ := (rationalCharacterEval (adjointDeterminantCharacter hP hU c) p : F)
  calc δ • e = π *ᵥ (δ • e) := by rw [Matrix.mulVec_smul, hπ]
    _ = π *ᵥ (rationalPointMatrix ρ (rationalPoints.map iP p) *ᵥ (π *ᵥ e)) := by
        rw [hπ, ha]
    _ = (π * rationalPointMatrix ρ (rationalPoints.map iP p) * π) *ᵥ e := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = e := by rw [hUu', hπ]

include hP hZ hU in
/-- A rational point of the centralizer acts on the determinant vector of `Lie U` through the
determinant of its conjugation action on `U`. -/
theorem rationalPointMatrix_mulVec_centralizer (x : rationalPoints Z) :
    rationalPointMatrix (adjointExteriorRepresentation cG (d := d))
        (rationalPoints.map iZ x) *ᵥ
        adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F) =
      (rationalCharacterEval ((centralizerAdjointAction hZ hU).determinantCharacter c) x : F) •
        adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F) := by
  have hx : rationalPoints.map iZ x =
      rationalPoints.map iP (rationalPoints.map (centralizerToParabolic hP hZ) x) := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, centralizerToParabolic_comp hP hZ]
  rw [hx, rationalPointMatrix_mulVec_parabolic hP hU cG c,
    ← rationalCharacterEval_characterRestrict,
    adjointDeterminantCentralizerRestriction χ hP hZ hU c]

/-- The exterior adjoint matrix of a rational point with integral adjoint matrix is
integral. -/
theorem rationalPointMatrix_adjointExterior_mem [ValuativeRel F] (g : rationalPoints G)
    (hg : ∀ i j : Fin N, rationalPointMatrix (Lie.adjointRepresentation cG) g i j ∈ 𝒪[F])
    (s t : Set.powersetCard (Fin N) d) :
    rationalPointMatrix (adjointExteriorRepresentation cG (d := d)) g s t ∈ 𝒪[F] := by
  rw [rationalPointMatrix_apply, adjointExteriorRepresentation,
    Chevalley.exteriorRepresentation_affineMatrix]
  exact exteriorGL_apply_mem 𝒪[F] _ hg s t

end Sign

/-- **Sign of the adjoint determinant on Iwasawa factors** (proof). -/
theorem iwasawaDeterminantSign : IwasawaDeterminantSignStatement.{u} := by
  intro F _ _ _ _ G P Z U _ _ _ _ χ χ' iP iZ iU hP hZ hU d c ν hν K hK n hn u hu x k hk hnk
  obtain ⟨N, cG, hKint, hπint⟩ := hK
  have : Mono iU.hom.hom := hU.1
  set e := adjointExteriorCoordinates cG c iU (CommAlgCat.of (CommRingCat.of F) F)
  set ρ := adjointExteriorRepresentation cG (d := d)
  have he : e ≠ 0 :=
    adjointExteriorCoordinates_ne_zero cG c (CommAlgCat.of (CommRingCat.of F) F)
      (Field.toIsField F)
  obtain ⟨w, hw⟩ := exists_weightProjector_mulVec_adjointExteriorCoordinates hP hU cG c ν
  rw [hν] at hw
  set π := weightProjector (χ' ≫ ρ) w
  have hπe : π *ᵥ e = e := by simpa using hw w
  have hn' : n⁻¹ ∈ (unipotent χ').rationalPoints := inv_mem hn
  have hUn := MatrixRepresentation.weightProjector_mul_affineMatrix_mul_of_mem_unipotent ρ χ'
    (A := F) (AffineWeil.sectionsCoeffEquiv F G n⁻¹)
    ((unipotent χ').comp_mem (ringTestSelfIso F).hom hn') w
  have hmap : ∀ X : Matrix (Set.powersetCard (Fin N) d) (Set.powersetCard (Fin N) d) F,
      X.map (algebraMap F F) = X := fun X => by ext; rfl
  simp only [hmap] at hUn
  have hUn' : π * rationalPointMatrix ρ n⁻¹ * π = π := hUn
  have hk' : k⁻¹ = n⁻¹ * u * rationalPoints.map iZ x := by
    rw [hnk]
    group
  set δ := (rationalCharacterEval ((centralizerAdjointAction hZ hU).determinantCharacter c) x : F)
  have hkey : (π * rationalPointMatrix ρ k⁻¹) *ᵥ e = δ • e := by
    rw [hk', map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, rationalPointMatrix_mulVec_centralizer hP hZ hU cG c x,
      Matrix.mulVec_smul, Matrix.mulVec_smul, rationalPointMatrix_mulVec_unipotent hP hU cG c hu,
      Matrix.mulVec_smul]
    congr 1
    calc π *ᵥ (rationalPointMatrix ρ n⁻¹ *ᵥ e) =
        π *ᵥ (rationalPointMatrix ρ n⁻¹ *ᵥ (π *ᵥ e)) := by rw [hπe]
      _ = (π * rationalPointMatrix ρ n⁻¹ * π) *ᵥ e := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = e := by rw [hUn', hπe]
  have hMint : ∀ i j, (π * rationalPointMatrix ρ k⁻¹) i j ∈ 𝒪[F] := by
    intro i j
    rw [Matrix.mul_apply]
    refine Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ ?_
    · exact weightProjector_exteriorRepresentation_mem 𝒪[F] (Lie.adjointRepresentation cG) χ'
        hπint w i l
    · exact rationalPointMatrix_adjointExterior_mem cG k⁻¹
        (fun i j => hKint k⁻¹ (inv_mem hk) i j) l j
  have hv := valuation_le_one_of_mulVec_eq_smul (ValuativeRel.valuation F) _ hMint he hkey
  have h1 : δ ≤ᵥ 1 :=
    (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) δ (1 : F)).mpr
      (by rwa [map_one])
  have h2 := LocalField.residueNormalizedAbsoluteValue_le_of_vle F h1
  rwa [map_one] at h2

end Langlands.GroupScheme.Dynamic
