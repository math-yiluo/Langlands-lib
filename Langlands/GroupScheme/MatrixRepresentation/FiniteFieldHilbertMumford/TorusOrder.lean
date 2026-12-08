import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.ParabolicOrder
import Langlands.GroupScheme.MatrixRepresentation.CharacterSpanEmbedding
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition

/-! # The Laurent order on a split torus is the minimum active weight -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Module
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.MatrixRepresentation

open GmCoordinateAction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 80000

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n]

local notation "R" => CommRingCat.of k
local notation "L" => laurentAlgebra (CommAlgCat.of R k)

private theorem conjugate_basisCoordinatePoint_affineAction_C (σ : MatrixRepresentation G n)
    (b : Basis n k (n → k)) [IsAffineHom G.X.hom] (x : G.affinePoints L)
    (v : n → k) :
    (σ.conjugate (basisCoordinatePoint b)).affineAction L x
        (fun i => LaurentPolynomial.C (((basisCoordinateGL b : Matrix n n k) *ᵥ v) i)) =
      (basisCoordinateGL b : Matrix n n k).map LaurentPolynomial.C *ᵥ
        σ.affineAction L x (fun i => LaurentPolynomial.C (v i)) := by
  let g := basisCoordinatePoint b
  let c := (GeneralLinear.groupScheme n R).constantPoint g ((algSpec R).obj (op L))
  let e := (standard n R).affineAction L c
  have hm : (standard n R).affineMatrix L c =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C (basisCoordinateGL b) := by
    change (standard n R).affineMatrix L
      ((GeneralLinear.groupScheme n R).constantPoint (basisCoordinatePoint b)
        ((algSpec R).obj (op L))) = _
    rw [affineMatrix_constantPoint, rationalMatrix_basisCoordinatePoint]
    rfl
  have hv : e (fun i => LaurentPolynomial.C (v i)) =
      fun i => LaurentPolynomial.C (((basisCoordinateGL b : Matrix n n k) *ᵥ v) i) := by
    change (standard n R).affineAction L c (fun i => LaurentPolynomial.C (v i)) = _
    rw [affineAction_apply, hm]
    funext j
    exact ((LaurentPolynomial.C : k →+* LaurentPolynomial k).map_mulVec _ _ j).symm
  have he := LinearMap.congr_fun ((σ.conjugateAffineEquiv g L).isIntertwining' x)
    (fun i => LaurentPolynomial.C (v i))
  change e (σ.affineAction L x (fun i => LaurentPolynomial.C (v i))) =
    (σ.conjugate g).affineAction L x (e (fun i => LaurentPolynomial.C (v i))) at he
  rw [hv] at he
  change (σ.conjugate g).affineAction L x _ = _
  rw [← he]
  change (standard n R).affineAction L c _ = _
  rw [affineAction_apply, hm]
  rfl

/-- For a given basis of character vectors of the restriction to a torus,
the Laurent order bound of a cocharacter of the torus is the lower bound on
the weights of the nonzero coordinates. -/
theorem cocharacterOrbitVector_order_iff_of_characterBasis
    {T : CommGroupScheme (Spec R)} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ G) (ρ : MatrixRepresentation G n) (b : Basis n k (n → k))
    (characters : n → rationalCharacters T.toGrp)
    (hcharacters : ∀ j, b j ∈ (ρ.restrict i).characterSpace (characters j))
    (ν : cocharacterLattice T) (v : n → k) (m : ℤ) :
    (∀ j d, d < m →
        (ρ.cocharacterOrbitVector (CommGroupScheme.groupHom ν ≫ i) v j).coeff d = 0) ↔
      ∀ j, ((basisCoordinateGL b : Matrix n n k) *ᵥ v) j ≠ 0 →
        m ≤ latticePairing T (rationalCharacters.equivCharacterLattice T (characters j)) ν := by
  let σ := ρ.restrict i
  let w := fun j => rationalCharacters.equivCharacterLattice T (characters j)
  let v' := (basisCoordinateGL b : Matrix n n k) *ᵥ v
  let ν' := CommGroupScheme.groupHom ν
  let t := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ ν'.hom.hom
  let σ' := σ.conjugate (basisCoordinatePoint b)
  have hσ : ρ.cocharacterOrbitVector (ν' ≫ i) v = σ.cocharacterOrbitVector ν' v := by
    unfold cocharacterOrbitVector
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact congrArg (fun e => e (fun j => LaurentPolynomial.C (v j)))
      (affineAction_restrict ρ i L t).symm
  have hvec :
      (basisCoordinateGL b : Matrix n n k).map LaurentPolynomial.C *ᵥ
        σ.cocharacterOrbitVector ν' v =
      σ'.affineAction L t (fun j => LaurentPolynomial.C (v' j)) :=
    (conjugate_basisCoordinatePoint_affineAction_C σ b t v).symm
  have hm : (σ'.affineMatrix L t : Matrix n n (LaurentPolynomial k)) =
      Matrix.diagonal (fun j => LaurentPolynomial.T (latticePairing T (w j) ν)) := by
    dsimp only [σ']
    rw [conjugate_basisCoordinatePoint_affineMatrix σ b characters hcharacters]
    congr 1
    funext j
    change (Lie.characterValue (w j) t : LaurentPolynomial k) = _
    exact Dynamic.CocharacterWeights.characterValue_laurentGmPoint ν k (w j)
  have hf (j : n) :
      σ'.affineAction L t (fun i => LaurentPolynomial.C (v' i)) j =
        AddMonoidAlgebra.single (latticePairing T (w j) ν) (v' j) := by
    rw [affineAction_apply, hm, Matrix.mulVec_diagonal, mul_comm,
      ← LaurentPolynomial.single_eq_C_mul_T]
  change (∀ j d, d < m → (ρ.cocharacterOrbitVector (ν' ≫ i) v j).coeff d = 0) ↔
    ∀ j, v' j ≠ 0 → m ≤ latticePairing T (w j) ν
  rw [hσ, coeff_mulVec_map_C_iff (basisCoordinateGL b) _ m, hvec]
  constructor
  · intro h j hj
    by_contra hn
    have hzero := h j (latticePairing T (w j) ν) (lt_of_not_ge hn)
    rw [hf, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hzero
    exact hj hzero
  · intro h j d hd
    rw [hf, AddMonoidAlgebra.coeff_single]
    by_cases hz : v' j = 0
    · rw [hz, Finsupp.single_zero, Finsupp.zero_apply]
    · exact Finsupp.single_eq_of_ne (ne_of_lt (hd.trans_le (h j hz)))

/-- In a fixed character basis of the split torus, the Laurent order bound
is the lower bound on the weights of the nonzero coordinates. -/
theorem exists_basis_cocharacterOrbitVector_order_iff
    {T : CommGroupScheme (Spec R)} (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (ρ : MatrixRepresentation G n) :
    ∃ (B : GL n k) (w : n → characterLattice T),
      ∀ (ν : cocharacterLattice T) (v : n → k) (m : ℤ),
        (∀ j d, d < m →
          (ρ.cocharacterOrbitVector (CommGroupScheme.groupHom ν ≫ i) v j).coeff d = 0) ↔
        ∀ j, ((B : Matrix n n k) *ᵥ v) j ≠ 0 → m ≤ latticePairing T (w j) ν := by
  let : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  obtain ⟨b, characters, hcharacters⟩ :=
    (ρ.restrict i).exists_characterBasis
      (iSup_characterSpace_eq_top_of_isSplitTorus hT (ρ.restrict i))
  exact ⟨basisCoordinateGL b, fun j => rationalCharacters.equivCharacterLattice T (characters j),
    fun ν v m => cocharacterOrbitVector_order_iff_of_characterBasis i ρ b characters
      hcharacters ν v m⟩

end Langlands.GroupScheme.MatrixRepresentation
