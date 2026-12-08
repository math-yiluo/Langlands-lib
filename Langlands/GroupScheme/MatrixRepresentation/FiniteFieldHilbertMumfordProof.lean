import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.RationalContraction
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.OrbitArc
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LocalFieldWeights
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.CharacterBasisTower
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.ParabolicOrder

/-! # Rational Hilbert–Mumford for linear instability over a finite field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Matrix ValuativeRel

namespace Langlands.GroupScheme.MatrixRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Point

variable {k L K A : Type u} [Field k] [Field L] [Field K] [CommRing A]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K] [Algebra L A]
  {G : GroupScheme (Spec (CommRingCat.of k))} {n : Type} [Fintype n] [DecidableEq n]

/-- A point of `G_L` over an `L`-algebra `A`, followed by an `L`-algebra map
`ι : A → K`, gives a `K`-point of `G_K`; its matrix is the matrix of the
original point with `ι` applied to the entries. -/
theorem exists_rationalPoint_rationalMatrix_eq_map (ρ : MatrixRepresentation G n)
    (y : Spec (CommRingCat.of A) ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.left)
    (hy : y ≫ ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom =
      Spec.algebraMap L A)
    (ι : A →ₐ[L] K) :
    ∃ p : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G),
      ((ρ.baseChange (algebraBaseMap k K)).rationalMatrix p : Matrix n n K) =
        ((ρ.baseChange (algebraBaseMap k L)).specMatrix y).map ι := by
  let s : Spec (CommRingCat.of K) ⟶ G.X.left :=
    Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ y ≫ pullback.fst G.X.hom (algebraBaseMap k L)
  have hy' : y ≫ pullback.snd G.X.hom (algebraBaseMap k L) = Spec.algebraMap L A := hy
  have hs : s ≫ G.X.hom = 𝟙 _ ≫ algebraBaseMap k K := by
    simp only [s, Category.assoc, Category.id_comp, pullback.condition]
    rw [reassoc_of% hy']
    simp only [Spec.algebraMap, algebraBaseMap, ← Spec.map_comp]
    congr 1
    ext x
    change ι (algebraMap L A (algebraMap k L x)) = algebraMap k K x
    rw [ι.commutes, ← IsScalarTower.algebraMap_apply]
  refine ⟨Over.homMk (pullback.lift s (𝟙 _) hs) (pullback.lift_snd _ _ _), ?_⟩
  rw [rationalMatrix_eq_specMatrix, specMatrix_baseChange]
  change ρ.specMatrix (pullback.lift s (𝟙 _) hs ≫ pullback.fst G.X.hom (algebraBaseMap k K)) = _
  rw [pullback.lift_fst, specMatrix_comp, specMatrix_baseChange]
  rfl

end Point

section Seed

variable {k : Type u} [Field k] [Finite k] {H : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ}

local notation "K" => AlgebraicClosure k

/-- Over a finite field `k`, if zero lies in the closure of the geometric orbit
of a rational vector `v`, then some geometric cocharacter moves `v` with only
positive Laurent exponents. -/
theorem exists_cocharacterOrbitOrderAtLeast_of_mem_closure_orbit
    (hG : IsConnectedReductive H) (ρ : MatrixRepresentation H (Fin n)) (v : Fin n → k)
    (h : (constantCoefficientPoint (R := CommRingCat.of K) (0 : Fin n → K)).left
        (IsLocalRing.closedPoint K) ∈
      closure ((ρ.baseChange (Spec.algebraMap k K)).schemeAction.orbit
        (constantCoefficientPoint (R := CommRingCat.of K) (fun i => algebraMap k K (v i))))) :
    ∃ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶
        (GroupScheme.baseChange (algebraBaseMap k K)).obj H,
      (ρ.baseChange (algebraBaseMap k K)).CocharacterOrbitOrderAtLeast χ
        (fun j => algebraMap k K (v j)) 1 := by
  classical
  let _ : IsAffineHom H.X.hom := hG.isAffineHom
  let _ : Smooth H.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := maximalTorusExistence k H
  obtain ⟨L, _, _, hLfin, _, hL⟩ := torusFiniteGaloisSplitting k T.toGrp hi.1
  let _ : FiniteDimensional k L := hLfin
  let _ : Finite L := Module.finite_of_finite k
  let embedding : L →ₐ[k] K := IsAlgClosed.lift
  let _ : Algebra L K := embedding.toRingHom.toAlgebra
  let _ : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun x =>
    (embedding.commutes x).symm
  let HL := (GroupScheme.baseChange (algebraBaseMap k L)).obj H
  let TL := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T
  let iL : TL.toGrp ⟶ HL := (GroupScheme.baseChange (algebraBaseMap k L)).map i
  let ρL := ρ.baseChange (algebraBaseMap k L)
  have hTL : IsSplitTorus TL.toGrp := hL
  have hiL : IsMaximalTorus iL := (maximalTorusBaseChange k L H T i hi.1 hi.2.1).mp hi
  have hHL : IsConnectedReductive HL := hG.baseChange_of_algebraicExtension
  let _ : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  let _ : IsAffineHom TL.toGrp.X.hom := hTL.isAffineHom
  let _ : IsAffineHom HL.X.hom := hHL.isAffineHom
  let _ : Smooth HL.X.hom := hHL.smooth
  obtain ⟨b, θ, hθ⟩ := (ρL.restrict iL).exists_characterBasis
    (iSup_characterSpace_eq_top_of_isSplitTorus hTL (ρL.restrict iL))
  let vK : Fin n → K := fun j => algebraMap k K (v j)
  by_cases hv : v = 0
  · refine ⟨CommGroupScheme.groupHom (cocharacterLattice.towerExtension k L K T 0) ≫
      (GroupScheme.baseChange (algebraBaseMap k K)).map i, ?_⟩
    have hvK : vK = 0 := by
      funext j
      simp [vK, hv]
    exact (cocharacterOrbitVector_order_iff_tower T i ρ b θ hθ 0 vK 1).mpr
      fun a ha => (ha (by rw [hvK, Matrix.mulVec_zero, Pi.zero_apply])).elim
  -- the vector over `L` and its orbit closure
  let w : Fin n → L := fun j => algebraMap k L (v j)
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    funext j
    simpa [w] using congrFun h0 j
  have hL' := zero_mem_closure_orbit_of_baseChange ρ v (CommRingCat.ofHom (algebraMap k L))
    (CommRingCat.ofHom (algebraMap k K)) embedding.toRingHom
    (by ext x; exact embedding.commutes x) h
  -- a point over a local field, then the weight bound over its residue field
  obtain ⟨F, _, _, _, _, _, x, hx, hxw⟩ :=
    exists_localField_point_of_mem_closure_orbit (G := HL) ρL w hw hL'
  obtain ⟨ν, y, hy, hyw⟩ := exists_weight_bound_of_localField hHL hTL hiL ρL b θ hθ w x hx hxw
  have : Module.Finite L 𝓀[F] := Module.Finite.of_finite
  have : Algebra.IsAlgebraic L 𝓀[F] := Algebra.IsAlgebraic.of_finite L 𝓀[F]
  let ι : 𝓀[F] →ₐ[L] K := IsAlgClosed.lift
  obtain ⟨p, hp⟩ := exists_rationalPoint_rationalMatrix_eq_map ρ y
    (by rw [hy, ← Spec.map_comp]; rfl) ι
  -- the weights of the moved vector over `K`
  let GK := (GroupScheme.baseChange (algebraBaseMap k K)).obj H
  let u : Fin n → K := ((ρ.baseChange (algebraBaseMap k K)).rationalMatrix p : Matrix _ _ K) *ᵥ vK
  let res : L → 𝓀[F] := fun z => IsLocalRing.residue 𝒪[F] (algebraMap L 𝒪[F] z)
  have hB : ((Matrix.GeneralLinearGroup.map (algebraMap L K) (basisCoordinateGL b) :
      Matrix (Fin n) (Fin n) K)) = ((basisCoordinateGL b : Matrix _ _ L).map res).map ι := by
    ext r s
    exact (ι.commutes _).symm
  have hvK : vK = fun j => ι (res (w j)) := by
    funext j
    change algebraMap k K (v j) = ι (algebraMap L 𝓀[F] (algebraMap k L (v j)))
    rw [ι.commutes, ← IsScalarTower.algebraMap_apply]
  have hcoord : ∀ a, ((Matrix.GeneralLinearGroup.map (algebraMap L K) (basisCoordinateGL b) :
      Matrix (Fin n) (Fin n) K) *ᵥ u) a =
        ι ((((basisCoordinateGL b : Matrix _ _ L).map res * ρL.specMatrix y) *ᵥ
          fun j => res (w j)) a) := by
    intro a
    rw [← Matrix.mulVec_mulVec]
    simp only [u, ρL, hp, hB, hvK, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
      map_mul]
  have htow := (cocharacterOrbitVector_order_iff_tower T i ρ b θ hθ ν u 1).mpr fun a ha =>
    hyw a fun h0 => ha (by rw [hcoord, h0, map_zero])
  -- undo the conjugation by `p`
  let χ₀ := CommGroupScheme.groupHom (cocharacterLattice.towerExtension k L K T ν) ≫
    (GroupScheme.baseChange (algebraBaseMap k K)).map i
  refine ⟨χ₀ ≫ (GK.innerIso p).inv, ?_⟩
  have hc := (cocharacterOrbitVector_order_iff_conjugation (ρ.baseChange (algebraBaseMap k K))
    (χ₀ ≫ (GK.innerIso p).inv) p vK 1).mpr
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc
  exact hc htow

end Seed

/-- Rational Hilbert–Mumford for linear instability over a finite field: if
zero lies in the closure of the geometric orbit of a rational vector under a
connected reductive group, then a cocharacter over the ground field contracts
the vector. -/
theorem finiteFieldRationalHilbertMumford : FiniteFieldRationalHilbertMumfordStatement.{u} := by
  intro k _ _ H _ hG n ρ v B v' z hz
  exact hasRationalLaurentContraction_of_geometricContraction hG ρ v
    (exists_cocharacterOrbitOrderAtLeast_of_mem_closure_orbit hG ρ v hz)

end Langlands.GroupScheme.MatrixRepresentation
