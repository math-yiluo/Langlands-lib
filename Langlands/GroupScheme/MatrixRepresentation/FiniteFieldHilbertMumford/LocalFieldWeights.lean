import Langlands.GroupScheme.HomScheme.AffineTest
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.SpecMatrix
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.ConstantModelCartan
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.IntegralWeights
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.SplitTorusValuation

/-! # Positive weights from a point of a local field moved into the maximal ideal -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ValuativeRel Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace MatrixRepresentation

variable {L F : Type u} [Field L] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra L 𝒪[F]]
  {G : GroupScheme (Spec (CommRingCat.of L))} {T : CommGroupScheme (Spec (CommRingCat.of L))}
  [IsAffineHom T.toGrp.X.hom] {n : Type} [Fintype n] [DecidableEq n]

local notation "a" => Spec.algebraMap L 𝒪[F]
local notation "e" => Spec.algebraMap 𝒪[F] F
set_option quotPrecheck false in
local notation "r" => Spec.algebraMap 𝒪[F] 𝓀[F]

/-- Let `x : Spec F → G` be a point over `L` of a connected reductive group with a
split maximal torus `i : T → G`, and let `b` be a basis of character vectors of
`ρ ∘ i` with characters `θ`. If `ρ(x) w` lies in the maximal ideal of `𝒪[F]`,
there are a cocharacter `ν` of `T` and a point `y` of `G` over the residue
field such that `⟨θ_c, ν⟩ ≥ 1` whenever the `c`-th coordinate of `ρ(y) w` in
the basis `b` is nonzero. -/
theorem exists_weight_bound_of_localField (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i)
    (ρ : MatrixRepresentation G n) (b : Module.Basis n L (n → L))
    (θ : n → rationalCharacters T.toGrp)
    (hθ : ∀ c, b c ∈ (ρ.restrict i).characterSpace (θ c)) (w : n → L)
    (x : Spec (CommRingCat.of F) ⟶ G.X.left) (hx : x ≫ G.X.hom = e ≫ a)
    (hxw : ∀ c, ∃ m ∈ IsLocalRing.maximalIdeal 𝒪[F],
      (ρ.specMatrix x *ᵥ fun j => algebraMap 𝒪[F] F (algebraMap L 𝒪[F] (w j))) c =
        algebraMap 𝒪[F] F m) :
    ∃ ν : cocharacterLattice T, ∃ y : Spec (CommRingCat.of 𝓀[F]) ⟶ G.X.left,
      y ≫ G.X.hom = r ≫ a ∧
      ∀ c, (((basisCoordinateGL b : Matrix n n L).map
            (fun z => IsLocalRing.residue 𝒪[F] (algebraMap L 𝒪[F] z)) * ρ.specMatrix y) *ᵥ
          fun j => IsLocalRing.residue 𝒪[F] (algebraMap L 𝒪[F] (w j))) c ≠ 0 →
        1 ≤ latticePairing T (rationalCharacters.equivCharacterLattice T (θ c)) ν := by
  classical
  let fO : L →+* 𝒪[F] := algebraMap L 𝒪[F]
  let alg : 𝒪[F] →+* F := algebraMap 𝒪[F] F
  let φF : L →+* F := alg.comp fO
  let fF : CommRingCat.of L ⟶ CommRingCat.of F := CommRingCat.ofHom φF
  have hfF : Spec.map fF = e ≫ a := by
    rw [← Spec.map_comp]
    rfl
  -- the point `x` as a rational point of the twice base-changed group
  let GO := (GroupScheme.baseChange a).obj G
  let x₂ : Spec (CommRingCat.of F) ⟶ GO.X.left := pullback.lift x e hx
  let x₃ : Spec (CommRingCat.of F) ⟶ ((GroupScheme.baseChange e).obj GO).X.left :=
    pullback.lift x₂ (𝟙 _) (by rw [Category.id_comp]; exact pullback.lift_snd _ _ _)
  let g : rationalPoints ((GroupScheme.baseChange e).obj GO) :=
    Over.homMk x₃ (pullback.lift_snd _ _ _)
  let ρO := ρ.baseChange a
  let ρF := ρO.baseChange e
  have hg : (ρF.rationalMatrix g : Matrix n n F) = ρ.specMatrix x := by
    rw [rationalMatrix_eq_specMatrix, specMatrix_baseChange, specMatrix_baseChange]
    congr 1
    change (x₃ ≫ pullback.fst _ e) ≫ pullback.fst _ a = x
    simp only [x₃, x₂, pullback.lift_fst]
  obtain ⟨y₁, y₂, s, hdec⟩ := exists_cartan_baseChange hG hT hi g
  let σ : Spec (CommRingCat.of F) ⟶ T.toGrp.X.left :=
    s.left ≫ pullback.fst ((GroupScheme.baseChange a).obj T.toGrp).X.hom e ≫
      pullback.fst T.toGrp.X.hom a
  have hs : s.left ≫ pullback.snd ((GroupScheme.baseChange a).obj T.toGrp).X.hom e = 𝟙 _ :=
    s.w
  have hσ : σ ≫ T.toGrp.X.hom = Spec.map fF := by
    rw [hfF]
    calc σ ≫ T.toGrp.X.hom
        = s.left ≫ pullback.fst ((GroupScheme.baseChange a).obj T.toGrp).X.hom e ≫
            (pullback.fst T.toGrp.X.hom a ≫ T.toGrp.X.hom) := by
          simp only [σ, Category.assoc]
      _ = s.left ≫ (pullback.fst ((GroupScheme.baseChange a).obj T.toGrp).X.hom e ≫
            pullback.snd T.toGrp.X.hom a) ≫ a := by
          rw [pullback.condition]
          simp only [Category.assoc]
      _ = (s.left ≫ pullback.snd ((GroupScheme.baseChange a).obj T.toGrp).X.hom e) ≫ e ≫ a := by
          rw [show pullback.fst ((GroupScheme.baseChange a).obj T.toGrp).X.hom e ≫
              pullback.snd T.toGrp.X.hom a =
              pullback.snd ((GroupScheme.baseChange a).obj T.toGrp).X.hom e ≫ e from
            pullback.condition]
          simp only [Category.assoc]
      _ = e ≫ a := by rw [hs, Category.id_comp]
  -- the three factors
  have hdec' : (ρF.rationalMatrix g : Matrix n n F) =
      (ρF.rationalMatrix (baseChangeSectionHom e GO y₁) : Matrix n n F) *
        (ρF.rationalMatrix (rationalPoints.map
          ((GroupScheme.baseChange e).map ((GroupScheme.baseChange a).map i)) s) :
            Matrix n n F) *
        (ρF.rationalMatrix (baseChangeSectionHom e GO y₂) : Matrix n n F) := by
    rw [hdec, map_mul, map_mul, Units.val_mul, Units.val_mul]
  have h₁ : ∀ y : rationalPoints GO,
      (ρF.rationalMatrix (baseChangeSectionHom e GO y) : Matrix n n F) =
        (ρO.rationalMatrix y : Matrix n n 𝒪[F]).map alg :=
    fun y => rationalMatrix_baseChangeSectionHom ρO (CommRingCat.ofHom alg) y
  have hS : (ρF.rationalMatrix (rationalPoints.map
        ((GroupScheme.baseChange e).map ((GroupScheme.baseChange a).map i)) s) :
          Matrix n n F) = ρ.specMatrix (σ ≫ i.hom.hom.left) := by
    rw [rationalMatrix_eq_specMatrix, specMatrix_baseChange, specMatrix_baseChange]
    congr 1
    change ((s.left ≫ ((GroupScheme.baseChange e).map
      ((GroupScheme.baseChange a).map i)).hom.hom.left) ≫ pullback.fst _ e) ≫
        pullback.fst _ a = _
    simp only [σ, Category.assoc, HomScheme.baseChange_map_left_fst]
  -- the eigenvalues on the torus point
  let d : n → F := fun c => (Scheme.ΓSpecIso (CommRingCat.of F)).hom
    (characterEval (θ c) (Over.mk (Spec.map fF)) (Over.homMk σ hσ)).val
  have hEig : ∀ c, ρ.specMatrix (σ ≫ i.hom.hom.left) *ᵥ (fun j => φF (b c j)) =
      d c • (fun j => φF (b c j)) :=
    fun c => specMatrix_mulVec_of_mem_characterSpace ρ i (hθ c) fF σ hσ
  let Bm : Matrix n n L := (basisCoordinateGL b : Matrix n n L)
  let Bi : Matrix n n L := ((basisCoordinateGL b)⁻¹ : Matrix.GeneralLinearGroup n L)
  have hBi : ∀ p c, Bi p c = b c p := fun p c => by
    change ((Pi.basisFun L n).toMatrix b) p c = _
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hBiBm : Bi * Bm = 1 := by
    change ((((basisCoordinateGL b)⁻¹ * basisCoordinateGL b : Matrix.GeneralLinearGroup n L)) :
      Matrix n n L) = 1
    rw [inv_mul_cancel, Units.val_one]
  let D := ρ.specMatrix (σ ≫ i.hom.hom.left)
  have hDB : D * Bi.map φF = Bi.map φF * Matrix.diagonal d := by
    ext p c
    rw [Matrix.mul_diagonal]
    have h := congrFun (hEig c) p
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, hBi]
    rw [h, mul_comm]
  have hD : D = Bi.map φF * Matrix.diagonal d * Bm.map φF := by
    calc D = D * (Bi.map φF * Bm.map φF) := by
          rw [← Matrix.map_mul, hBiBm, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hDB]
  -- the diagonal factors at unit coordinates lie in the maximal ideal
  let P₁ : Matrix.GeneralLinearGroup n 𝒪[F] :=
    ρO.rationalMatrix y₁ * Matrix.GeneralLinearGroup.map fO (basisCoordinateGL b)⁻¹
  let P₂ : Matrix n n 𝒪[F] := (ρO.rationalMatrix y₂ : Matrix n n 𝒪[F])
  let u : n → 𝒪[F] := (Bm.map fO * P₂) *ᵥ fun j => fO (w j)
  have hmain : ∀ c, ∃ m ∈ IsLocalRing.maximalIdeal 𝒪[F],
      ((P₁ : Matrix n n 𝒪[F]).map alg *ᵥ
        (Matrix.diagonal d *ᵥ fun p => alg (u p))) c = alg m := by
    intro c
    obtain ⟨m, hm, hc⟩ := hxw c
    refine ⟨m, hm, ?_⟩
    rw [← hc]
    suffices hv : ((P₁ : Matrix n n 𝒪[F]).map alg *ᵥ
        (Matrix.diagonal d *ᵥ fun p => alg (u p))) =
        ρ.specMatrix x *ᵥ fun j => alg (fO (w j)) from congrFun hv c
    have hu : (fun p => alg (u p)) = (Bm.map fO * P₂).map alg *ᵥ fun j => alg (fO (w j)) :=
      funext fun p => RingHom.map_mulVec alg _ _ p
    rw [hu, ← hg, hdec', h₁, h₁, hS,
      show ρ.specMatrix (σ ≫ i.hom.hom.left) = Bi.map φF * Matrix.diagonal d * Bm.map φF from hD,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    change (((ρO.rationalMatrix y₁ : Matrix n n 𝒪[F]) * Bi.map fO).map alg *
      Matrix.diagonal d * (Bm.map fO * P₂).map alg) = _
    simp only [Matrix.map_mul, Matrix.map_map, φF, RingHom.coe_comp, Matrix.mul_assoc, P₂]
  obtain ⟨ν, hν⟩ := IsSplitTorus.exists_cocharacter_pairing_characterEval hT
    (Over.mk (Spec.map fF)) (Over.homMk σ hσ)
    ((localFieldOrder F).comp
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.toMonoidHom))
  refine ⟨ν, r ≫ y₂.left ≫ pullback.fst G.X.hom a, ?_, ?_⟩
  · have hy : y₂.left ≫ pullback.snd G.X.hom a = 𝟙 _ := y₂.w
    simp only [Category.assoc, pullback.condition]
    rw [← Category.assoc y₂.left, hy, Category.id_comp]
  · intro c hc
    have hunit : IsUnit (u c) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      convert hc using 1
      have hP₂ : P₂.map (IsLocalRing.residue 𝒪[F]) =
          ρ.specMatrix (r ≫ y₂.left ≫ pullback.fst G.X.hom a) := by
        rw [show r = Spec.map (CommRingCat.ofHom (IsLocalRing.residue 𝒪[F])) from rfl,
          specMatrix_comp, ← specMatrix_baseChange, ← rationalMatrix_eq_specMatrix]
        rfl
      change IsLocalRing.residue 𝒪[F] (((Bm.map fO * P₂) *ᵥ fun j => fO (w j)) c) = _
      rw [RingHom.map_mulVec, Matrix.map_mul, Matrix.map_map, hP₂]
      rfl
    obtain ⟨m, hm, hdm⟩ := exists_mem_ideal_of_mulVec_diagonal (IsLocalRing.maximalIdeal 𝒪[F])
      P₁ d u hmain c hunit
    rw [hν]
    exact one_le_localFieldOrder hm hdm

end MatrixRepresentation

end Langlands.GroupScheme
