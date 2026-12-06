import Langlands.GroupScheme.Rational.GeneralLinearProductDiagonalTorus
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.ProductFactorInclusion
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Reductive.GeneralLinearRoots
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # The roots of the diagonal torus of a general linear product -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinearProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (n : ℕ) (I : Type u) [Finite I] (R : CommRingCat.{u})

local notation "𝕋" => diagonalFactorTorus n I R
local notation "𝔻" => splitTorus.commGroupScheme (Spec R) (ULift (Fin n))
local notation "GLn" => GeneralLinear.groupScheme (Fin n) R
local notation "𝕊" => Gm (Spec R)
local notation "family" => (fun _ : I => GLn)
local notation "𝔾" => groupScheme n I R
local notation "coords" => Option (I × Fin n)

instance isAffineHom_groupScheme : IsAffineHom (𝔾).X.hom := by
  have h : IsAffineHom (pi family).X.hom := prop_pi_hom @IsAffineHom family fun _ => inferInstance
  exact prop_tensor_hom @IsAffineHom (pi family).X (𝕊).X h (isAffineHom_gm _)

/-- Projection onto a general linear factor of the product. -/
def matrixProjection (i : I) : 𝔾 ⟶ GLn :=
  fst (pi family) (𝕊).toGrp ≫ Pi.π family i

/-- The projection onto the scalar factor of the product. -/
def scalarProjection : 𝔾 ⟶ (𝕊).toGrp :=
  snd (pi family) (𝕊).toGrp

/-- The projection from the product diagonal torus to one diagonal block. -/
def diagonalBlockProjection (i : I) : 𝕋 ⟶ 𝔻 :=
  Additive.ofMul (Pi.lift (fun a : ULift.{u} (Fin n) =>
    Pi.π (fun _ : coords => (𝕊).toGrp) (some (i, a.down))))

theorem diagonalBlockProjection_comp_proj (i : I) (a : ULift.{u} (Fin n)) :
    diagonalBlockProjection n I R i ≫ splitTorus.proj (Spec R) (ULift.{u} (Fin n)) a =
      splitTorus.proj (Spec R) coords (some (i, a.down)) := by
  change Pi.lift (fun b : ULift.{u} (Fin n) =>
    Pi.π (fun _ : coords => (𝕊).toGrp) (some (i, b.down))) ≫
      Pi.π (fun _ : ULift.{u} (Fin n) => (𝕊).toGrp) a = _
  exact Pi.lift_comp_π _ _

theorem pointsEquiv_diagonalBlockProjection (T : Over (Spec R)) (s : T ⟶ (𝕋).X)
    (i : I) (a : ULift.{u} (Fin n)) :
    splitTorus.pointsEquiv (ULift.{u} (Fin n)) T
      (s ≫ (CommGroupScheme.groupHom (diagonalBlockProjection n I R i)).hom.hom) a =
        splitTorus.pointsEquiv coords T s (some (i, a.down)) := by
  rw [← splitTorus.comp_proj, ← comp_groupHom_comp, diagonalBlockProjection_comp_proj,
    splitTorus.comp_proj]

theorem diagonalFactorInclusion_matrixProjection (i : I) :
    diagonalFactorInclusion n I R ≫ matrixProjection n I R i =
      CommGroupScheme.groupHom (diagonalBlockProjection n I R i) ≫
        GeneralLinear.diagonalTorus (Fin n) R := by
  apply hom_ext_points
  intro T x
  apply (GeneralLinear.pointsEquiv (Fin n) R T).injective
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  change (pointsEquiv n I R T (x ≫ (diagonalFactorInclusion n I R).hom.hom)).1 i =
    GeneralLinear.pointsEquiv (Fin n) R T
      ((x ≫ (CommGroupScheme.groupHom (diagonalBlockProjection n I R i)).hom.hom) ≫
        (GeneralLinear.diagonalTorus (Fin n) R).hom.hom)
  rw [pointsEquiv_diagonalFactorInclusion, GeneralLinear.pointsEquiv_diagonalTorus]
  refine congrArg (GeneralLinear.diagonalTorusUnits (Fin n) _) ?_
  funext a
  exact (pointsEquiv_diagonalBlockProjection n I R T x i a).symm

private def matrixInclusion [DecidableEq I] (i : I) : GLn ⟶ 𝔾 :=
  lift (piSingle family i) (1 : GLn ⟶ (𝕊).toGrp)

private theorem matrixInclusion_matrixProjection_self [DecidableEq I] (i : I) :
    matrixInclusion n I R i ≫ matrixProjection n I R i = 𝟙 _ := by
  rw [matrixInclusion, matrixProjection, ← Category.assoc, lift_fst, piSingle_π_self]

private theorem matrixInclusion_matrixProjection_of_ne [DecidableEq I] {i j : I} (h : j ≠ i) :
    matrixInclusion n I R i ≫ matrixProjection n I R j = 0 := by
  rw [matrixInclusion, matrixProjection, ← Category.assoc, lift_fst, piSingle_π_of_ne _ h]

private theorem matrixInclusion_scalarProjection [DecidableEq I] (i : I) :
    matrixInclusion n I R i ≫ scalarProjection n I R = 0 := by
  rw [matrixInclusion, scalarProjection, lift_snd]
  rfl

section Field

variable {k : Type u} [Field k]

local notation "Rk" => CommRingCat.of k
local notation "G" => groupScheme n I Rk
local notation "T" => diagonalFactorTorus n I Rk
local notation "D" => splitTorus.commGroupScheme (Spec Rk) (ULift (Fin n))
local notation "j" => diagonalFactorInclusion n I Rk
local notation "M" => GeneralLinear.groupScheme (Fin n) Rk
local notation "S" => Gm (Spec Rk)
local notation "blocks" => (fun _ : I => M)

local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme n I _
local instance : IsAffineHom (S).X.hom := isAffineHom_gm _
local instance : Smooth (S).X.hom := smooth_gm _
local instance : Smooth (M).X.hom := GeneralLinear.smoothStatement (Fin n) Rk

private theorem targetMapLinear_ext {A : Type u} [CommRing A] [Algebra k A]
    {x y : Additive (lieKernel G A)}
    (hm : ∀ i, Lie.targetMapLinear (matrixProjection n I Rk i) A x =
      Lie.targetMapLinear (matrixProjection n I Rk i) A y)
    (hs : Lie.targetMapLinear (scalarProjection n I Rk) A x =
      Lie.targetMapLinear (scalarProjection n I Rk) A y) :
    x = y := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (productPointsEquiv (pi blocks) (S).toGrp _).injective
  apply Prod.ext
  · apply (piPointsEquiv blocks _).injective
    funext i
    rw [piPointsEquiv_apply, piPointsEquiv_apply, productPointsEquiv_fst, productPointsEquiv_fst,
      Category.assoc, Category.assoc, ← Grp.fst_hom_hom, ← Grp.comp_hom_hom]
    exact congrArg (fun z : Additive (lieKernel M A) => z.toMul.val) (hm i)
  · exact congrArg (fun z : Additive (lieKernel (S).toGrp A) => z.toMul.val) hs

private theorem targetMapLinear_id_apply {H : GroupScheme (Spec Rk)} [IsAffineHom H.X.hom]
    {A : Type u} [CommRing A] [Algebra k A] (x : Additive (lieKernel H A)) :
    Lie.targetMapLinear (𝟙 H) A x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.comp_id _

private theorem targetMapLinear_zero_apply {H L : GroupScheme (Spec Rk)}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom]
    {A : Type u} [CommRing A] [Algebra k A] (x : Additive (lieKernel H A)) :
    Lie.targetMapLinear (0 : H ⟶ L) A x = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact MonObj.comp_one _

private theorem scalarProjection_weight_eq_zero (χ : characterLattice T) (hχ : χ ≠ 0)
    {X : Additive (lieKernel (S).toGrp k)}
    (hX : X ∈ weightSpace (j ≫ scalarProjection n I Rk) χ) : X = 0 := by
  apply Submodule.disjoint_def.mp (weightSpace_disjoint (isSplitTorus_splitTorus coords)
    (j ≫ scalarProjection n I Rk) hχ) X hX
  rw [weightSpace_zero_eq_top_of_isCentral _
    (isCentral_to_commGroupScheme (j ≫ scalarProjection n I Rk))]
  trivial

set_option maxHeartbeats 1600000 in
/-- The nonzero adjoint weights of the product are detected by the matrix projections. -/
theorem mem_roots_diagonalFactorInclusion_iff_projection (χ : characterLattice T) :
    χ ∈ roots j ↔ ∃ i, χ ∈ roots (j ≫ matrixProjection n I Rk i) := by
  classical
  constructor
  · intro hχ
    obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
    have hs := scalarProjection_weight_eq_zero n I χ hχ.1
      (lieKernelHomLinear_mem_weightSpace (scalarProjection n I Rk) j χ hX)
    by_contra hn
    apply hX0
    apply targetMapLinear_ext n I
    · intro i
      rw [LinearMap.map_zero]
      have hbot : weightSpace (j ≫ matrixProjection n I Rk i) χ = ⊥ :=
        not_not.mp fun hb => hn ⟨i, hχ.1, hb⟩
      have hm := lieKernelHomLinear_mem_weightSpace (matrixProjection n I Rk i) j χ hX
      rwa [hbot, Submodule.mem_bot] at hm
    · rw [LinearMap.map_zero]
      exact hs
  · rintro ⟨i, hχ⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
    let m := matrixInclusion n I Rk i
    let X := Lie.targetMapLinear m k x
    have Xproj : Lie.targetMapLinear (matrixProjection n I Rk i) k X = x := by
      rw [show X = Lie.targetMapLinear m k x from rfl, ← LinearMap.comp_apply,
        ← Lie.targetMapLinear_comp, matrixInclusion_matrixProjection_self, targetMapLinear_id_apply]
    have hX0 : X ≠ 0 := by
      intro h
      rw [h, LinearMap.map_zero] at Xproj
      exact hx0 Xproj.symm
    have hX : X ∈ weightSpace j χ := by
      intro A _ _ t
      have project {H : GroupScheme (Spec Rk)} [IsAffineHom H.X.hom] (p : G ⟶ H) :
          Lie.targetMapLinear p A (adjoint G A (t ≫ (j).hom.hom)
            (lieKernelMapLinear G (Algebra.ofId Rk A) X)) =
            adjoint H A (t ≫ (j ≫ p).hom.hom)
              (lieKernelMapLinear H (Algebra.ofId Rk A) (Lie.targetMapLinear p k X)) := by
        rw [lieKernelHomLinear_adjoint, lieKernelHomLinear_map, Grp.comp_hom_hom, Category.assoc]
      apply targetMapLinear_ext n I
      · intro l
        let p := matrixProjection n I Rk l
        change Lie.targetMapLinear p A _ = Lie.targetMapLinear p A _
        rw [project, LinearMap.map_smul, lieKernelHomLinear_map]
        by_cases hl : l = i
        · subst l
          rw [Xproj]
          exact hx A t
        · have hz : Lie.targetMapLinear p k X = 0 := by
            rw [show X = Lie.targetMapLinear m k x from rfl, ← LinearMap.comp_apply,
              ← Lie.targetMapLinear_comp, matrixInclusion_matrixProjection_of_ne _ _ _ hl,
              targetMapLinear_zero_apply]
          simp only [hz, LinearMap.map_zero, smul_zero]
      · rw [project, LinearMap.map_smul, lieKernelHomLinear_map]
        have hz : Lie.targetMapLinear (scalarProjection n I Rk) k X = 0 := by
          rw [show X = Lie.targetMapLinear m k x from rfl, ← LinearMap.comp_apply,
            ← Lie.targetMapLinear_comp, matrixInclusion_scalarProjection, targetMapLinear_zero_apply]
        simp only [hz, LinearMap.map_zero, smul_zero]
    exact ⟨hχ.1, fun hbot => hX0 (by simpa only [hbot, Submodule.mem_bot] using hX)⟩

/-- Every root is pulled back from a single general linear factor. -/
theorem mem_roots_diagonalFactorInclusion (χ : characterLattice T) :
    χ ∈ roots j ↔ χ ≠ 0 ∧ ∃ (i : I) (ψ : characterLattice D),
      ψ ∈ roots (GeneralLinear.diagonalTorus (Fin n) Rk) ∧
        diagonalBlockProjection n I Rk i ≫ ψ = χ := by
  rw [mem_roots_diagonalFactorInclusion_iff_projection]
  constructor
  · rintro ⟨i, hi⟩
    rw [diagonalFactorInclusion_matrixProjection] at hi
    obtain ⟨hn, ψ, hψ, he⟩ := (mem_roots_comp_iff (isSplitTorus_splitTorus _)
      (isSplitTorus_splitTorus _) _ _ _).mp hi
    exact ⟨hn, i, ψ, hψ, he⟩
  · rintro ⟨hn, i, ψ, hψ, he⟩
    refine ⟨i, ?_⟩
    rw [diagonalFactorInclusion_matrixProjection]
    exact (mem_roots_comp_iff (isSplitTorus_splitTorus _) (isSplitTorus_splitTorus _)
      _ _ _).mpr ⟨hn, ψ, hψ, he⟩

private theorem characterLatticeEquiv_proj (J : Type u) [Finite J] [DecidableEq J] (a : J) :
    splitTorus.characterLatticeEquiv k J (splitTorus.proj (Spec Rk) J a) =
      Pi.single a 1 := by
  funext b
  change gmEndEquiv k (splitTorus.single (Spec Rk) J b ≫ splitTorus.proj (Spec Rk) J a) =
    (Pi.single a (1 : ℤ) : J → ℤ) b
  rw [splitTorus.single_comp_proj]
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl, gmEndEquiv_id, Pi.single_eq_same]
  · rw [ite_eq_right h, AddEquiv.map_zero, Pi.single_eq_of_ne h]

/-- The root character comparing two entries of a single diagonal block. -/
def matrixRootCharacter (i : I) (a b : Fin n) : characterLattice T :=
  splitTorus.proj (Spec Rk) coords (some (i, a)) -
    splitTorus.proj (Spec Rk) coords (some (i, b))

open Classical in
/-- In the split character lattice, a matrix root is the difference of the two
corresponding coordinate vectors. -/
theorem characterLatticeEquiv_matrixRootCharacter (i : I) (a b : Fin n) :
    splitTorus.characterLatticeEquiv k coords (matrixRootCharacter n I (k := k) i a b) =
      Pi.single (some (i, a)) 1 - Pi.single (some (i, b)) 1 := by
  simp only [matrixRootCharacter, AddEquiv.map_sub, characterLatticeEquiv_proj]

private theorem matrixRootCharacter_pullback (i : I) (a b : Fin n) :
    diagonalBlockProjection n I Rk i ≫
      (splitTorus.proj (Spec Rk) (ULift.{u} (Fin n)) ⟨a⟩ -
        splitTorus.proj (Spec Rk) (ULift.{u} (Fin n)) ⟨b⟩) =
      matrixRootCharacter n I (k := k) i a b := by
  simp only [Preadditive.comp_sub, diagonalBlockProjection_comp_proj, matrixRootCharacter]

/-- The roots of the product diagonal torus are exactly the matrix roots within
individual blocks. -/
theorem mem_roots_diagonalFactorInclusion_iff (χ : characterLattice T) :
    χ ∈ roots j ↔ ∃ (i : I) (a b : Fin n), a ≠ b ∧ χ = matrixRootCharacter n I i a b := by
  rw [mem_roots_diagonalFactorInclusion]
  constructor
  · rintro ⟨_, i, ψ, hψ, rfl⟩
    rw [GeneralLinear.roots_diagonalTorus] at hψ
    obtain ⟨a, b, hab, hψ⟩ := hψ
    have hψ' : ψ = splitTorus.proj (Spec Rk) (ULift.{u} (Fin n)) ⟨a⟩ -
        splitTorus.proj (Spec Rk) (ULift.{u} (Fin n)) ⟨b⟩ := by
      apply (splitTorus.characterLatticeEquiv k (ULift.{u} (Fin n))).injective
      simpa only [AddEquiv.map_sub, characterLatticeEquiv_proj] using hψ
    refine ⟨i, a, b, hab, ?_⟩
    rw [hψ']
    exact matrixRootCharacter_pullback n I i a b
  · rintro ⟨i, a, b, hab, rfl⟩
    refine ⟨?_, i, _, ?_, matrixRootCharacter_pullback n I i a b⟩
    · intro h
      classical
      have hcoord := characterLatticeEquiv_matrixRootCharacter n I (k := k) i a b
      rw [h, AddEquiv.map_zero] at hcoord
      have hne : (some (i, b) : coords) ≠ some (i, a) := by simpa using hab.symm
      have hval := congrFun hcoord (some (i, a))
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm,
        sub_zero, zero_ne_one] at hval
    · rw [GeneralLinear.roots_diagonalTorus]
      exact ⟨a, b, hab, by simp only [AddEquiv.map_sub, characterLatticeEquiv_proj]⟩

end Field

end Langlands.GroupScheme.GeneralLinearProduct
