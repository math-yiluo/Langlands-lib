import Langlands.Geometry.Building.KPMoyPrasadRootLattice
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationProof

/-! # Representatives of the projected root congruence comparison -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {M : IntegralModel R K G} {N : IntegralModel R K H} {f : G ⟶ H}

/-- A model homomorphism sends the scaled tangent lattice to the scaled
tangent lattice. -/
theorem Hom.map_lieLatticeAt_le (φ : M.Hom N f) (n : ℕ+) :
    (M.lieLatticeAt n).map (GenericLie.map R f) ≤ N.lieLatticeAt n := by
  let I : Ideal R := IsLocalRing.maximalIdeal R ^ (n : ℕ)
  calc
    (M.lieLatticeAt n).map (GenericLie.map R f) =
        I • M.lieLattice.map (GenericLie.map R f) :=
      Submodule.map_smul'' I M.lieLattice _
    _ ≤ N.lieLatticeAt n := smul_mono_right I φ.map_lieLattice_le

/-- A representative of the congruence comparison transports under the
differential of a model homomorphism. -/
theorem Hom.congruenceLieHom_eq_mk_of_eq_mk (φ : M.Hom N f) (hM : M.IsSmooth)
    (hN : N.IsSmooth) {n m : ℕ+} (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (g : M.congruenceSubgroupAt n) (X : M.lieLatticeAt n)
    (hX : M.congruenceLieHom hM hnm hm g = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    ∃ Y : N.lieLatticeAt n, (Y : GenericLie R H) = GenericLie.map R f X ∧
      N.congruenceLieHom hN hnm hm (φ.congruenceSubgroupMap n g) =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y) := by
  let Y : N.lieLatticeAt n := ⟨GenericLie.map R f X, φ.map_lieLatticeAt_le n ⟨X, X.2, rfl⟩⟩
  refine ⟨Y, rfl, ?_⟩
  have h := DFunLike.congr_fun (φ.congruenceLieHom_naturality hM hN hnm hm) g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hX] at h
  exact h

/-- Projecting the congruence comparison preserves a chosen representative. -/
theorem truncatedCongruenceLieHom_eq_mk_of_eq_mk {P : IntegralModel R K G}
    (hM : M.IsSmooth) {n m : ℕ+}
    (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : M.lieLatticeAt m ≤ P.lieLatticeAt n)
    (g : M.congruenceSubgroupAt n) (X : M.lieLatticeAt n)
    (hX : M.congruenceLieHom hM hnm hm g = Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    (truncatedCongruenceLieHom hM hnm hm hL :
      M.congruenceSubgroupAt n →* Multiplicative
        ((M.lieLatticeAt n).toAddSubgroup ⧸
          (P.lieLatticeAt n).toAddSubgroup.addSubgroupOf (M.lieLatticeAt n).toAddSubgroup)) g =
      Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
  change truncatedCongruenceLieHom hM hnm hm hL g =
    Multiplicative.ofAdd (Submodule.Quotient.mk X)
  apply Multiplicative.toAdd.injective
  refine (truncatedCongruenceLieHom_apply hM hnm hm hL g).trans ?_
  refine (congrArg (fun q => Submodule.factor (Submodule.comap_mono hL)
    (Multiplicative.toAdd q)) hX).trans ?_
  exact Submodule.factor_mk _ X

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building

namespace MoyPrasadHom

variable {V : Type u} [AddCommGroup V] {L M : AddSubgroup V}

/-- Two chosen lifts give the same comparison value exactly when their
difference belongs to the denominator. -/
theorem mk_eq_mk_iff (X Y : L) :
    (Multiplicative.ofAdd (QuotientAddGroup.mk X) :
        Multiplicative (L ⧸ M.addSubgroupOf L)) =
      Multiplicative.ofAdd (QuotientAddGroup.mk Y) ↔ (X : V) - (Y : V) ∈ M := by
  rw [Multiplicative.ofAdd.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem]
  rfl

variable {Γ : Type u} [Group Γ] {P Q : Subgroup Γ}

/-- A coordinate whose multiplication defect lies in the denominator
induces a homomorphism to the additive depth quotient. -/
def ofCoordinate (θ : P → L)
    (hθ : ∀ g h : P, (θ (g * h) : V) - ((θ g : V) + θ h) ∈ M) :
    MoyPrasadHom P L M where
  toFun g := Multiplicative.ofAdd (QuotientAddGroup.mk (θ g))
  map_one' := by
    have h := hθ 1 1
    rw [mul_one, ← neg_sub, add_sub_cancel_left] at h
    change Multiplicative.ofAdd (QuotientAddGroup.mk (θ 1)) = 1
    rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact (M.neg_mem_iff).mp h
  map_mul' g h := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add, mk_eq_mk_iff]
    exact hθ g h

/-- The coordinate quotient inherits surjectivity from the coordinate. -/
theorem ofCoordinate_surjective (θ : P → L)
    (hθ : ∀ g h : P, (θ (g * h) : V) - ((θ g : V) + θ h) ∈ M)
    (hs : Function.Surjective θ) : Function.Surjective (ofCoordinate θ hθ) := by
  intro z
  obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd z)
  obtain ⟨g, rfl⟩ := hs Y
  exact ⟨g, congrArg Multiplicative.ofAdd hY⟩

/-- The kernel of the coordinate comparison is the preimage of the
denominator lattice. -/
theorem ofCoordinate_ker (θ : P → L)
    (hθ : ∀ g h : P, (θ (g * h) : V) - ((θ g : V) + θ h) ∈ M)
    (hk : ∀ g : P, (θ g : V) ∈ M ↔ (g : Γ) ∈ Q) :
    (ofCoordinate θ hθ).ker = Q.subgroupOf P := by
  ext g
  change Multiplicative.ofAdd (QuotientAddGroup.mk (θ g)) = 1 ↔ (g : Γ) ∈ Q
  rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, hk]

end MoyPrasadHom

/-- A positive congruence level is at most its double. -/
theorem congruenceLevel_le_double (n : ℕ+) : n ≤ n + n := by
  change (n : ℕ) ≤ ((n + n : ℕ+) : ℕ)
  rw [PNat.add_coe]
  exact Nat.le_add_right _ _

/-- The double congruence level satisfies the square-zero bound. -/
theorem congruenceDoubleLevel_bound (n : ℕ+) : ((n + n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
  rw [PNat.add_coe, two_mul]

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

set_option backward.isDefEq.respectTransparency true in
/-- A representative before projection is also a representative after
projection to the depth quotient. -/
theorem MoyPrasadRootCongruenceData.hom_eq_mk
    {a : B.IndivisibleRoot} {r s : ℝ≥0}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (g : D.source.congruenceSubgroupAt D.n) (X : D.source.lieLatticeAt D.n)
    (hX : D.source.congruenceLieHom D.source_smooth
      (congruenceLevel_le_double D.n) (congruenceDoubleLevel_bound D.n) g =
      Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    D.hom B x g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
  unfold MoyPrasadRootCongruenceData.hom
  apply IntegralModel.truncatedCongruenceLieHom_eq_mk_of_eq_mk
  with_reducible_and_instances exact hX

/-- Both model lattices map onto the intersections used by the comparison. -/
theorem MoyPrasadRootCongruenceData.lie_images
    {a : B.IndivisibleRoot} {r s : ℝ≥0}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j) :
    (D.source.lieLatticeAt D.n).map (GenericLie.map O j) = B.moyPrasadRootBlockLie hT x a r ∧
    (D.denominator.lieLatticeAt D.n).map (GenericLie.map O j) =
      B.moyPrasadRootBlockLie hT x a s :=
  ⟨B.map_lieLatticeAt_eq_moyPrasadRootBlockLie hT x a r hj D.source D.source_smooth
      D.n D.source_congruence,
    B.map_lieLatticeAt_eq_moyPrasadRootBlockLie hT x a s hj D.denominator D.denominator_smooth
      D.n D.denominator_congruence⟩

/-- The representative square follows by computing one lift for each source
point. Changing the lift changes its ambient image by a denominator vector. -/
theorem MoyPrasadRootCongruenceData.commutes_of_representatives
    {a : B.IndivisibleRoot} {r s : ℝ≥0}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (φ : B.MoyPrasadRootHom hT x a r s)
    (hφ : ∀ (g : D.source.congruenceSubgroupAt D.n) (g' : B.rootBlockSubgroup x r a.1),
      (g' : rationalPoints H) = rationalPoints.map j g →
      ∃ (X : D.source.lieLatticeAt D.n) (Y : B.moyPrasadRootBlockLie hT x a r),
        (Y : GenericLie O H) = GenericLie.map O j X ∧
        D.hom B x g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
        φ g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y)) :
    MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
      (D.hom B x) φ := by
  intro g g' hg X Y hY hX
  obtain ⟨X', Y', hY', hX', hφ'⟩ := hφ g g' hg
  rw [hφ']
  apply (MoyPrasadHom.mk_eq_mk_iff _ _).2
  have hd := (MoyPrasadHom.mk_eq_mk_iff X' X).1 (hX'.symm.trans hX)
  change (Y' : GenericLie O H) - (Y : GenericLie O H) ∈ B.moyPrasadRootBlockLie hT x a s
  change (Y : GenericLie O H) = GenericLie.map O j X at hY
  rw [hY', hY, ← map_sub, ← (D.lie_images B hT x hj).2]
  exact ⟨_, hd, rfl⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
/-- A representative calculation in a smooth model with the same integral
point image verifies the square in the given congruence presentation. -/
theorem MoyPrasadRootCongruenceData.commutes_of_model_evaluation
    {a : B.IndivisibleRoot} {r s : ℝ≥0}
    {U V : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]
    {j : U ⟶ H} {k : V ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    (hk : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy k)
    (P : IntegralModel O K V) (hP : P.IsSmooth)
    (hpts : P.integralPoints.map (rationalPoints.map k) =
      D.source.integralPoints.map (rationalPoints.map j))
    (φ : B.MoyPrasadRootHom hT x a r s)
    (hφ : ∀ (g : P.congruenceSubgroupAt D.n) (g' : B.rootBlockSubgroup x r a.1),
      (g' : rationalPoints H) = rationalPoints.map k g →
      ∃ (X : P.lieLatticeAt D.n) (Y : B.moyPrasadRootBlockLie hT x a r),
        (Y : GenericLie O H) = GenericLie.map O k X ∧
        P.congruenceLieHom hP (congruenceLevel_le_double D.n) (congruenceDoubleLevel_bound D.n) g =
          Multiplicative.ofAdd (Submodule.Quotient.mk X) ∧
        φ g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y)) :
    MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
      (D.hom B x) φ := by
  let e := hk.isoOfIsRepresentedBy hj
  have he : e.hom ≫ j = k := hk.isoOfIsRepresentedBy_hom_comp hj
  have hinv : e.inv ≫ k = j := by rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  obtain ⟨f⟩ := exists_modelHom_of_integralPoints_map_le hj.1 e.hom he hP hpts.le
  obtain ⟨f'⟩ := exists_modelHom_of_integralPoints_map_le hk.1 e.inv hinv D.source_smooth hpts.ge
  apply D.commutes_of_representatives B hT x hj φ
  intro g g' hg
  let g₀ := f'.congruenceSubgroupMap D.n g
  have hg₀ : (g' : rationalPoints H) = rationalPoints.map k g₀ :=
    hg.trans (congrArg (fun l : U ⟶ H => rationalPoints.map l g.val) hinv.symm)
  obtain ⟨X₀, Y, hY, hX₀, hφ'⟩ := hφ g₀ g' hg₀
  obtain ⟨X, hX, hrep⟩ := f.congruenceLieHom_eq_mk_of_eq_mk
    (n := D.n) (m := D.n + D.n) hP D.source_smooth
    (congruenceLevel_le_double D.n) (congruenceDoubleLevel_bound D.n) g₀ X₀
    (by with_reducible_and_instances exact hX₀)
  have hgg : f.congruenceSubgroupMap D.n g₀ = g := by
    apply Subtype.ext
    apply hj.1.right_cancellation
    change rationalPoints.map (e.hom ≫ j) (g₀ : rationalPoints V) =
      rationalPoints.map j (g : rationalPoints U)
    rw [he, ← hg₀, hg]
  rw [hgg] at hrep
  refine ⟨X, Y, ?_, D.hom_eq_mk B x g X hrep, hφ'⟩
  rw [hY, hX, ← GenericLie.map_comp, he]

/-- One admissible presentation determines the map on the whole block. -/
theorem MoyPrasadRootCongruenceData.comparison_unique
    {a : B.IndivisibleRoot} {r s : ℝ≥0}
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    (hj : (RelativeRoot.subgroup B.i a.1).IsRepresentedBy j)
    {φ ψ : B.MoyPrasadRootHom hT x a r s}
    (hφ : B.IsMoyPrasadRootHom hT x a φ) (hψ : B.IsMoyPrasadRootHom hT x a ψ) :
    ψ = φ := by
  apply MonoidHom.ext
  intro g'
  have hg' : (g' : rationalPoints H) ∈ (D.source.congruenceSubgroupAt D.n).map
      (rationalPoints.map j) :=
    (SetLike.ext_iff.mp D.source_congruence _).2 g'.2
  obtain ⟨g, hg, he⟩ := hg'
  let g₁ : D.source.congruenceSubgroupAt D.n := ⟨g, hg⟩
  obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (D.hom B x g₁))
  have hX' : D.hom B x g₁ = Multiplicative.ofAdd (QuotientAddGroup.mk X) :=
    (congrArg Multiplicative.ofAdd hX).symm
  let Y : B.moyPrasadRootBlockLie hT x a r :=
    ⟨GenericLie.map O j X, by rw [← (D.lie_images B hT x hj).1]; exact ⟨X, X.2, rfl⟩⟩
  exact ((hψ.1 U j hj D).2.2 g₁ g' he.symm X Y rfl hX').trans
    (((hφ.1 U j hj D).2.2 g₁ g' he.symm X Y rfl hX').symm)

end MaximalUnramified.BuildingData
end Langlands.Geometry.Building
