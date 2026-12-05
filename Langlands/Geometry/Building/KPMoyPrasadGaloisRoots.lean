import Langlands.Geometry.Building.KPMoyPrasadGaloisProduct
import Langlands.Geometry.Building.KPUnramifiedRootBlockGaloisProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof

/-! # Coefficient conjugation on the root blocks of the product comparison

Suppose the specified comparison on the root block of every indivisible root `a` is computed
on each factorization `g = v w`, with `v ∈ U_{a,x,r}` and `w ∈ U_{2a,x,r}`, by the class of
`θ_a(v) + θ'_a(w)`. Here `θ_a` is a block vector coordinate and `θ'_a` is characterized by the
infinitesimal torus commutator. Then coefficient conjugation by `σ ∈ Aut(K/F)` carries such a
representative at `a` to one at `σ a`, and the product comparison has compatible representatives
on every root block. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] GenericLie.instIsScalarTower

section Transport

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (σ : K ≃ₐ[k] K)

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "T_K" =>
  CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i
local notation "ρ" => characterLattice.galoisRepresentation k K T σ

local instance galoisRootsBaseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- Coefficient conjugation permutes the indivisible relative roots. -/
theorem galoisRepresentation_mem_indivisibleRoots {a : characterLattice T_K}
    (ha : a ∈ indivisibleRoots i_K) : ρ a ∈ indivisibleRoots i_K := by
  refine ⟨(mem_roots_galois_iff k K i σ a).mpr ha.1, ?_⟩
  intro c hc m hm heq
  apply ha.2 (characterLattice.galoisRepresentation k K T σ⁻¹ c)
    ((mem_roots_galois_iff k K i σ⁻¹ c).mpr hc) m hm
  have he := congrArg (characterLattice.galoisRepresentation k K T σ⁻¹) heq
  rw [map_nsmul, Representation.inv_self_apply] at he
  exact he

set_option maxHeartbeats 3200000 in
/-- Coefficient conjugation carries a block vector coordinate at `a` to one at `σ a`. -/
theorem blockVectorLie_galois_eq [Smooth (G_K).X.hom] (hT : IsSplitTorus (T_K).toGrp)
    (R : Type u) [CommRing R] [Algebra R K] {a b : characterLattice T_K}
    (hb : ρ a = b) (hb₀ : b ≠ 0) (hhigh : HasNoHigherRoots i_K (2 • b))
    {θa θb : rationalPoints G_K → GenericLie R G_K}
    (hθa : IsBlockVectorLie i_K a R θa) (hθb : IsBlockVectorLie i_K b R θb)
    {g : rationalPoints G_K} (hg : g ∈ rootGroupPoints i_K a)
    (hg' : rationalConjugate k K G σ g ∈ rootGroupPoints i_K b) :
    Lie.baseChangeGaloisEquiv k K G σ (GenericLie.equiv R G_K (θa g)) =
      GenericLie.equiv R G_K (θb (rationalConjugate k K G σ g)) := by
  subst b
  obtain ⟨hX, hpX⟩ := hθa.2.2 g hg
  obtain ⟨hY, hpY⟩ := hθb.2.2 _ hg'
  exact IsTorusCommutatorTangent.galois_eq_of_double k K G i σ hT hb₀ hhigh
    (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩) hpX hpY

/-- Coefficient conjugation carries a tangent with the unmodified torus commutator property
at `a` to the one at `σ a`. -/
theorem rootTangent_galois_eq_of_bot (hT : IsSplitTorus (T_K).toGrp)
    (R : Type u) [CommRing R] [Algebra R K] {a b : characterLattice T_K}
    (hb : ρ a = b) (hb₀ : b ≠ 0) {g : rationalPoints G_K} {X Y : GenericLie R G_K}
    (hX : IsTorusCommutatorTangent i_K a ⊥ g (GenericLie.equiv R G_K X))
    (hY : IsTorusCommutatorTangent i_K b ⊥ (rationalConjugate k K G σ g)
      (GenericLie.equiv R G_K Y)) :
    Lie.baseChangeGaloisEquiv k K G σ (GenericLie.equiv R G_K X) =
      GenericLie.equiv R G_K Y := by
  subst b
  exact IsTorusCommutatorTangent.galois_eq_of_bot k K G i σ hT hb₀ hX hY

end Transport

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

local notation "O" => fixedFieldIntegers F

/-- An element of the root block `U_{a,x,t} U_{2a,x,t}` is a product of its two factors. -/
theorem exists_mul_eq_of_mem_rootBlockSubgroup (B : BuildingData F H) (x : B.Apartment)
    (t : ℝ≥0) (a : relativeRoots B.i) {g : rationalPoints H}
    (hg : g ∈ B.rootBlockSubgroup x t a) :
    ∃ v ∈ B.filtration x a.val t, ∃ w ∈ B.apartment.doubleFiltration x a.val t, v * w = g := by
  rw [B.rootBlockSubgroup_eq_filtrationBlockSubgroup x t a] at hg
  exact hg

/-- A product of the two factors lies in the root block `U_{a,x,t} U_{2a,x,t}`. -/
theorem mul_mem_rootBlockSubgroup (B : BuildingData F H) (x : B.Apartment) (t : ℝ≥0)
    (a : relativeRoots B.i) {v w : rationalPoints H} (hv : v ∈ B.filtration x a.val t)
    (hw : w ∈ B.apartment.doubleFiltration x a.val t) :
    v * w ∈ B.rootBlockSubgroup x t a := by
  rw [B.rootBlockSubgroup_eq_filtrationBlockSubgroup x t a]
  exact ⟨v, hv, w, hw, rfl⟩

/-- The doubled-root factor of a root block lies in the root group of `2 a`. -/
theorem doubleFiltration_le_rootGroupPoints (B : BuildingData F H) (x : B.Apartment)
    (a : characterLattice B.S) (t : ℝ) :
    B.apartment.doubleFiltration x a t ≤ rootGroupPoints B.i (2 • a) := by
  by_cases h : 2 • a ∈ relativeRoots B.i
  · rw [B.apartment.doubleFiltration_of_mem x a t h]
    exact B.apartment.filtration_le_rootGroupPoints x _ t
  · rw [B.apartment.doubleFiltration_of_not_mem x a t h]
    exact bot_le

set_option maxHeartbeats 400000 in
/-- A representative formula for the specified comparison on a root block, through a block
vector coordinate and a doubled-root coordinate, is also a formula for the product
comparison on the factorizations of its elements. -/
theorem IsMoyPrasadProductHom.exists_root_formula {B : BuildingData F H}
    {hT : IsTorus B.centralizer.Z} {x : B.Apartment} {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s}
    {hs : s ≤ 2 * r} {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ) (a : B.IndivisibleRoot)
    (hform : ∀ ρ : B.MoyPrasadRootHom hT x a r s, B.IsMoyPrasadRootHom hT x a ρ →
      ∃ θ θW : rationalPoints H → GenericLie O H,
        IsBlockVectorLie B.i a.1.val O θ ∧
        (∀ w ∈ B.apartment.doubleFiltration x a.1.val r,
          IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv O H (θW w))) ∧
        ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H),
          v ∈ B.filtration x a.1.val r →
          ∀ w ∈ B.apartment.doubleFiltration x a.1.val r, v * w = g →
          ∃ hX : θ v + θW w ∈ B.moyPrasadRootBlockLie hT x a r,
            ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk
              (⟨_, hX⟩ : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup))) :
    ∃ θ θW : rationalPoints H → GenericLie O H,
      IsBlockVectorLie B.i a.1.val O θ ∧
      (∀ w ∈ B.apartment.doubleFiltration x a.1.val r,
        IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv O H (θW w))) ∧
      ∀ (g : B.minimalCongruentMoyPrasad hT x r) (v : rationalPoints H),
        v ∈ B.filtration x a.1.val r →
        ∀ w ∈ B.apartment.doubleFiltration x a.1.val r, v * w = g →
        ∃ hX : θ v + θW w ∈ B.moyPrasadDepthLie hT x r,
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk
            (⟨_, hX⟩ : (B.moyPrasadDepthLie hT x r).toAddSubgroup)) := by
  refine (hφ.2 a).elim fun ρ hρ => (hform ρ hρ.1).elim fun θ h => h.elim fun θW h =>
    ⟨θ, θW, h.1, h.2.1, fun g v hv w hw hvw => ?_⟩
  have hg : (g : rationalPoints H) ∈ B.rootBlockSubgroup x r a.1 := by
    rw [← hvw]
    exact B.mul_mem_rootBlockSubgroup x r a.1 hv hw
  refine (h.2.2 ⟨g, hg⟩ v hv w hw hvw).elim fun hX he => ?_
  have hX' : θ v + θW w ∈ B.moyPrasadDepthLie hT x r := (Submodule.mem_inf.mp hX).1
  exact ⟨hX', hρ.2 ⟨g, hg⟩ g rfl ⟨_, hX⟩ ⟨_, hX'⟩ rfl he⟩

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (L : t.ApartmentLift)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The coefficient conjugate `σ a` of an indivisible relative root of the lifted
apartment. -/
def galoisIndivisibleRoot (σ : K ≃ₐ[F] K) (a : L.buildingData.IndivisibleRoot) :
    L.buildingData.IndivisibleRoot :=
  ⟨⟨characterLattice.galoisRepresentation F K t.T σ a.1.val,
      (galoisRepresentation_mem_indivisibleRoots F K t.iT σ a.property).1⟩,
    galoisRepresentation_mem_indivisibleRoots F K t.iT σ a.property⟩

theorem galoisIndivisibleRoot_val (σ : K ≃ₐ[F] K) (a : L.buildingData.IndivisibleRoot) :
    ((L.galoisIndivisibleRoot σ a).1 : characterLattice L.buildingData.S) =
      characterLattice.galoisRepresentation F K t.T σ a.1.val :=
  rfl

/-- Coefficient conjugation carries `U_{a, e y, v}` into `U_{σ a, e y, v}`. -/
theorem rationalConjugate_mem_filtration_galoisIndivisibleRoot (σ : K ≃ₐ[F] K)
    (y : P.Apartment) (a : L.buildingData.IndivisibleRoot) (v : ℝ)
    {z : rationalPoints (baseChanged F K G)}
    (hz : z ∈ L.buildingData.filtration (L.e y) a.1.val v) :
    rationalConjugate F K G σ z ∈
      L.buildingData.filtration (L.e y) (L.galoisIndivisibleRoot σ a).1.val v :=
  L.rationalConjugate_mem_filtration σ y a.1.val v z hz

set_option maxHeartbeats 1600000 in
/-- Coefficient conjugation carries `U_{2a, e y, v}` into `U_{2σa, e y, v}`. -/
theorem rationalConjugate_mem_doubleFiltration (σ : K ≃ₐ[F] K) (y : P.Apartment)
    (a : L.buildingData.IndivisibleRoot) (v : ℝ) {w : rationalPoints (baseChanged F K G)}
    (hw : w ∈ L.buildingData.apartment.doubleFiltration (L.e y) a.1.val v) :
    rationalConjugate F K G σ w ∈
      L.buildingData.apartment.doubleFiltration (L.e y)
        (L.galoisIndivisibleRoot σ a).1.val v := by
  have hb₂ : characterLattice.galoisRepresentation F K t.T σ ((2 : ℕ) • a.1.val) =
      (2 : ℕ) • (L.galoisIndivisibleRoot σ a).1.val :=
    (characterLattice.galoisRepresentation F K t.T σ).toAddMonoidHom.map_nsmul 2 a.1.val
  by_cases h₂ : 2 • a.1.val ∈ relativeRoots L.buildingData.i
  · have h₂' : 2 • (L.galoisIndivisibleRoot σ a).1.val ∈ relativeRoots L.buildingData.i := by
      rw [← hb₂]
      exact (mem_roots_galois_iff F K t.iT σ (2 • a.1.val)).mpr h₂
    rw [L.buildingData.apartment.doubleFiltration_of_mem _ _ _ h₂] at hw
    rw [L.buildingData.apartment.doubleFiltration_of_mem _ _ _ h₂', ← hb₂]
    exact L.rationalConjugate_mem_filtration σ y _ v w hw
  · rw [L.buildingData.apartment.doubleFiltration_of_not_mem _ _ _ h₂, Subgroup.mem_bot] at hw
    rw [hw, map_one]
    exact Subgroup.one_mem _

set_option maxHeartbeats 1600000 in
/-- Coefficient conjugation of the two root-block coordinates at `a` gives the coordinates
at `σ a`. -/
theorem galois_rootCoordinates_eq (σ : K ≃ₐ[F] K) (y : P.Apartment)
    (a : L.buildingData.IndivisibleRoot) (r : ℝ)
    {θa θWa θb θWb : rationalPoints (baseChanged F K G) → GenericLie O (baseChanged F K G)}
    (hθa : IsBlockVectorLie L.buildingData.i a.1.val O θa)
    (hθb : IsBlockVectorLie L.buildingData.i (L.galoisIndivisibleRoot σ a).1.val O θb)
    (hWa : ∀ w ∈ L.buildingData.apartment.doubleFiltration (L.e y) a.1.val r,
      IsTorusCommutatorTangent L.buildingData.i (2 • a.1.val) ⊥ w
        (GenericLie.equiv O (baseChanged F K G) (θWa w)))
    (hWb : ∀ w ∈ L.buildingData.apartment.doubleFiltration (L.e y)
        (L.galoisIndivisibleRoot σ a).1.val r,
      IsTorusCommutatorTangent L.buildingData.i (2 • (L.galoisIndivisibleRoot σ a).1.val) ⊥ w
        (GenericLie.equiv O (baseChanged F K G) (θWb w)))
    {v w : rationalPoints (baseChanged F K G)}
    (hv : v ∈ L.buildingData.filtration (L.e y) a.1.val r)
    (hw : w ∈ L.buildingData.apartment.doubleFiltration (L.e y) a.1.val r) :
    θb (rationalConjugate F K G σ v) + θWb (rationalConjugate F K G σ w) =
      genericLieGaloisConjugate G σ (θa v + θWa w) := by
  have : Smooth (baseChanged F K G).X.hom := L.buildingData.isConnectedReductive.smooth
  have hS := L.buildingData.isMaximalSplitTorus.1.1
  have hhigh : ∀ n : ℕ, 3 ≤ n →
      n • (L.galoisIndivisibleRoot σ a).1.val ∉ relativeRoots L.buildingData.i :=
    fun _ hn => (relativeRootSystem K (baseChanged F K G) L.buildingData.isConnectedReductive
      L.buildingData.S L.buildingData.i
        L.buildingData.isMaximalSplitTorus).nsmul_not_mem_of_three_le
        (L.galoisIndivisibleRoot σ a).1.property hn
  have hb₂ : characterLattice.galoisRepresentation F K t.T σ ((2 : ℕ) • a.1.val) =
      (2 : ℕ) • (L.galoisIndivisibleRoot σ a).1.val :=
    (characterLattice.galoisRepresentation F K t.T σ).toAddMonoidHom.map_nsmul 2 a.1.val
  have hb₂₀ : 2 • (L.galoisIndivisibleRoot σ a).1.val ≠ 0 :=
    hS.nsmul_ne_zero (L.galoisIndivisibleRoot σ a).1.property.1 (by decide : (2 : ℕ) ≠ 0)
  have hz := L.buildingData.apartment.filtration_le_rootGroupPoints (L.e y) a.1.val r hv
  have hcz := L.buildingData.apartment.filtration_le_rootGroupPoints (L.e y) _ r
    (L.rationalConjugate_mem_filtration_galoisIndivisibleRoot σ y a r hv)
  have hV := blockVectorLie_galois_eq F K t.iT σ hS O (L.galoisIndivisibleRoot_val σ a).symm
    (L.galoisIndivisibleRoot σ a).1.property.1 (hasNoHigherRoots_two_nsmul hhigh) hθa hθb hz hcz
  have hw' := L.rationalConjugate_mem_doubleFiltration σ y a r hw
  have hW := rootTangent_galois_eq_of_bot F K t.iT σ hS O hb₂ hb₂₀ (hWa w hw)
    (hWb _ hw')
  have hV' : genericLieGaloisConjugate G σ (θa v) = θb (rationalConjugate F K G σ v) :=
    congrArg (GenericLie.equiv O (baseChanged F K G)).symm hV
  have hW' : genericLieGaloisConjugate G σ (θWa w) = θWb (rationalConjugate F K G σ w) :=
    congrArg (GenericLie.equiv O (baseChanged F K G)).symm hW
  have hadd : genericLieGaloisConjugate G σ (θa v + θWa w) =
      genericLieGaloisConjugate G σ (θa v) + genericLieGaloisConjugate G σ (θWa w) :=
    (genericLieGaloisMap G σ).map_add _ _
  rw [hadd, hV', hW']

set_option maxHeartbeats 800000 in
/-- Compatible representatives of a product comparison and its coefficient conjugate on every
indivisible root block, from representative formulas for the specified root comparisons. -/
theorem galois_root_representatives (x : P.Apartment) {r s : ℝ≥0} {hr : 0 < r}
    {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus)}
    {φ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (hφ : L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φ)
    (hform : ∀ (a : L.buildingData.IndivisibleRoot)
      (ρ : L.buildingData.MoyPrasadRootHom L.centralizer_isTorus (L.e x) a r s),
      L.buildingData.IsMoyPrasadRootHom L.centralizer_isTorus (L.e x) a ρ →
      ∃ θ θW : rationalPoints (baseChanged F K G) → GenericLie O (baseChanged F K G),
        IsBlockVectorLie L.buildingData.i a.1.val O θ ∧
        (∀ w ∈ L.buildingData.apartment.doubleFiltration (L.e x) a.1.val r,
          IsTorusCommutatorTangent L.buildingData.i (2 • a.1.val) ⊥ w
            (GenericLie.equiv O (baseChanged F K G) (θW w))) ∧
        ∀ (g : L.buildingData.rootBlockSubgroup (L.e x) r a.1)
          (v : rationalPoints (baseChanged F K G)),
          v ∈ L.buildingData.filtration (L.e x) a.1.val r →
          ∀ w ∈ L.buildingData.apartment.doubleFiltration (L.e x) a.1.val r, v * w = g →
          ∃ hX : θ v + θW w ∈ L.buildingData.moyPrasadRootBlockLie L.centralizer_isTorus
              (L.e x) a r,
            ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk
              (⟨_, hX⟩ : (L.buildingData.moyPrasadRootBlockLie L.centralizer_isTorus
                (L.e x) a r).toAddSubgroup)))
    (σ : K ≃ₐ[F] K) (a : L.buildingData.IndivisibleRoot)
    (g : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
    (hg : (g : rationalPoints (baseChanged F K G)) ∈
      L.buildingData.rootBlockSubgroup (L.e x) r a.1) :
    ∃ (X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
      (Y : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup),
      Y.val = genericLieGaloisConjugate G σ X.val ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
      φ ⟨rationalConjugate F K G σ g,
        L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  refine (hφ.exists_root_formula a (hform a)).elim fun θa ha => ha.elim fun θWa ha => ?_
  refine (hφ.exists_root_formula (L.galoisIndivisibleRoot σ a)
    (hform (L.galoisIndivisibleRoot σ a))).elim fun θb hb => hb.elim fun θWb hb => ?_
  refine (L.buildingData.exists_mul_eq_of_mem_rootBlockSubgroup (L.e x) r a.1 hg).elim
    fun v hv => hv.2.elim fun w hw => ?_
  have hv' := L.rationalConjugate_mem_filtration_galoisIndivisibleRoot σ x a r hv.1
  have hw' := L.rationalConjugate_mem_doubleFiltration σ x a r hw.1
  have hvw' : rationalConjugate F K G σ v * rationalConjugate F K G σ w =
      ((⟨rationalConjugate F K G σ g,
        L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r g.2⟩ :
          L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r) :
        rationalPoints (baseChanged F K G)) := by
    rw [← map_mul, hw.2]
  have hcoord := L.galois_rootCoordinates_eq σ x a r ha.1 hb.1 ha.2.1 hb.2.1 hv.1 hw.1
  refine (ha.2.2 g v hv.1 w hw.1 hw.2).elim fun hX hφX => ?_
  refine (hb.2.2 _ _ hv' _ hw' hvw').elim fun hY hφY => ?_
  exact ⟨⟨_, hX⟩, ⟨_, hY⟩, hcoord, hφX, hφY⟩

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
