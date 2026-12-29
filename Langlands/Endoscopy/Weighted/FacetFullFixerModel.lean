import Langlands.GroupScheme.BoundedSubgroupStableLatticeProof
import Langlands.GroupScheme.IntegralModel.GeneralLinearLatticeProof
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.IntegralModel.SmoothIntersection
import Langlands.GroupScheme.HomScheme.Graph
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Endoscopy.Weighted.FacetAdjointLattice
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof

/-! # Integral models of full fixers by lattice stabilizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj Matrix

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.GroupScheme.IntegralModel

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- Impose an extra integral condition on the points of a model by closing a graph. -/
theorem exists_integralPoints_graph (M : IntegralModel ↥𝒪[K] K G)
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsSeparated H.X.hom]
    (N : IntegralModel ↥𝒪[K] K H) (f : G ⟶ H) :
    ∃ L : IntegralModel ↥𝒪[K] K G,
      L.integralPoints = M.integralPoints ⊓ N.integralPoints.comap (rationalPoints.map f) := by
  obtain ⟨L, φ, hφ⟩ := integralModelSchematicClosure ↥𝒪[K] K (G ⊗ H) (M.product N) G
    (HomScheme.graphHom f) (HomScheme.isClosedImmersion_graphHom f)
  refine ⟨L, ?_⟩
  rw [hφ.integralPoints_eq_comap, product_integralPoints]
  ext g
  change (rationalPoints.map (fst G H) (rationalPoints.map (HomScheme.graphHom f) g) ∈
    M.integralPoints ∧ rationalPoints.map (snd G H) (rationalPoints.map (HomScheme.graphHom f) g) ∈
    N.integralPoints) ↔ (g ∈ M.integralPoints ∧ rationalPoints.map f g ∈ N.integralPoints)
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    HomScheme.graphHom_fst, HomScheme.graphHom_snd, Grp.id_hom_hom, Category.comp_id]

variable [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A bounded subgroup lies in the integral points of some model. -/
theorem exists_le_integralPoints_of_bounded (B : Subgroup (rationalPoints G))
    (hb : IsAlgebraicallyBounded K G.X (B : Set (rationalPoints G))) :
    ∃ M : IntegralModel ↥𝒪[K] K G, B ≤ M.integralPoints := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement K G inferInstance inferInstance
  obtain ⟨Λ, hΛ⟩ := boundedSubgroupStableLattice K G n ρ B hb
  obtain ⟨M, _, hM⟩ := generalLinearLatticeIntegralModel ↥𝒪[K] K n Λ hΛ.1
  let D : Subgroup (rationalPoints G) :=
    M.integralPoints.comap (rationalPoints.map ρ)
  have hmat (g : rationalPoints G) :
      GeneralLinear.rationalPointsEquiv n (CommRingCat.of K) (rationalPoints.map ρ g) =
        ρ.rationalMatrix g := by
    apply Units.ext
    rfl
  have hBD : B ≤ D := by
    intro g hg
    apply (hM _).mpr
    change
      (∀ v ∈ Λ,
        (GeneralLinear.rationalPointsEquiv n (CommRingCat.of K)
          (rationalPoints.map ρ g) : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ Λ) ∧
      (∀ v ∈ Λ,
        ((GeneralLinear.rationalPointsEquiv n (CommRingCat.of K)
          (rationalPoints.map ρ g))⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ Λ)
    rw [hmat]
    refine ⟨hΛ.2 g hg, ?_⟩
    simpa only [map_inv, Matrix.coe_units_inv] using hΛ.2 (g⁻¹) (B.inv_mem hg)
  obtain ⟨C, φ, hφ⟩ := integralModelSchematicClosure ↥𝒪[K] K
    (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)) M G ρ hρ
  have hC : C.integralPoints = D := hφ.integralPoints_eq_comap
  exact ⟨C, hC.symm ▸ hBD⟩

local instance minimalModelTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology K G.X

/-- A model containing an open bounded subgroup can be chosen so that every representation
sending that subgroup into integral points also sends all points of the model there. -/
theorem exists_minimal_integralPoints (J : Subgroup (rationalPoints G))
    (hb : IsAlgebraicallyBounded K G.X (J : Set (rationalPoints G)))
    (ho : IsOpen (J : Set (rationalPoints G))) :
    ∃ M : IntegralModel ↥𝒪[K] K G, J ≤ M.integralPoints ∧
      ∀ {H : GroupScheme (Spec (CommRingCat.of K))} [IsSeparated H.X.hom]
        (N : IntegralModel ↥𝒪[K] K H) (f : G ⟶ H),
        J ≤ N.integralPoints.comap (rationalPoints.map f) →
        M.integralPoints ≤ N.integralPoints.comap (rationalPoints.map f) := by
  classical
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup K G
  have h : ∃ n : ℕ, ∃ M : IntegralModel ↥𝒪[K] K G,
      J ≤ M.integralPoints ∧ J.relIndex M.integralPoints = n := by
    obtain ⟨M, hM⟩ := exists_le_integralPoints_of_bounded J hb
    exact ⟨_, M, hM, rfl⟩
  obtain ⟨M, hJM, hmin⟩ := Nat.find_spec h
  refine ⟨M, hJM, ?_⟩
  intro H _ N f hN
  obtain ⟨L, hL⟩ := exists_integralPoints_graph M N f
  have hJL : J ≤ L.integralPoints := by rw [hL]; exact le_inf hJM hN
  have hLM : L.integralPoints ≤ M.integralPoints := by rw [hL]; exact inf_le_left
  have hle : J.relIndex M.integralPoints ≤ J.relIndex L.integralPoints := by
    rw [hmin]
    exact Nat.find_min' h ⟨L, hJL, rfl⟩
  have := Haar.finiteIndex_subgroupOf_compact_open M.integralPoints J
    M.isCompact_integralPoints_localField ho
  have hn : J.relIndex M.integralPoints ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero (H := J.subgroupOf M.integralPoints)
  have hm := Subgroup.relIndex_mul_relIndex J L.integralPoints M.integralPoints hJL hLM
  have heq := le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨_, hm.symm⟩)
  rw [← heq] at hm
  have h1 := mul_left_cancel₀ hn (hm.trans (mul_one _).symm)
  exact (Subgroup.relIndex_eq_one.mp h1).trans (by rw [hL]; exact inf_le_right)

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme Nonstandard
open scoped RationalLie

variable {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

namespace Chart

attribute [local instance] lieSpaceTop fixerTopology spaceScalarTower

local notation "K" => SeparableClosure F

variable (C : Chart R P)

/-- The rational bounds at an arbitrary depth give a full lattice. -/
theorem exists_lattice_of_splitBound (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ) :
    ∃ L : Submodule 𝒪[F] (RationalLie.Space C.G), L.IsLattice F ∧
      ∀ X, X ∈ L ↔ C.splitBound v d (GeometricLie.extend K C.G X).val := by
  let L : Submodule 𝒪[F] (RationalLie.Space C.G) := {
    carrier := ↑(f.lattice v d)
    zero_mem' := (f.lattice v d).zero_mem
    add_mem' := (f.lattice v d).add_mem
    smul_mem' := by
      intro a X hX
      apply (f.splitBound_iff v d _).mp
      change C.splitBound v d (lieKernelMapLinear C.G (Algebra.ofId F K) ((a : F) • X))
      rw [LinearMap.map_smulₛₗ]
      exact C.splitBound_smul_of_nonneg (ord_algebraMap_nonneg a)
        ((f.splitBound_iff v d X).mpr hX) }
  refine ⟨L, ?_, fun X => (f.splitBound_iff v d X).symm⟩
  have : IsModuleTopology F (RationalLie.Space C.G) := ⟨rfl⟩
  obtain ⟨ho, hc, -⟩ := latticeTopology f v d
  exact AdjointLattice.isLattice_of_isCompact_of_isOpen L hc ho

/-- Realize the stabilizer of one rational Lie lattice as the inverse image of the
integral points of a general linear model by the adjoint representation. -/
theorem exists_integralPoints_of_lieLattice (L : Submodule 𝒪[F] (RationalLie.Space C.G))
    (hL : L.IsLattice F) :
    ∃ (n : ℕ) (N : IntegralModel ↥𝒪[F] F (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))
      (ρ : MatrixRepresentation C.G (Fin n)), ∀ g : rationalPoints C.G,
        rationalPoints.map ρ g ∈ N.integralPoints ↔ ∀ X, g • X ∈ L ↔ X ∈ L := by
  classical
  let c := Lie.finiteCoordinates C.G
  let n := Module.finrank F (RationalLie.Space C.G)
  let e : RationalLie.Space C.G ≃ₗ[F] (Fin n → F) := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  let Λ := L.map (e.toLinearMap.restrictScalars 𝒪[F])
  have hΛ : Λ.IsLattice F := by
    refine ⟨hL.fg.map _, ?_⟩
    change Submodule.span F (e.toLinearMap '' (L : Set (RationalLie.Space C.G))) = ⊤
    rw [← Submodule.map_span, hL.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  have hmem (X : RationalLie.Space C.G) : e X ∈ Λ ↔ X ∈ L := by
    constructor
    · rintro ⟨Y, hY, he⟩
      exact e.injective he ▸ hY
    · exact fun hX => ⟨X, hX, rfl⟩
  obtain ⟨N, _, hN⟩ := generalLinearLatticeIntegralModel ↥𝒪[F] F n Λ hΛ
  have hmat (g : rationalPoints C.G) :
      GeneralLinear.rationalPointsEquiv n (CommRingCat.of F) (rationalPoints.map ρ g) =
        ρ.rationalMatrix g := by apply Units.ext; rfl
  have hact (g : rationalPoints C.G) (X : RationalLie.Space C.G) :
      (ρ.rationalMatrix g : Matrix (Fin n) (Fin n) F) *ᵥ e X = e (g • X) := by
    rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
      (AffineWeil.sectionsCoeffEquiv F C.G g) X
  refine ⟨n, N, ρ, fun g => ?_⟩
  rw [hN, GeneralLinear.StabilizesLattice, hmat, ← Matrix.coe_units_inv, ← map_inv]
  constructor
  · rintro ⟨hg, hi⟩ X
    constructor
    · intro hx
      have hh := hi _ ((hmem _).mpr hx)
      rwa [hact, inv_smul_smul, hmem] at hh
    · intro hx
      have hh := hg _ ((hmem _).mpr hx)
      rwa [hact, hmem] at hh
  · intro hg
    constructor
    · intro w
      obtain ⟨X, rfl⟩ := e.surjective w
      rw [hact, hmem, hmem]
      exact (hg X).mpr
    · intro w
      obtain ⟨X, rfl⟩ := e.surjective w
      rw [hact, hmem, hmem]
      simpa only [smul_inv_smul] using (hg (g⁻¹ • X)).mp

variable {C} {w : Words U} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}

/-- The full fixer at any position of a realized transport under the prime and rank
bounds is the integral subgroup of an affine flat finite-type model. -/
theorem exists_fullFixerModel (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy w) (ht : C.Realizes t)
    (hv : t.Position v) :
    ∃ M : IntegralModel ↥𝒪[F] F C.G, M.integralPoints = C.fixer v := by
  have hb := BruhatTits.RationalPoints.adjointEntryBoundedness F C.G C.redG _
    (Lie.finiteCoordinates C.G) (C.fixer v)
    (fun g hg => (FixerTopology.valuationHeight_eq_zero_iff C.G g).mp ((C.fixes_iff v g).mp hg).1)
    (FixerTopology.hasBoundedRationalEntries_fixer C v)
  obtain ⟨M, hM, hmin⟩ := IntegralModel.exists_minimal_integralPoints (C.fixer v) hb
    (FixerTopology.isOpen_fixer C v)
  refine ⟨M, le_antisymm (fun g hg => ?_) hM⟩
  have hfix := FixesRational.fixesRational hp hr hw ht hv
  refine (hfix g).mpr ⟨valuationHeight_eq_zero_of_mem_integralPoints M hg, fun d => ?_⟩
  obtain ⟨f⟩ := coordinatesStatement ht
  obtain ⟨L, hL, hmem⟩ := C.exists_lattice_of_splitBound f v d
  obtain ⟨n, M', ρ, hρ⟩ := C.exists_integralPoints_of_lieLattice L hL
  have hle : C.fixer v ≤ M'.integralPoints.comap (rationalPoints.map ρ) := by
    intro x hx
    apply (hρ x).mpr
    intro X
    rw [hmem, hmem]
    exact ((hfix x).mp hx).2 d X
  intro X
  rw [← hmem, ← hmem]
  exact (hρ g).mp (hmin M' ρ hle hg) X

/-- Choose a base at a special position, using a model for the full fixer. -/
def Special.base (hs : C.Special v) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy w) (ht : C.Realizes t)
    (hv : t.Position v) : C.Base v :=
  let h := exists_fullFixerModel hp hr hw ht hv
  ⟨h.choose, hs, fun g => by rw [h.choose_spec]; exact C.mem_fixer v g⟩

end Chart
end Langlands.Endoscopy.Weighted.Facet
